package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Function values. A value is a tl_fn: a code pointer and an inline
// environment of four 64-bit words. The code takes a pointer to the
// value first, then the arguments:
//
//	R code(const tl_fn *self, A a, B b)
//
// A named function used as a value gets a thunk with that signature
// that ignores self and calls the function. A closure becomes a C
// function of its own (tl_clo_N) that copies its captured values out of
// self->env into locals and runs the body; building the closure copies
// the current values of the captured locals into env. A copyable
// closure ('fn') holds at most four words of captures inline (a tuple
// of word-sized parts takes a word per part, at most), so it
// owns nothing and is copied like any other function value.
//
// A linear closure ('own fn', 'once fn') keeps its captures in a heap
// struct tl_cenv_N whose first member is its drop function tl_cdrop_N
// (which frees the linear captures, then the struct); env[0] points to
// it, or is 0 when nothing is captured. tl_fn_drop calls that function
// ('free', and drops of records, arrays and messages holding one). The
// body of an 'own fn' copies the captures out and only reads them; the
// body of a 'once fn' owns them (its call uses the value up), so it
// frees the struct right after copying them out.

// A value converted to another kind (the checker's Node.FnConv: a 'fn'
// where an 'own fn' or a 'once fn' is expected, an 'own fn' where a
// 'once fn' is) is boxed: env[0] points to a struct tl_fnbox holding a
// drop function and the original value, and the code is a thunk that
// calls the original through the box. The box's drop frees it (and
// drops an 'own fn' inside); a 'once fn' thunk does that itself after
// the call, which used the value up.

// fnConv boxes the function value x of runtime type rt (its kind in
// rt.Name) as a value of kind to.
func (g *gen) fnConv(x string, rt *syntax.RType, to string) string {
	from := rt.Name
	ptr := g.fnPtr(rt)
	key := ptr + "|" + from + "|" + to
	thunk := g.convs[key]
	if len(g.convs) == 0 {
		g.thunks.WriteString("struct tl_fnbox { void (*drop)(void *); tl_fn in; };\n" +
			"static void __attribute__((unused)) tl_fnbox_free(void *p) { free(p); }\n" +
			"static void __attribute__((unused)) tl_fnbox_drop(void *p) { tl_fn_drop(((struct tl_fnbox *)p)->in); free(p); }\n")
	}
	if thunk == "" {
		thunk = fmt.Sprintf("tl_fnconv_%d", len(g.convs)+1)
		g.convs[key] = thunk
		ps := []string{"const tl_fn *self"}
		args := []string{"&b->in"}
		for i, p := range rt.Elems {
			ps = append(ps, fmt.Sprintf("%s a%d", g.ctype(p), i))
			args = append(args, fmt.Sprintf("a%d", i))
		}
		after := ""
		if to == "once" {
			after = "free(b); "
			if from == "own" {
				after = "tl_fn_drop(b->in); free(b); "
			}
		}
		fmt.Fprintf(&g.thunks, "static %s %s(%s) { struct tl_fnbox *b = (struct tl_fnbox *)(uintptr_t)self->env[0]; %s r = ((%s)b->in.code)(%s); %sreturn r; }\n",
			g.ctype(rt.Elem), thunk, strings.Join(ps, ", "), g.ctype(rt.Elem), ptr, strings.Join(args, ", "), after)
	}
	drop := "tl_fnbox_free"
	if from == "own" {
		drop = "tl_fnbox_drop"
	}
	g.counter++
	n := g.counter
	return fmt.Sprintf("({ tl_fn in_%d = %s; struct tl_fnbox *b_%d = malloc(sizeof *b_%d); if (!b_%d) tl_oom(); b_%d->drop = %s; b_%d->in = in_%d; "+
		"(tl_fn){ (void (*)(void))%s, { (uint64_t)(uintptr_t)b_%d } }; })", n, x, n, n, n, n, drop, n, n, thunk, n)
}

// fnValue is the tl_fn of the function named name (its declaration
// name, or an instance's C name).
func (g *gen) fnValue(name string) string {
	d := g.fdecls[name]
	if d == nil {
		panic("cgen: function value of unknown " + name)
	}
	fn := cname(d)
	thunk := "tlfv_" + fn
	if !g.thunked[thunk] {
		g.thunked[thunk] = true
		ps := []string{"const tl_fn *self"}
		var as []string
		for i, p := range d.Params {
			ps = append(ps, fmt.Sprintf("%s a%d", g.ptype(p.Ty), i))
			as = append(as, fmt.Sprintf("a%d", i))
		}
		fmt.Fprintf(&g.thunks, "static %s %s(%s) { (void)self; return %s(%s); }\n",
			g.retType(d), thunk, strings.Join(ps, ", "), fn, strings.Join(as, ", "))
	}
	return fmt.Sprintf("((tl_fn){ (void (*)(void))%s, {0} })", thunk)
}

// indirectCall calls through a function value: a local (f(x)) or a
// record field (r.f(x)).
func (g *gen) indirectCall(e *syntax.CallE) string {
	var fv string
	if e.Field != nil {
		fv = g.expr(e.Field)
	} else {
		fv = g.lookup(e.Name)
	}
	g.counter++
	n := g.counter
	args := []string{fmt.Sprintf("&fv_%d", n)}
	for i, a := range e.Args {
		var rt *syntax.RType
		if i < len(e.Indirect.Elems) {
			rt = e.Indirect.Elems[i]
		}
		args = append(args, g.refArg(a, rt))
	}
	return fmt.Sprintf("({ tl_fn fv_%d = %s; ((%s)fv_%d.code)(%s); })", n, fv, g.fnPtr(e.Indirect), n, strings.Join(args, ", "))
}

// closure builds a closure value and emits the C function of its body.
func (g *gen) closure(e *syntax.ClosureE) string {
	g.nclo++
	name := fmt.Sprintf("tl_clo_%d", g.nclo)
	g.counter++
	n := g.counter
	var b strings.Builder
	fmt.Fprintf(&b, "({ tl_fn c_%d = { (void (*)(void))%s, {0} }; ", n, name)
	heap := e.Kind != "" && len(e.Captures) > 0
	envT := fmt.Sprintf("struct tl_cenv_%d", g.nclo)
	if heap {
		// The environment of a linear closure: its drop function, then
		// the captured values (linear ones moved in).
		fmt.Fprintf(&g.closures, "\n%s { void (*drop)(void *);", envT)
		for i, c := range e.Captures {
			fmt.Fprintf(&g.closures, " %s c%d;", g.ctype(c.RT), i)
		}
		fmt.Fprintf(&g.closures, " };\nstatic void tl_cdrop_%d(void *p) { %s *ce = p;", g.nclo, envT)
		for i, c := range e.Captures {
			if c.Move {
				g.closures.WriteString(g.dropRT(c.RT, fmt.Sprintf("ce->c%d", i)))
			}
		}
		g.closures.WriteString(" (void)ce; free(p); }\n")
		fmt.Fprintf(&b, "%s *ce_%d = malloc(sizeof *ce_%d); if (!ce_%d) tl_oom(); ce_%d->drop = tl_cdrop_%d; ", envT, n, n, n, n, g.nclo)
		for i, c := range e.Captures {
			fmt.Fprintf(&b, "ce_%d->c%d = %s; ", n, i, g.lookup(c.Name))
		}
		fmt.Fprintf(&b, "c_%d.env[0] = (uint64_t)(uintptr_t)ce_%d; ", n, n)
	} else {
		for i, c := range e.Captures {
			fmt.Fprintf(&b, "{ %s cv = %s; __builtin_memcpy(&c_%d.env[%s], &cv, sizeof cv); } ", g.ctype(c.RT), g.lookup(c.Name), n, g.envWord(e.Captures, i))
		}
	}
	fmt.Fprintf(&b, "c_%d; })", n)

	// The body is a function of its own: the enclosing function's locals
	// and loops are out of reach.
	savedEnv, savedLoops := g.env, g.loops
	g.env, g.loops = nil, nil
	var unpack strings.Builder
	if heap {
		fmt.Fprintf(&unpack, "%s *ce = (%s *)(uintptr_t)self->env[0]; ", envT, envT)
	}
	for i, c := range e.Captures {
		if heap && c.Mut && e.Kind == "own" {
			// State kept between calls: read and written in place.
			g.env = &env{name: c.Name, c: fmt.Sprintf("ce->c%d", i), up: g.env}
			continue
		}
		v := g.local(c.Name)
		if heap {
			fmt.Fprintf(&unpack, "%s %s = ce->c%d; ", g.ctype(c.RT), v, i)
		} else {
			fmt.Fprintf(&unpack, "%s %s; __builtin_memcpy(&%s, &self->env[%s], sizeof %s); ", g.ctype(c.RT), v, v, g.envWord(e.Captures, i), v)
		}
	}
	if heap && e.Kind == "once" {
		// The call uses the closure up: its body owns the captured values
		// now, and the environment goes.
		unpack.WriteString("free(ce); ")
	}
	rt := e.RT
	ps := []string{"const tl_fn *self"}
	for i, p := range e.Params {
		ps = append(ps, g.ctype(rt.Elems[i])+" "+g.param(p.Name, rt.Elems[i]))
	}
	body := g.expr(e.Body)
	fmt.Fprintf(&g.closures, "\n%sstatic %s %s(%s) {\n\t(void)self; %s\n\treturn %s;\n}\n",
		g.line(e.Pos), g.ctype(rt.Elem), name, strings.Join(ps, ", "), unpack.String(), body)
	if g.debug {
		g.closures.WriteString(resetMarker + "\n")
	}
	g.env, g.loops = savedEnv, savedLoops
	return b.String()
}

// envWord is the word of a copyable closure's inline environment where
// capture i starts: each capture takes its size in words (a tuple of
// word-sized parts up to one word per part; the checker keeps the total
// within the four words of tl_fn.env).
func (g *gen) envWord(cs []syntax.Capture, i int) string {
	if i == 0 {
		return "0"
	}
	var parts []string
	for _, c := range cs[:i] {
		parts = append(parts, fmt.Sprintf("(sizeof(%s) + 7) / 8", g.ctype(c.RT)))
	}
	return strings.Join(parts, " + ")
}
