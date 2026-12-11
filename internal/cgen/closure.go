package cgen

import (
	"fmt"
	"strings"

	"github.com/misha/tygin/internal/syntax"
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
// the current values of the captured locals into env. The checker
// allows only captures that fit in one word, and at most four, so a
// closure owns nothing and is copied like any other function value.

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
	for _, a := range e.Args {
		args = append(args, g.expr(a))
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
	for i, c := range e.Captures {
		fmt.Fprintf(&b, "{ %s cv = %s; __builtin_memcpy(&c_%d.env[%d], &cv, sizeof cv); } ", g.ctype(c.RT), g.lookup(c.Name), n, i)
	}
	fmt.Fprintf(&b, "c_%d; })", n)

	// The body is a function of its own: the enclosing function's locals
	// and loops are out of reach.
	savedEnv, savedLoops := g.env, g.loops
	g.env, g.loops = nil, nil
	var unpack strings.Builder
	for i, c := range e.Captures {
		v := g.local(c.Name)
		fmt.Fprintf(&unpack, "%s %s; __builtin_memcpy(&%s, &self->env[%d], sizeof %s); ", g.ctype(c.RT), v, v, i, v)
	}
	rt := e.RT
	ps := []string{"const tl_fn *self"}
	for i, p := range e.Params {
		ps = append(ps, g.ctype(rt.Elems[i])+" "+g.local(p.Name))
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
