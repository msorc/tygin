package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Trait objects ('dyn Tr', check/dyn.go). A value is a tl_dyn: a heap
// box holding the packed value and its type's table, an array of code
// pointers: entry 0 frees the box with the value in it, entry k calls
// the k-th method of the trait's table (CallE.Dyn.Slot) on it. Each
// entry is a small function that loads the value from the box and calls
// the impl's own C function, so impls are compiled as they are. One
// table is emitted per (trait, packed type), with the thunks.

// dynSupport is the C part every program gets (in the prelude).
const dynSupport = `/* A trait object: the packed value lives in box; vt is its type's table
   (entry 0 frees the box, the others are the trait's methods). */
typedef struct { void *box; void (*const *vt)(void); } tl_dyn;
static void __attribute__((unused)) tl_dyn_drop(tl_dyn d) { ((void (*)(void *))d.vt[0])(d.box); }
`

// dropRT is the C statement that frees a value x of runtime type t with
// everything it owns, or "" if it owns nothing.
func (g *gen) dropRT(t *syntax.RType, x string) string {
	switch t.Kind {
	case syntax.RArr:
		return g.arrDrop(t.Elem, x)
	case syntax.RRec:
		return fmt.Sprintf(" tl_drop_rec_%s(%s);", cid(t.Name), x)
	case syntax.REnum:
		if g.boxed[t.Name] {
			return fmt.Sprintf(" tl_drop_%s(%s);", cid(t.Name), x)
		}
	case syntax.RHandle:
		return fmt.Sprintf(" %s(%s);", dropName(t.Name), x)
	case syntax.RFile:
		return fmt.Sprintf(" tl_close_file(%s);", x)
	case syntax.RDyn:
		return fmt.Sprintf(" tl_dyn_drop(%s);", x)
	case syntax.RFn:
		if t.Name != "" { // a linear function value
			return fmt.Sprintf(" tl_fn_drop(%s);", x)
		}
	case syntax.RTup:
		return g.tupDropAt(t, x, 0)
	}
	return ""
}

// vtable emits (once) the table of a packed type and returns its name.
func (g *gen) vtable(p *syntax.DynPack) string {
	id := cid(p.Trait + "__" + p.Key)
	name := "tlvt_" + id
	if g.thunked[name] {
		return name
	}
	g.thunked[name] = true
	t := g.ctype(p.Value)
	var b strings.Builder
	fmt.Fprintf(&b, "static void tlvd_%s(void *p) { %s v = *(%s *)p; free(p);%s (void)v; }\n", id, t, t, g.dropRT(p.Value, "v"))
	entries := []string{"(void (*)(void))tlvd_" + id}
	for i, m := range p.Methods {
		ps := []string{"void *p"}
		as := []string{"v"}
		for j, pt := range m.Params {
			ps = append(ps, fmt.Sprintf("%s a%d", g.ctype(pt), j))
			as = append(as, fmt.Sprintf("a%d", j))
		}
		free := ""
		if m.Consume { // the value moves into the call: only the box goes
			free = " free(p);"
		}
		load := fmt.Sprintf("%s v = *(%s *)p;", t, t)
		if !m.Consume && p.Value.Kind == syntax.RRec {
			// '&Self' at a record: the impl takes a pointer, to the box
			load = fmt.Sprintf("%s *v = (%s *)p;", t, t)
		}
		fmt.Fprintf(&b, "static %s tlvm_%s_%d(%s) { %s%s return %s(%s); }\n",
			g.ctype(m.Ret), id, i, strings.Join(ps, ", "), load, free, cid(p.Fns[i]), strings.Join(as, ", "))
		entries = append(entries, fmt.Sprintf("(void (*)(void))tlvm_%s_%d", id, i))
	}
	fmt.Fprintf(&b, "static void (*const %s[])(void) = { %s };\n", name, strings.Join(entries, ", "))
	g.thunks.WriteString(b.String())
	return name
}

// dynPack moves the value x into a new box.
func (g *gen) dynPack(p *syntax.DynPack, x string) string {
	vt := g.vtable(p)
	g.counter++
	n := g.counter
	t := g.ctype(p.Value)
	return fmt.Sprintf("({ %s pv_%d = %s; %s *pb_%d = malloc(sizeof(%s)); if (!pb_%d) tl_oom(); *pb_%d = pv_%d; (tl_dyn){ pb_%d, %s }; })",
		t, n, x, t, n, t, n, n, n, n, vt)
}

// dynCall calls a method through the table of the trait object that is
// its first argument.
func (g *gen) dynCall(c *syntax.DynCall, args []string) string {
	g.counter++
	n := g.counter
	ps := []string{"void *"}
	for _, p := range c.Method.Params {
		ps = append(ps, g.ctype(p))
	}
	fp := fmt.Sprintf("%s (*)(%s)", g.ctype(c.Method.Ret), strings.Join(ps, ", "))
	rest := append([]string{fmt.Sprintf("d_%d.box", n)}, args[1:]...)
	return fmt.Sprintf("({ tl_dyn d_%d = %s; ((%s)d_%d.vt[%d])(%s); })", n, args[0], fp, n, c.Slot, strings.Join(rest, ", "))
}
