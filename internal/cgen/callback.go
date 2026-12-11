package cgen

// Callbacks (C calling Tygin) and extern structs at the FFI.
//
// A callback parameter of an extern fn, 'f: fn(int, i32) -> bool', is
// a C function pointer: typedef int (*tlcb_t_<fn>_<i>)(int64_t,
// int32_t). The checker allows only the name of a top-level function as
// its argument, and each such (extern fn, parameter, function) gets a
// static trampoline tlcb_<fn>_<i>_<g> of exactly that C type, which
// converts the C arguments and calls tf_<g>. Across a callback:
//
//	int, nat, u64     int64_t, uint64_t
//	u8 ... i32        uint8_t ... int32_t
//	bool              int (nonzero is true; the result is 0 or 1)
//	float             double
//	an extern struct  its struct, by value
//	&h (extern type)  void * (C's user data)
//	unit result       void
//
// The trampoline runs the Tygin function on the thread C calls it on,
// on the stack C is using (the calling task's, when C calls back during
// the extern fn).

import (
	"fmt"
	"strings"

	"github.com/misha/tygin/internal/syntax"
)

// cbParamC is the C type of a callback's parameter or result of type t.
func (g *gen) cbParamC(t syntax.TypeExpr) string {
	if _, ok := t.(*syntax.TRef); ok {
		return "void *" // a borrowed extern type
	}
	rt := g.surfRT(t)
	if rt.Kind == syntax.RBool {
		return "int"
	}
	return g.stype(rt)
}

// cbType is the name of the C function pointer type of the callback
// parameter i of the extern fn d, defined on first use.
func (g *gen) cbType(d *syntax.FnDecl, i int) string {
	name := fmt.Sprintf("tlcb_t_%s_%d", cid(d.Name), i)
	if g.tuples[name] {
		return name
	}
	g.tuples[name] = true
	ft := d.Params[i].Ty.(*syntax.TFn)
	var ps []string
	for _, p := range ft.Params {
		ps = append(ps, g.cbParamC(p.Ty))
	}
	if len(ps) == 0 {
		ps = []string{"void"}
	}
	fmt.Fprintf(&g.types, "typedef %s (*%s)(%s);\n", g.cbRet(ft), name, strings.Join(ps, ", "))
	return name
}

// cbRet is the C result type of a callback type.
func (g *gen) cbRet(ft *syntax.TFn) string {
	if ft.Ret == nil {
		return "void"
	}
	if _, ok := ft.Ret.Tys[0].(*syntax.TUnit); ok {
		return "void"
	}
	return g.cbParamC(ft.Ret.Tys[0])
}

// trampoline is the C function, of the C type of the callback parameter
// i of the extern fn d, that calls the top-level function fn.
func (g *gen) trampoline(d *syntax.FnDecl, i int, fn string) string {
	target := g.fdecls[fn]
	if target == nil {
		panic("cgen: callback to an unknown function " + fn)
	}
	name := fmt.Sprintf("tlcb_%s_%d_%s", cid(d.Name), i, cid(fn))
	if g.thunked[name] {
		return name
	}
	g.thunked[name] = true
	ft := d.Params[i].Ty.(*syntax.TFn)
	var ps, args []string
	for k, p := range ft.Params {
		a := fmt.Sprintf("a%d", k)
		ps = append(ps, g.cbParamC(p.Ty)+" "+a)
		if _, ok := p.Ty.(*syntax.TRef); !ok && g.surfRT(p.Ty).Kind == syntax.RBool {
			a = "(" + a + " != 0)"
		}
		args = append(args, a)
	}
	if len(ps) == 0 {
		ps = []string{"void"}
	}
	call := fmt.Sprintf("%s(%s)", cname(target), strings.Join(args, ", "))
	ret := g.cbRet(ft)
	body := "return " + call + ";"
	switch {
	case ret == "void":
		body = "(void)" + call + ";"
	case g.surfRT(ft.Ret.Tys[0]).Kind == syntax.RBool:
		body = "return " + call + " ? 1 : 0;"
	}
	fmt.Fprintf(&g.thunks, "\n/* the callback %s of %s: C calls %s */\nstatic %s %s(%s) {\n\t%s\n}\n", d.Params[i].Name, d.Name, fn, ret, name, strings.Join(ps, ", "), body)
	return name
}

// externCallArg is the C argument for parameter i of a call to the
// extern fn d, or "" when it is an ordinary one: the trampoline for a
// callback.
func (g *gen) externCallArg(d *syntax.FnDecl, i int, x syntax.Expr) string {
	if _, ok := d.Params[i].Ty.(*syntax.TFn); ok {
		return g.trampoline(d, i, x.(*syntax.VarE).Name)
	}
	return ""
}

// isPlace reports whether x names a place whose address can be taken
// (an extern struct may be lent as a temporary: refArg).
func isPlace(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.VarE:
		return true
	case *syntax.FieldE:
		return isPlace(x.X)
	case *syntax.IndexE:
		return true
	}
	return false
}
