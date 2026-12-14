package check

// Callbacks: C calling Tygin.
//
// An extern fn parameter of a plain function type, 'f: fn(int, int) ->
// int', is a C function pointer. The argument at a call must name a
// top-level Tygin function (not a closure, a local function value or an
// extern fn): cgen gives that function a C-ABI trampoline with the
// pointer's C type (cgen/callback.go). What crosses is limited to values
// that own nothing, so C can call the function any number of times
// without breaking linearity:
//
//   - parameters: int, nat, the fixed widths, u64, bool, float, f32, an
//     extern struct, and a borrowed extern type (&h: C's 'void *' user
//     data, which C hands back to the callback);
//   - result: one of those except the borrow, or unit;
//   - no indices and no contract in the type: C checks nothing, so the
//     function passed may not have a 'requires' (refinement against a
//     contract-free type rejects one, fnval.go), and its 'ensures' tells
//     C nothing.
//
// What is trusted: that C calls the pointer only while the extern fn
// runs (or later, on a thread that may run Tygin code: see the docs),
// with arguments of the declared C types, and that a '&h' argument is a
// live handle of that type. Termination is modulo the callback, like a
// call through any function value: the call graph has no edge for it.

import (
	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/syntax"
)

// checkCallbackType checks the type of a callback parameter of the
// extern fn d.
func (c *checker) checkCallbackType(d *syntax.FnDecl, ft *syntax.TFn) {
	bad := func(pos diag.Pos, what string) {
		throw(diag.Errorf(pos, "extern fn '%s' cannot take a callback %s", d.Name, what).
			Note(callbackNote))
	}
	if ft.Kind != "" {
		bad(ft.Pos, "of type '"+ft.Kind+" fn': C calls a plain function, which owns nothing")
	}
	if len(ft.Requires) > 0 || len(ft.Ensures) > 0 {
		bad(ft.Pos, "with a contract: nothing checks that C keeps it")
	}
	for _, p := range ft.Params {
		if !c.callbackValue(p.Ty, true) {
			bad(p.Ty.TPos(), "with a parameter of type "+syntax.TypeString(p.Ty))
		}
	}
	if ft.Ret != nil {
		if len(ft.Ret.Tys) != 1 {
			bad(ft.Pos, "that returns a tuple")
		}
		if _, unit := ft.Ret.Tys[0].(*syntax.TUnit); !unit && !c.callbackValue(ft.Ret.Tys[0], false) {
			bad(ft.Ret.Tys[0].TPos(), "with a result of type "+syntax.TypeString(ft.Ret.Tys[0]))
		}
	}
}

// callbackValue tells whether t may cross into a callback (as a
// parameter when param is set, else as its result).
func (c *checker) callbackValue(t syntax.TypeExpr, param bool) bool {
	switch t := t.(type) {
	case *syntax.TInt:
		return t.Idx == nil
	case *syntax.TBool:
		return t.Idx == nil
	case *syntax.TU64:
		return t.Idx == nil
	case *syntax.TI128:
		return t.Idx == nil
	case *syntax.TNat:
		return true
	case *syntax.TFloat:
		return true // double, or float for an f32
	case *syntax.TNamed:
		return c.isCStruct(t.Name) && len(t.Args) == 0
	case *syntax.TRef:
		n, ok := t.Inner.(*syntax.TNamed)
		return param && ok && c.externs[n.Name] != nil
	}
	return false
}

// callbackArgs checks that each argument of a call to the extern fn
// callee for a callback parameter names a top-level function.
func (fs *fstate) callbackArgs(e *syntax.CallE, callee *Sig) {
	for i, p := range callee.Decl.Params {
		if _, ok := p.Ty.(*syntax.TFn); !ok || i >= len(e.Args) {
			continue
		}
		arg := e.Args[i]
		v, ok := arg.(*syntax.VarE)
		if ok && fs.lookupBinding(v.Name) == nil {
			if g, isFn := fs.c.sig(v.Name); isFn && g.Decl.Kind == syntax.KFn && !g.Decl.Extern {
				if len(g.Decl.Requires) > 0 {
					throw(diag.Errorf(arg.Info().Pos, "'%s' has a 'requires', so it cannot be the callback '%s' of '%s'", v.Name, p.Name, e.Name).
						Note("C may call it with any arguments of its types and nothing proves the precondition; test the arguments in its body instead (if x >= 0 { .. } else { .. })"))
				}
				continue
			}
			if fs.c.externFns[v.Name] {
				throw(diag.Errorf(arg.Info().Pos, "'%s' is an extern fn: pass a Tygin function as the callback '%s' of '%s'", v.Name, p.Name, e.Name).
					Note("C can call the C function itself; wrap it in a Tygin fn if it must come from Tygin"))
			}
		}
		throw(diag.Errorf(arg.Info().Pos, "the callback '%s' of extern fn '%s' must be the name of a top-level function", p.Name, e.Name).
			Note("C gets a plain C function pointer, which has no room for a closure's captured values or a function value's environment; declare 'fn name(...)' at the top level and pass 'name'").
			Note("to give the callback state, pass an extern type handle as C's user data and take it as '&h' in the callback"))
	}
}
