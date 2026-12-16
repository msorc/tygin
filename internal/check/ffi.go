package check

// Foreign functions and handles.
//
// 'extern fn f(x: int) -> (r: int) requires x >= 0 ensures r >= x = "c_f"'
// declares a C function. It has no body: its 'requires' is proved at
// every call like any function's, and its 'ensures' is assumed after
// the call without proof, like an axiom's. It is trusted to terminate
// (it is never part of a recursive group: it calls nothing in Tygin),
// to keep its contract, and not to write what it borrows, except the
// arrays its 'writes a, b' clause names (checkWrites): those have
// unknown contents after the call, as if a Tygin function had written
// them (computeWrites, loop.go). It is a runtime function, so erased
// code (lemmas, asserts, specs) cannot call it.
//
// 'extern type session drop "session_close"' declares an opaque handle (a C
// pointer): linear like a file, borrowed with '&session', used up by
// passing it to an extern fn that takes it by value or by free(h),
// which calls the drop function. Records and payloads may hold one.

import (
	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/syntax"
)

// TyHandle is a handle of the extern type Name.
type TyHandle struct{ Name string }

func (TyHandle) isTy() {}

// registerExterns records the extern types of the program.
func (c *checker) registerExterns(prog *syntax.Program) {
	c.externFns = map[string]bool{}
	for _, d := range prog.Decls {
		if d.Extern {
			c.externFns[d.Name] = true
		}
	}
	for _, xd := range prog.Externs {
		switch xd.Name {
		case "int", "bool", "nat", "unit", "str", "arr", "sender", "receiver", "task", "text", "file", "conn", "listener", "udp", "process", "seq":
			errf(xd.Pos, "'%s' is a built-in type", xd.Name)
		}
		if prev := c.externs[xd.Name]; prev != nil {
			throw(diag.Errorf(xd.Pos, "type '%s' is defined twice", xd.Name).
				Note("first definition at %s", lineRef(xd.Pos, prev.Pos)))
		}
		if c.declared[xd.Name] != "" {
			errf(xd.Pos, "type '%s' is defined twice", xd.Name)
		}
		c.externs[xd.Name] = xd
	}
}

// externNote is the note on what an extern fn may take and give.
const externNote = "extern fns take int, nat, u8/u16/u32/i8/i16/i32, u64, bool, float, f32, str, texts (text(n) or &text(n)), int/u8/.../bool/float/f32/extern struct arrays (arr(int, n) or &arr(u8, n)), " +
	"extern types, extern structs (by value or &) and callbacks (fn types), and return int, nat, a fixed-width int, u64, bool, float, f32, str, unit, an extern type or an extern struct"

// callbackNote is the note on what a callback type may be.
const callbackNote = "a callback is a plain 'fn' type without indices or contract; its parameters are int, nat, u8/u16/u32/i8/i16/i32, u64, bool, float, extern structs or a borrowed extern type (&h, C's void * user data), " +
	"and its result one of those (not &h) or unit"

// checkExtern checks the shape of an extern fn's signature: only types
// with a fixed C representation cross the boundary (ffi.go, cgen).
func (c *checker) checkExtern(d *syntax.FnDecl) {
	if len(d.TypeParams) > 0 {
		errf(d.Pos, "an extern fn cannot be generic: C has one function per symbol")
	}
	if len(d.Decreases) > 0 {
		throw(diag.Errorf(d.Decreases[0].Info().Pos, "an extern fn has no 'decreases': it is trusted to terminate").
			Note("remove the clause; C code is not checked"))
	}
	if d.Name == "main" {
		errf(d.Pos, "'main' cannot be an extern fn")
	}
	for _, p := range d.Params {
		if ft, ok := p.Ty.(*syntax.TFn); ok {
			c.checkCallbackType(d, ft) // callback.go
			continue
		}
		if !c.externParam(p.Ty) {
			throw(diag.Errorf(p.Ty.TPos(), "extern fn '%s' cannot take a parameter of type %s", d.Name, syntax.TypeString(p.Ty)).
				Note(externNote))
		}
	}
	checkWrites(d)
	if d.Parallel {
		for _, p := range d.Params {
			t := p.Ty
			if r, ok := t.(*syntax.TRef); ok {
				t = r.Inner
			}
			n, named := t.(*syntax.TNamed)
			if _, fn := t.(*syntax.TFn); fn || named && c.externs[n.Name] != nil {
				throw(diag.Errorf(d.ParallelPos, "extern fn '%s' cannot be 'parallel': its parameter '%s' is a C handle or a callback", d.Name, p.Name).
					Note("several iterations could reach the same C object at once"))
			}
		}
		if d.Ret != nil && len(d.Ret.Tys) == 1 {
			if n, ok := d.Ret.Tys[0].(*syntax.TNamed); ok && c.externs[n.Name] != nil {
				throw(diag.Errorf(d.ParallelPos, "extern fn '%s' cannot be 'parallel': it returns a C handle", d.Name).
					Note("freeing one calls C code that may do anything"))
			}
		}
	}
	if d.Ret == nil {
		return
	}
	if len(d.Ret.Tys) != 1 {
		throw(diag.Errorf(d.Pos, "an extern fn returns one value, not a tuple").
			Note("a C function has one result; add another extern fn for each other value"))
	}
	switch t := d.Ret.Tys[0].(type) {
	case *syntax.TInt, *syntax.TNat, *syntax.TBool, *syntax.TFloat, *syntax.TStr, *syntax.TUnit, *syntax.TU64, *syntax.TI128:
		return
	case *syntax.TNamed:
		if c.externs[t.Name] != nil || c.namesCStruct(t) {
			return
		}
	}
	throw(diag.Errorf(d.Ret.Tys[0].TPos(), "extern fn '%s' cannot return %s", d.Name, syntax.TypeString(d.Ret.Tys[0])).
		Note(externNote))
}

// checkWrites checks the 'writes' clause of an extern fn: each name is
// a parameter that borrows an array.
func checkWrites(d *syntax.FnDecl) {
	seen := map[string]bool{}
	for _, w := range d.Writes {
		if seen[w.Name] {
			errf(w.Pos, "'writes' names '%s' twice", w.Name)
		}
		seen[w.Name] = true
		var ty syntax.TypeExpr
		for _, p := range d.Params {
			if p.Name == w.Name {
				ty = p.Ty
			}
		}
		if ty == nil {
			throw(diag.Errorf(w.Pos, "'writes' names '%s', which is not a parameter of '%s'", w.Name, d.Name).
				Note("name the borrowed array parameters that the C function fills or changes"))
		}
		r, ref := ty.(*syntax.TRef)
		if ref {
			if _, ok := r.Inner.(*syntax.TArr); ok {
				continue
			}
		}
		err := diag.Errorf(w.Pos, "'writes' needs a borrowed array, but '%s' is %s", w.Name, syntax.TypeString(ty))
		switch ty.(type) {
		case *syntax.TArr:
			err.Note("an array passed by value moves into C, which owns it and may write it: borrow it with '&%s', or remove the name", syntax.TypeString(ty))
		case *syntax.TRef:
			if n, ok := r.Inner.(*syntax.TNamed); ok && n.Name == "text" {
				err.Note("a text does not change in place: let C fill a buffer of bytes, '%s: &arr(u8, n)'", w.Name)
				break
			}
			err.Note("to get a single value back, pass an array of one element: '%s: &arr(i32, 1)'", w.Name)
		default:
			err.Note("to get a single value back, pass an array of one element: '%s: &arr(i32, 1)'", w.Name)
		}
		throw(err)
	}
	arrays := map[string]bool{} // the borrowed ones
	for _, p := range d.Params {
		if r, ok := p.Ty.(*syntax.TRef); ok {
			_, arrays[p.Name] = r.Inner.(*syntax.TArr)
		}
	}
	// 'a[0] == old(a)[0] + 1' about an array that keeps its contents is
	// false, and a false 'ensures' would prove anything at the calls.
	for _, q := range d.Ensures {
		walkExpr(q, func(x syntax.Expr) {
			c, ok := x.(*syntax.CallE)
			if !ok || c.Name != "old" || len(c.Args) != 1 {
				return
			}
			if v := rootVar(c.Args[0]); v != nil && arrays[v.Name] && !seen[v.Name] {
				throw(diag.Errorf(c.Pos, "'old(%s)' in an extern fn that does not say it writes '%s'", v.Name, v.Name).
					Note("add 'writes %s' if the C function changes it; without the clause the contents stay the same, so write '%s'", v.Name, v.Name))
			}
		})
	}
}

// externParam tells whether t may be a parameter of an extern fn.
func (c *checker) externParam(t syntax.TypeExpr) bool {
	if r, ok := t.(*syntax.TRef); ok {
		t = r.Inner
	}
	switch t := t.(type) {
	case *syntax.TInt, *syntax.TNat, *syntax.TBool, *syntax.TFloat, *syntax.TStr, *syntax.TU64, *syntax.TI128:
		return true
	case *syntax.TArr:
		switch el := t.Elem.(type) {
		case *syntax.TInt, *syntax.TBool, *syntax.TFloat, *syntax.TU64, *syntax.TI128:
			return true
		case *syntax.TNat:
			return el.Fixed != "" // arr(u8, n) is a uint8_t buffer
		case *syntax.TNamed:
			return c.namesCStruct(el) && len(el.Args) == 0 // an array of C structs
		}
	case *syntax.TNamed:
		return t.Name == "text" || c.externs[t.Name] != nil || c.namesCStruct(t)
	}
	return false
}

// namesCStruct tells whether t names an extern struct, or an instance of
// a generic one (signatures are looked at before they are resolved).
func (c *checker) namesCStruct(t *syntax.TNamed) bool {
	td := c.genRecs[t.Name]
	return c.isCStruct(t.Name) || td != nil && td.CStruct
}

// handleType elaborates a use of an extern type: it has no indices.
func handleType(t *syntax.TNamed) Ty {
	if len(t.Args) > 0 || len(t.TypeArgs) > 0 {
		errf(t.Pos, "the extern type '%s' has no indices or type arguments", t.Name)
	}
	return TyHandle{t.Name}
}
