package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Growable arrays. An array of any element type may grow at its end
// and shrink from it; this is how arrays of records and texts are built
// at all, since no single value could fill every slot (linarr.go):
//
//   - arr_empty[T = order](cap) is an empty arr(order, 0) with room for
//     cap elements (cap >= 0 proved);
//   - arr_push(a, x) moves a and x in and gives arr(T, n + 1), with x at
//     index n (for int/bool arrays the contents say so);
//   - arr_pop(a) needs n > 0 and gives (x, arr(T, n - 1)): the last
//     element, moved out, and the rest (contents unchanged).
//
// Every element of an arr(T, n) exists, so a read never sees a missing
// one. In C an array carries its capacity (tl_arr_*.cap, 0 when it is
// exactly len): arr_push doubles the buffer when it is full (amortized
// O(1)), arr_pop keeps it.

// growBuiltins are the built-ins of growable arrays.
var growBuiltins = map[string]bool{"arr_empty": true, "arr_push": true, "arr_pop": true}

func init() {
	for n := range growBuiltins {
		builtins[n] = true
	}
}

// growBuiltin checks arr_empty, arr_push and arr_pop.
func (fs *fstate) growBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	if fs.erased > 0 {
		errf(e.Pos, "erased code (an assert or a lemma argument) cannot call '%s': it never runs", e.Name)
	}
	switch e.Name {
	case "arr_empty":
		el := fs.arrEmptyElem(e)
		fs.arity(&syntax.CallE{Node: e.Node, Name: e.Name, Args: e.Args}, 1) // T read above
		n := fs.wantInt(e.Args[0], fs.infer(e.Args[0]))
		fs.prove(static.Bin(">=", n, static.Int(0)), e.Args[0].Info().Pos, "array capacity may be negative")
		var data static.Term
		if s, ok := fs.c.dataSort(el); ok {
			data = fs.fresh("arr_empty", s)
		}
		return TyArr{el, static.Int(0), data}
	case "arr_push":
		fs.arity(e, 2)
		// A literal cannot read the array. Delay it until we know the
		// element type, even for arr_push(arr_empty[T = i128](1), ...).
		// Other values may read a before it moves, as in arr_push(a, len(a)).
		var vt Ty
		if !signedLiteral(e.Args[1]) {
			var want expect
			if v, ok := e.Args[0].(*syntax.VarE); ok {
				if b := fs.lookupBinding(v.Name); b != nil {
					if a, ok := b.ty.(TyArr); ok {
						want = fs.wantElem(a.Elem)
					}
				}
			}
			vt = fs.inferExpect(e.Args[1], want)
		}
		a := fs.growArr(e)
		if vt == nil {
			vt = fs.inferExpect(e.Args[1], fs.wantElem(a.Elem))
		}
		if !hasErr(vt) && !fs.fitsElem(vt, a.Elem, e.Args[1], e.Args[1].Info().Pos, "the value") {
			err := diag.Errorf(e.Args[1].Info().Pos, "cannot push %s onto an array of %s", shape(vt), elemName(a.Elem))
			if tr, ok := syntax.DynTrait(a.Elem.Name); ok {
				err = err.Note("pack the value first: arr_push(a, dyn %s(x))", tr)
			}
			throw(err)
		}
		var data static.Term
		if a.Data != nil {
			data = static.Store(a.Data, a.Len, fs.stored(a, vt)) // rows.go
		}
		return TyArr{a.Elem, static.Bin("+", a.Len, static.Int(1)), data}
	}
	// arr_pop
	fs.arity(e, 1)
	a := fs.growArr(e)
	fs.prove(static.Bin(">", a.Len, static.Int(0)), e.Pos, fmt.Sprintf("arr_pop needs a non-empty array, but '%s' may be empty", describe(e.Args[0])),
		"test len(a) > 0 first, or state it in a 'requires'")
	last := static.Bin("-", a.Len, static.Int(1))
	x := fs.readElem(a, last, "arr_pop("+exprName(e.Args[0])+")")
	return TyTup{[]Ty{x, TyArr{a.Elem, last, a.Data}}}
}

// growArr infers the array argument of arr_push or arr_pop: an owned
// array (not a text), moved into the call.
func (fs *fstate) growArr(e *syntax.CallE) TyArr {
	t := fs.infer(e.Args[0])
	if hasErr(t) {
		fs.taint++
		return TyArr{Elem: Elem{Kind: syntax.RInt}, Len: fs.fresh("", static.SInt)}
	}
	a, ok := t.(TyArr)
	if !ok {
		errf(e.Args[0].Info().Pos, "'%s' expects an array, found %s", e.Name, shape(t))
	}
	if a.Elem.Kind == syntax.RByte {
		throw(diag.Errorf(e.Args[0].Info().Pos, "'%s' works on arrays, not texts", e.Name).
			Note("a text grows with append_byte(t, b) or append_text(t, u)"))
	}
	return a
}

// arrEmptyElem is the element type of arr_empty[T = ...](cap) (cgen
// takes it from the result's runtime type).
func (fs *fstate) arrEmptyElem(e *syntax.CallE) Elem {
	if len(e.StaticArgs) != 1 || e.StaticArgs[0].Name != "T" {
		throw(diag.Errorf(e.Pos, "arr_empty takes its element type: arr_empty[T = int](cap)").
			Note("the element type is any array element: int, a u8, bool, float, str, an enum, a record or text"))
	}
	return fs.c.arrElemOf(fs.c.elemTypeArgOf(e.StaticArgs[0]))
}
