package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Arrays of linear values: a linear enum (arr(slot, n) with 'enum slot
// { Empty, Full(o: order) }'), a record (arr(order, n)) or a text
// (arr(text, n)). Elements are written without indices, so each read
// gets fresh ones plus the type's invariant (elemValue); no contents
// are tracked. An element is never copied or dropped silently:
//
//   - a[i] is a place, like a field v.f: it borrows the element ('match
//     a[i]' is a borrowed match, a '&' argument borrows, 'a[i] == V'
//     tests the tag), and using it by value is an error (infer);
//   - replace(a, i, v) moves v into slot i and gives the old element
//     back, owned; 'a[i] = v' is rejected, since it would drop the old one;
//   - arr_new(n, V) needs a variant V without fields (every slot points
//     at its one shared static node, which freeing leaves alone), so
//     nothing is copied; a record or a text has no such value, so those
//     arrays start empty, arr_empty[T = order](cap), and grow with
//     arr_push(a, x) (x moved in at index n) and shrink with arr_pop(a)
//     (the last element moved out), which also work for every other
//     element type (grow.go);
//   - free(a) frees every element, then the array (cgen).
//
// replace writes the array: computeWrites counts it, so a function that
// replaces into a '&' parameter is a writer, and it is logged in
// fs.wrote. A borrowed 'match' on an element rejects arms that write or
// use up the array (an element borrowed by the arm could be swapped out
// and freed); a call rejects an element argument next to a writable or
// moved argument of the same array (noOverlap and the moved-and-borrowed
// check, through placePath).

// placePath splits a place into its root variable and its path: field
// names, and "[]" for an element of an array (nil, nil if e is not a
// place). Two places overlap when one path is a prefix of the other.
func placePath(e syntax.Expr) (*syntax.VarE, []string) {
	var parts []string
	for {
		switch x := e.(type) {
		case *syntax.VarE:
			for i, j := 0, len(parts)-1; i < j; i, j = i+1, j-1 {
				parts[i], parts[j] = parts[j], parts[i]
			}
			return x, parts
		case *syntax.FieldE:
			parts = append(parts, x.Field)
			e = x.X
		case *syntax.IndexE:
			parts = append(parts, "[]")
			e = x.Arr
		case *syntax.SliceE: // a view: the array it is a part of (view.go)
			e = x.Arr
		default:
			return nil, nil
		}
	}
}

// elemRoot returns the element a place passes through (a[i] in
// a[i].f.g), or nil.
func elemRoot(e syntax.Expr) *syntax.IndexE {
	for {
		switch x := e.(type) {
		case *syntax.FieldE:
			e = x.X
		case *syntax.IndexE:
			return x
		default:
			return nil
		}
	}
}

// linStoreErr rejects 'a[i] = v' on an array of linear values.
func linStoreErr(s *syntax.AssignIdxS, a TyArr) *diag.Error {
	return diag.Errorf(s.Pos, "cannot assign to an element of '%s': it holds %s values, and the old one would be dropped without being freed", describe(s.Arr), elemName(a.Elem)).
		Note("use 'let old = replace(%s, i, v);' to swap the new value in and get the old one back, then use it up", describe(s.Arr))
}

// replace checks replace(a, i, v): a must be an array of linear values
// that may be changed (owned, a '&' parameter or a field of one, not a
// part of a borrowed value). v is moved into slot i, and the old
// element is the result, owned and with fresh indices.
func (fs *fstate) replace(e *syntax.CallE) Ty {
	fs.noGhost(e)
	fs.arity(e, 3)
	const what = "cannot replace an element of this array"
	if fs.erased > 0 {
		errf(e.Pos, "erased code (an assert or a lemma argument) cannot write into an array: it never runs")
	}
	arr := e.Args[0]
	fs.heldElem(arr, e.Args[1:]...)
	fs.parWrite(arr, e.Pos) // parallel.go
	fs.writesPlace(arr, e.Pos)
	own := fs.parPlace(arr)
	a := fs.borrow(arr)
	if a.Elem.Kind == syntax.RByte {
		throw(diag.Errorf(e.Pos, "cannot replace a byte of the text '%s': texts are immutable", describe(arr)).
			Note("build a new one with append_byte, append_text, concat or slice"))
	}
	var root *binding
	var parts []string
	switch x := arr.(type) {
	case *syntax.VarE:
		if fs.readOnly(x) {
			throw(fs.readOnlyErr(arr, e.Pos, what))
		}
		root = fs.lookupBinding(x.Name)
	case *syntax.FieldE:
		root, parts = fs.fieldTarget(x, what)
	case *syntax.IndexE:
		fs.rowWrite(arr) // a row in place: replace(g[r], i, v) (rows.go)
	}
	_, gone := fs.consumed[root]
	i := fs.wantInt(e.Args[1], fs.infer(e.Args[1]))
	fs.boundsCheck(e.Args[1].Info().Pos, arr, i, a, &e.RTCheck, &e.RTProved)
	fs.inRegion(own, i, e.Args[1].Info().Pos)
	vt := fs.inferExpect(e.Args[2], fs.wantElem(a.Elem))
	if !hasErr(vt) && !fs.fitsElem(vt, a.Elem, e.Args[2], e.Args[2].Info().Pos, "the value") {
		errf(e.Args[2].Info().Pos, "cannot put %s into an array of %s", shape(vt), elemName(a.Elem))
	}
	if at, now := fs.consumed[root]; root != nil && now && !gone {
		throw(diag.Errorf(at, "'%s' is used up while one of its elements is being replaced", root.name).
			Note("compute the new element with 'let' before the call"))
	}
	if root != nil {
		fs.wrote = append(fs.wrote, root)
	}
	display := fmt.Sprintf("%s[...]", exprName(arr))
	if ie, ok := arr.(*syntax.IndexE); ok {
		return fs.replaceInRow(ie, a, i, vt, display, e.Pos)
	}
	if !fs.c.linElem(a.Elem) || a.Data != nil && a.Data.Sort().IsStructArray() {
		return fs.replaceCopy(e, root, parts, i, vt, display)
	}
	if isRow(a.Elem) && a.Data != nil && !hasErr(vt) {
		return fs.storeRow(arr, root, a, i, fs.stored(a, vt), e.Pos) // the rows (rows.go)
	}
	return fs.elemValue(a.Elem, display)
}

// replaceCopy finishes replace(a, i, v) on an array of copyable values
// (a generic function over T: type swaps ints too): the old element is
// read after v was computed (v may have written a), and for tracked
// contents the store is recorded like 'a[i] = v' (in a record's slot,
// whose invariants are proved again).
func (fs *fstate) replaceCopy(e *syntax.CallE, root *binding, parts []string, i static.Term, vt Ty, display string) Ty {
	arr := e.Args[0]
	_, isField := arr.(*syntax.FieldE)
	if isField && root != nil {
		sb, rest, commit := fs.intoTuple(root, parts)
		defer commit()
		root, parts = sb, rest
		isField = len(parts) > 0 // else the array is a part of a tuple
	}
	var cur TyArr
	if fe, ok := arr.(*syntax.FieldE); ok && isField {
		t, ok := fs.fieldPlace(fe).(TyArr)
		if !ok {
			return TyErr{}
		}
		cur = t
	} else if root != nil {
		t, ok := root.ty.(TyArr)
		if !ok {
			return TyErr{}
		}
		cur = t
	}
	old := fs.readElem(cur, i, display)
	if cur.Data == nil || root == nil || hasErr(vt) {
		return old
	}
	v := fs.stored(cur, vt)
	if isField {
		before, ok := root.ty.(TyRec)
		if !ok {
			return old
		}
		j := fs.slotOf(root, parts, arr, "cannot replace an element of this array")
		fs.setSlots(root, map[int]static.Term{j: static.Store(before.Idx[j], i, v)})
		fs.reprove(root, before, parts, e.Pos)
		return old
	}
	cur.Data = static.Store(cur.Data, i, v)
	root.ty = fs.named(root.name, cur, len(fs.vars))
	return old
}

// arrNewLinear checks arr_new(n, v) for a linear v: only a variant
// without fields of a linear enum may fill every slot (C shares its one
// static node, so nothing is copied).
func (fs *fstate) arrNewLinear(e *syntax.CallE, n static.Term, vt Ty) Ty {
	arg := e.Args[1]
	et, isEnum := vt.(TyEnum)
	if _, isDyn := dynOf(vt); !isEnum || isDyn {
		el, ok := elemOfTy(vt)
		if !ok {
			throw(diag.Errorf(arg.Info().Pos, "arr_new cannot fill an array with %s", shape(vt)))
		}
		throw(diag.Errorf(arg.Info().Pos, "arr_new cannot fill an array with %s: one value cannot fill every slot", shape(vt)).
			Note("start from an empty array and push the elements: 'var a = arr_empty[T = %s](n);' then 'a = arr_push(a, x);'", elemName(el)))
	}
	nullary := false
	switch x := arg.(type) {
	case *syntax.VarE:
		nullary = x.Ctor != nil && len(x.Ctor.Fields) == 0
	case *syntax.CallE:
		nullary = x.Ctor != nil && len(x.Args) == 0
	}
	if !nullary {
		def := fs.c.enums.at(et.Name)
		hint := "a variant without fields"
		for _, v := range def.Variants {
			if len(v.Fields) == 0 {
				hint = v.Name
				break
			}
		}
		throw(diag.Errorf(arg.Info().Pos, "arr_new can fill an array of the linear enum '%s' only with a variant without fields, not this value", et.Name).
			Note("one value cannot fill every slot; start from arr_new(n, %s) and put values in with replace(a, i, v)", hint))
	}
	return TyArr{Elem{Kind: syntax.REnum, Name: et.Name}, n, nil}
}

// matchElemWrites rejects a borrowed 'match' on an array element (or a
// part of one) whose arms write the array's root variable: replace could
// swap out the very element the arms borrow parts of, and its new owner
// could free them.
func (fs *fstate) matchElemWrites(e *syntax.MatchE, root *binding, mark int) {
	for _, w := range fs.wrote[mark:] {
		if w != root {
			continue
		}
		ie := elemRoot(e.Scrut)
		throw(diag.Errorf(e.Pos, "'%s' is changed while its element '%s' is being matched", root.name, describe(ie)).
			Note("the arms borrow parts of %s, which replace could swap out and free; match first, then replace after the 'match'", describe(ie)).
			Note("to take the element apart and change the array, swap it out first: 'let x = replace(%s, i, v); match x { ... }'", describe(ie.Arr)))
	}
}

// elemTagTest checks 'a[i] == V' or 'a[i] != V' for an array of a linear
// enum and a variant V: it borrows the element and looks
// at its tag only. Other comparisons are left to binary (nil).
func (fs *fstate) elemTagTest(e *syntax.BinE, ie *syntax.IndexE) Ty {
	c, ok := e.R.(*syntax.VarE)
	if !ok || fs.lookupBinding(c.Name) != nil || (fs.c.variants[c.Name] == nil && fs.c.genVariants[c.Name] == nil) {
		return nil
	}
	// Only arrays of linear enums: others compare copies as before (and
	// a[i] must not be checked twice).
	v, ok := ie.Arr.(*syntax.VarE)
	if !ok {
		return nil
	}
	b := fs.lookupBinding(v.Name)
	if b == nil {
		return nil
	}
	if a, ok := b.ty.(TyArr); !ok || a.Elem.Kind != syntax.REnum || !fs.c.linElem(a.Elem) {
		return nil
	}
	et, ok := fs.index(ie).(TyEnum)
	if !ok {
		return nil
	}
	return fs.tagTestOf(e, describe(ie), et, func() {})
}

// elemWant is the expected-type hint (fstate.want) for a value stored
// as an element of type el.
func elemWant(el Elem) string {
	if el == i128Elem {
		return "i128"
	}
	if el.Kind == syntax.REnum || el.Kind == syntax.RRec || el.Kind == syntax.RFn {
		return el.Name // a closure stored there gets the element's function type
	}
	return ""
}
