package check

import (
	"strings"
	"sync"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Arrays of arrays. An array may hold arrays, arr(arr(int), n), and
// texts, arr(text, n): its elements, *rows*, are linear like records
// (built with arr_empty and arr_push, borrowed in place as a[i], swapped
// with replace, freed with the array). A row's element is any copyable
// array element (int, a fixed width, bool, float, str, a copyable enum);
// rows of linear values (arr(arr(text))) are not supported.
//
// An array of rows tracks, as its contents (TyArr.Data), the rows'
// lengths: len(a[i]) is the entry i, so a[i][j] proves j < len(a[i])
// from what the program checked or stored. Joins, loop havoc, borrowed
// parameters (Post), record slots and old(a) all carry it as they carry
// int contents. The rows' own contents are not tracked: each read of a
// row has fresh contents. Writing into a row (a[i][j] = v, or passing
// a[i] to a '&' parameter that writes) never changes a length, so it is
// not a write of the outer array's contents (computeWrites' deep places).
//
// In static expressions the lengths are reachable only as len(a[i]):
// the array itself is not contents (sym.rows).

// rowInner maps a row's Elem.Name to its inner element type, so that
// Elem stays a comparable pair.
var rowInner sync.Map

func init() { rowInner.Store(textItem.Name, textElem) }

// rowItem is the element of an array whose elements are arrays of inner.
func rowItem(inner Elem) Elem {
	el := Elem{Kind: syntax.RArr, Name: "arr(" + elemName(inner) + ")"}
	rowInner.LoadOrStore(el.Name, inner)
	return el
}

// isRow reports whether el is an array (or a text) held as an element.
func isRow(el Elem) bool { return el.Kind == syntax.RArr }

// innerOf is the element type of the rows of an array of arrays.
func innerOf(el Elem) Elem {
	in, ok := rowInner.Load(el.Name)
	if !ok {
		panic("check: unknown row element " + el.Name)
	}
	return in.(Elem)
}

// rowValue is a row of length n read from an array: fresh contents.
func (fs *fstate) rowValue(el Elem, n static.Term, display string) TyArr {
	in := innerOf(el)
	var data static.Term
	if s, ok := fs.c.dataSort(in); ok {
		v := fs.fresh(display, s)
		fs.c.markElems(v, in)
		data = v
	}
	return TyArr{in, n, data}
}

// rowLen is the length stored for a row value v (nil if v is not one).
func rowLen(v Ty) static.Term {
	if a, ok := v.(TyArr); ok {
		return a.Len
	}
	return nil
}

// storeRow records, after replace(arr, i, v) on an array of rows a, the
// new row's length n at i: the array variable is rebound, or the
// record slot of a field place is set and the record's invariants are
// proved again. It returns the old row, of the length stored before.
func (fs *fstate) storeRow(arr syntax.Expr, root *binding, a TyArr, i, n static.Term, pos diag.Pos) Ty {
	display := exprName(arr) + "[...]"
	if a.Data == nil || root == nil {
		return fs.elemValue(a.Elem, display)
	}
	switch x := arr.(type) {
	case *syntax.VarE:
		cur, ok := root.ty.(TyArr)
		if !ok || cur.Data == nil {
			return fs.elemValue(a.Elem, display)
		}
		old := fs.readElem(cur, i, display)
		cur.Data = static.Store(cur.Data, i, n)
		root.ty = fs.named(root.name, cur, len(fs.vars))
		return old
	case *syntax.FieldE:
		before, ok := root.ty.(TyRec)
		_, parts := fieldPath(x)
		if !ok {
			return fs.elemValue(a.Elem, display)
		}
		j, ok := fs.c.recs.at(before.Name).Slots[strings.Join(parts, ".")]
		if !ok {
			return fs.elemValue(a.Elem, display) // a hole: nothing tracked
		}
		cur := before.Idx[j]
		old := fs.readElem(TyArr{a.Elem, a.Len, cur}, i, display)
		fs.setSlots(root, map[int]static.Term{j: static.Store(cur, i, n)})
		fs.reprove(root, before, parts, pos)
		return old
	}
	return fs.elemValue(a.Elem, display)
}

// rowWrite checks that the row place e (in 'e[j] = v') may be written:
// its array must be one we may change (owned or a '&' parameter, not a
// part of a borrowed value). Nothing tracked changes (a row's contents
// are fresh at each read, and its length stays), but the root is logged
// as written, like any write into it.
func (fs *fstate) rowWrite(e syntax.Expr) {
	root := rootVar(e)
	if root == nil {
		return // not a place: borrow reports it
	}
	b := fs.lookupBinding(root.Name)
	if b == nil {
		return
	}
	if b.view {
		throw(fs.readOnlyErr(root, e.Info().Pos, "cannot write into this array"))
	}
	fs.wrote = append(fs.wrote, b)
}

// rowsStatic is the error for an array of arrays used as contents in a
// static expression.
func rowsStatic(pos diag.Pos, name string) *diag.Error {
	return diag.Errorf(pos, "'%s' is an array of arrays; in a static expression write len(%s[i]) for a row's length", name, name).
		Note("the rows' contents are not tracked, only their lengths (and len(%s) for the number of rows)", name)
}

// noRows throws rowsStatic when rows is set; the error is opaque, so a
// clause of a generic instance (T = text, T = arr(int)) is dropped there.
func noRows(rows bool, pos diag.Pos, name string) {
	if rows {
		throwIf(true, rowsStatic(pos, name))
	}
}

// rowLenStatic converts len(a[i]), len(p.rows[i]) and len(old(a)[i])
// for an array of arrays: entry i of its tracked lengths.
func rowLenStatic(e syntax.Expr, look lookupFn, implicit implicitFn) (static.Term, bool) {
	ie, ok := e.(*syntax.IndexE)
	if !ok {
		return nil, false
	}
	var s sym
	switch x := ie.Arr.(type) {
	case *syntax.VarE:
		s, ok = look(x.Name)
	case *syntax.FieldE:
		s, ok = convField(x, look, false)
	case *syntax.CallE:
		if x.Name != "old" || len(x.Args) != 1 {
			return nil, false
		}
		if v, isVar := x.Args[0].(*syntax.VarE); isVar {
			s, ok = look("old " + v.Name)
		} else {
			s, ok = convField(x.Args[0], look, true)
		}
	default:
		return nil, false
	}
	if !ok || !s.rows || s.arrData == nil {
		return nil, false
	}
	i := conv(ie.Idx, look, implicit)
	wantSort(ie.Idx, i, static.SInt)
	return static.Select(s.arrData, i), true
}

// deepPlace reports whether the place e goes through an element of an
// array (a[i][j], p.rows[i], a[i].f): writing there never changes
// tracked contents (elements of arrays of linear values carry none of
// their own), so it is not a write of the root's contents.
func deepPlace(e syntax.Expr) bool {
	for {
		switch x := e.(type) {
		case *syntax.IndexE:
			return true
		case *syntax.FieldE:
			e = x.X
		default:
			return false
		}
	}
}
