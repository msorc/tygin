package check

import (
	"fmt"
	"strings"
	"sync"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Arrays of arrays. An array may hold arrays, arr(arr(int), n), and
// texts, arr(text, n): its elements, *rows*, are linear like records
// (built with arr_empty and arr_push, borrowed in place as a[i], swapped
// with replace, freed with the array). A row's element is any array
// element but a function value.
//
// An array of rows tracks, as its contents (TyArr.Data), its rows:
//
//   - When a row's own contents are tracked (every element that an array
//     tracks, texts by their lengths, rows again), the contents are
//     two-dimensional (Sort.Is2D, rows2D): entry i is row i, its cells
//     with its length (static/rowsort.go: static.Row, RowCells, RowLen).
//     So g[i][j] reads D[i][j], a write g[i][j] = v stores
//     D[i := D[i][j := v]], and every write into a row is a write of the
//     outer array's contents that keeps every row's length.
//   - Otherwise (texts' bytes, rows of strs, payload enums and records
//     that are not tracked) only the rows' lengths: entry i is len(a[i]),
//     and a row read has fresh contents.
//
// Rows of rows are the same one level down: a write g[i][j][k] = v is a
// write of the row g[i][j] in g[i], which is a write of the row g[i] in g
// (storeIntoRow). The frame below speaks of the outer lengths only.
//
// Joins, loop havoc, borrowed parameters (Post), record slots and old(a)
// carry them as they carry int contents. A write through an element (a
// deep place: a[i][j] = v, a[i] lent to a writing '&' parameter) changes
// no length, so the write analysis has two modes: computeWrites(..,
// true) (c.dataWrites) leaves deep writes out and decides whether
// lengths may change; c.writes counts them too. A two-dimensional array
// written only deeply gets fresh contents with its lengths kept
// (keepLens: in loop havoc, havocRows, and in a callee's Post).
//
// Arrays of structs use the same machinery (writtenInside): there too a
// deep write changes the contents (structarr.go).
//
// In static expressions a two-dimensional array is contents (g, g[i],
// g[i][j], old(g)[i][j]; sym.grid) outside generic instances; the
// lengths are len(a[i]) for every array of rows.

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

// rows2D is the sort of the contents of an array of rows el, if it tracks
// its rows' contents as a two-dimensional term: rows whose own contents are tracked (not a
// text's bytes: those stay untracked, as in arr(text)).
func (c *checker) rows2D(el Elem) (static.Sort, bool) {
	if !isRow(el) || el == textItem {
		return 0, false
	}
	cells, ok := c.dataSort(innerOf(el))
	if !ok {
		return 0, false
	}
	return static.RowsOf(cells)
}

// rowEntry is what an array of rows stores for the row v: its contents
// with its length, or its length alone when the contents are untracked.
func rowEntry(v TyArr) static.Term {
	if v.Elem.Kind != syntax.RByte && v.Data != nil {
		return static.Row(v.Data, v.Len)
	}
	return v.Len
}

// rowLen is the length stored for a row value v (nil if v is not one).
func rowLen(v Ty) static.Term {
	if a, ok := v.(TyArr); ok {
		return a.Len
	}
	return nil
}

// stored is the term the contents of a keep for the value vt: elemIdx,
// or a fresh one of the right sort when vt has none (a poisoned value,
// "some float"). Every write into tracked contents goes through it: one
// that were skipped would leave the old value in place for the checker.
func (fs *fstate) stored(a TyArr, vt Ty) static.Term {
	want := static.ElemOf(a.Data.Sort())
	if r, ok := vt.(TyRec); ok && want.IsStruct() && r.Name == want.StructName() {
		return static.Struct(want, r.Idx) // structarr.go
	}
	if t, ok := vt.(TyTup); ok && want.IsStruct() {
		return fs.tupStructOf(want, t) // tuparr.go
	}
	if n := rowLen(vt); n != nil && a.Data.Sort().Is2D() && elemIdx(vt).Sort() != want {
		v := fs.fresh("", want)
		fs.assume(static.Eq(static.RowLen(v), n))
		return v
	}
	return fs.storedAs(want, vt)
}

// storedAs is the term of sort want for the scalar vt, or a fresh one.
func (fs *fstate) storedAs(want static.Sort, vt Ty) static.Term {
	if v := elemIdx(vt); v != nil && v.Sort() == want {
		return v
	}
	return fs.fresh("", want)
}

// keepLens is the fact that the rows of the two-dimensional contents
// after have the lengths of the rows of before: a write into rows never
// changes their lengths. n, if known, is the number of rows: the
// quantifier is guarded by it, so that a goal that does not hold gets a
// counterexample rather than a timeout.
func keepLens(after, before, n static.Term) static.Term {
	k := &static.Var{ID: boundID(), Display: "k", S: static.SInt}
	body := static.Eq(static.RowLen(static.Select(after, k)), static.RowLen(static.Select(before, k)))
	if n != nil {
		body = static.Implies(static.And(static.Bin("<=", static.Int(0), k), static.Bin("<", k, n)), body)
	}
	return &static.Quant{All: true, Vars: []*static.Var{k}, Body: body}
}

// storeRow records, after replace(arr, i, v) on an array of rows a, the
// new row's entry x (rowEntry) at i: the array variable is rebound, or
// the record slot of a field place is set and the record's invariants
// are proved again. It returns the old row, as stored before.
func (fs *fstate) storeRow(arr syntax.Expr, root *binding, a TyArr, i, x static.Term, pos diag.Pos) Ty {
	display := exprName(arr) + "[...]"
	if a.Data == nil || root == nil {
		return fs.elemValue(a.Elem, display)
	}
	switch y := arr.(type) {
	case *syntax.VarE:
		cur, ok := root.ty.(TyArr)
		if !ok || cur.Data == nil {
			return fs.elemValue(a.Elem, display)
		}
		old := fs.readElem(cur, i, display)
		cur.Data = static.Store(cur.Data, i, x)
		root.ty = fs.named(root.name, cur, len(fs.vars))
		return old
	case *syntax.FieldE:
		_, parts := fieldPath(y)
		root, parts, commit := fs.intoTuple(root, parts)
		defer commit()
		if cur, ok := root.ty.(TyArr); ok && cur.Data != nil && len(parts) == 0 {
			old := fs.readElem(cur, i, display) // the array is a part of a tuple
			cur.Data = static.Store(cur.Data, i, x)
			root.ty = fs.named(root.name, cur, len(fs.vars))
			return old
		}
		before, ok := root.ty.(TyRec)
		if !ok {
			return fs.elemValue(a.Elem, display)
		}
		j, ok := fs.c.recs.at(before.Name).Slots[strings.Join(parts, ".")]
		if !ok {
			return fs.elemValue(a.Elem, display) // a hole: nothing tracked
		}
		cur := before.Idx[j]
		old := fs.readElem(TyArr{a.Elem, a.Len, cur}, i, display)
		fs.setSlots(root, map[int]static.Term{j: static.Store(cur, i, x)})
		fs.reprove(root, before, parts, pos)
		return old
	}
	return fs.elemValue(a.Elem, display)
}

// rowPlace is a record to re-prove after a write into a row of an
// array held in one of its fields.
type rowPlace struct {
	b      *binding
	before TyRec
	parts  []string
	elem   *syntax.IndexE // set when b stands for this element (elemStandIn)
	up     *rowPlace      // the record that holds the element's array, if any
}

// reproveUp proves again the invariants of the record at rp and of those
// around it (nil: none).
func (fs *fstate) reproveUp(rp *rowPlace, pos diag.Pos) {
	for ; rp != nil; rp = rp.up {
		fs.reprove(rp.b, rp.before, rp.parts, pos)
	}
}

// writtenInside reports whether contents of sort s change by a write into
// an element (a[i][j] = v, a[i].x = v, f(a[i])): rows and structs. Other
// elements are scalars, or carry nothing tracked.
func writtenInside(s static.Sort) bool { return s.Is2D() || s.IsStructArray() }

// storeIntoRow writes the row place ie (g[i], read just before with its
// index kept in fs.rowIdx) of a two-dimensional array, or the struct
// place ie of an array of structs (structarr.go): element i becomes
// f(row i), stored back into g (a variable, or the slot of a record's
// field; keep, if set, sees the record first). It returns the record to
// re-prove, if any: for a place inside a record that is itself an element
// (a[k].rows[i]), a stand-in for that record, which goes back into its own
// array. A write into an untracked array changes nothing tracked.
func (fs *fstate) storeIntoRow(ie *syntax.IndexE, f func(row static.Term) static.Term, keep func(*binding)) *rowPlace {
	i, ok := fs.rowIdx[ie]
	if !ok {
		return nil
	}
	inVar := func(b *binding) {
		cur, ok := b.ty.(TyArr)
		if !ok || cur.Data == nil || !writtenInside(cur.Data.Sort()) {
			return
		}
		cur.Data = static.Store(cur.Data, i, f(static.Select(cur.Data, i)))
		b.ty = fs.named(b.name, cur, len(fs.vars))
		fs.wrote = append(fs.wrote, b)
	}
	switch x := ie.Arr.(type) {
	case *syntax.IndexE:
		// An element of a row (g[r][i], or a row of a row): the row
		// changes, and goes back into its own array.
		return fs.storeIntoRow(x, func(row static.Term) static.Term {
			if !writtenInside(static.CellsOf(row.Sort())) {
				return row
			}
			return static.SetCell(row, i, f(static.Select(static.RowCells(row), i)))
		}, keep)
	case *syntax.VarE:
		if b := fs.lookupBinding(x.Name); b != nil {
			inVar(b)
		}
	case *syntax.FieldE:
		root, parts := fieldPath(x)
		var b *binding
		var elem *syntax.IndexE
		if root != nil {
			b = fs.lookupBinding(root.Name)
		} else {
			// In a record that is itself an element (a[k].rows[i],
			// a[k].verts[i]): a stand-in for that record (slots.go).
			b, parts = fs.elemStandIn(x, "")
			elem = elemRoot(x)
		}
		if b == nil {
			return nil
		}
		b, parts, commit := fs.intoTuple(b, parts)
		defer commit()
		if len(parts) == 0 {
			inVar(b) // the array is a part of a tuple
			return nil
		}
		before, ok := b.ty.(TyRec)
		if !ok {
			return nil
		}
		j, ok := fs.c.recs.at(before.Name).Slots[strings.Join(parts, ".")]
		if !ok || !writtenInside(before.Idx[j].Sort()) {
			return nil
		}
		if keep != nil {
			keep(b)
		}
		cur := before.Idx[j]
		fs.setSlots(b, map[int]static.Term{j: static.Store(cur, i, f(static.Select(cur, i)))})
		rp := &rowPlace{b: b, before: before, parts: parts, elem: elem}
		if elem != nil {
			rp.up = fs.putElem(elem, b, []int{j}, keep)
		}
		return rp
	}
	return nil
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

// rowsStatic is the error for an array of rows whose contents are not
// tracked (or not here) used as contents in a static expression.
func rowsStatic(pos diag.Pos, name string) *diag.Error {
	return diag.Errorf(pos, "'%s' is an array of arrays whose rows' contents are not tracked here; in a static expression write len(%s[i]) for a row's length", name, name).
		Note("texts, rows of strs, payload enums and records with such fields are known by their lengths (and len(%s) for the number of rows), and so are all rows in a generic instance", name)
}

// noRows throws rowsStatic when s is an array of rows whose contents
// are not usable here; the error is opaque, so a clause of a generic
// instance (T = text, T = arr(int)) is dropped there.
func noRows(s sym, pos diag.Pos, name string) {
	if s.rows && !s.grid {
		throwIf(true, rowsStatic(pos, name))
	}
}

// gridSym gives the rows and grid marks of the sym of an array whose
// element is el and contents data: grid when its rows' contents are
// tracked and usable as contents, which they are not in a generic
// instance (a clause about T = arr(int) there is dropped).
func gridSym(el Elem, data static.Term, inst bool) (rows, grid bool) {
	rows = isRow(el)
	grid = rows && !inst && data != nil && data.Sort().Is2D()
	return
}

// rowLenStatic converts len(a[i]), len(p.rows[i]), len(old(a)[i]) and
// len(a[i][j]) for an array of arrays: the length tracked for row i.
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
		if s, ok = elemField(x, look, implicit); !ok {
			s, ok = convField(x, look, false)
		}
	case *syntax.IndexE: // a row of a row
		if s, ok = rowsOfRow(x, look, implicit); !ok {
			return nil, false
		}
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
	if s.arrData.Sort().Is2D() {
		return static.RowLen(static.Select(s.arrData, i)), true
	}
	return static.Select(s.arrData, i), true
}

// rowsOfRow is the sym of a[i] where that is itself an array of rows with
// tracked contents: ok is false for any other element.
func rowsOfRow(e *syntax.IndexE, look lookupFn, implicit implicitFn) (sym, bool) {
	root := syntax.Expr(e)
	for ie, ok := root.(*syntax.IndexE); ok; ie, ok = root.(*syntax.IndexE) {
		root = ie.Arr
	}
	if v, ok := root.(*syntax.VarE); ok {
		if s, found := look(v.Name); !found || s.rows && !s.grid || s.arrData == nil {
			return sym{}, false // the caller has the error for it
		}
	}
	arr := conv(e.Arr, look, implicit)
	if !arr.Sort().Is2D() || !static.CellsOf(arr.Sort()).Is2D() {
		return sym{}, false
	}
	return dataSym(convElem(e, look, implicit)), true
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
		case *syntax.SliceE: // a view writes the cells of its array
			e = x.Arr
		default:
			return false
		}
	}
}

// replaceInRow finishes replace(g[r], i, v), where the array is the row
// g[r] (a, read in place): the old element is read from the row as it
// is after v was computed, and for a two-dimensional g the row with v
// at i is stored back (storeIntoRow).
func (fs *fstate) replaceInRow(ie *syntax.IndexE, a TyArr, i static.Term, vt Ty, display string, pos diag.Pos) Ty {
	var old Ty
	if a.Data != nil && !hasErr(vt) {
		x := fs.stored(a, vt)
		rp := fs.storeIntoRow(ie, func(row static.Term) static.Term {
			old = fs.readElem(TyArr{a.Elem, a.Len, static.RowCells(row)}, i, display)
			return static.SetCell(row, i, x)
		}, nil)
		fs.reproveUp(rp, pos)
	}
	if old == nil {
		old = fs.readElem(a, i, display) // untracked: the row's contents are fresh per read
	}
	return old
}

// rowWritesIn collects the roots written inside e through an element
// (deep places, which assignedIn leaves out): a[r][i] = v, a[i].x = v,
// p.rows[r][i] = v, replace(a[r], i, v), and a[r], or a itself, passed to
// a function that may write it. For a two-dimensional array that changes the rows'
// contents but not their lengths (havocRows).
func (c *checker) rowWritesIn(e syntax.Expr, out map[string]bool) {
	mark := func(x syntax.Expr) {
		if v := rootVar(x); v != nil && deepPlace(x) {
			out[v.Name] = true
		}
	}
	walkWrites(e, func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.BlockE:
			for _, s := range x.Stmts {
				switch s := s.(type) {
				case *syntax.AssignIdxS:
					mark(s.Arr)
				case *syntax.AssignFieldS:
					mark(s.Place)
				}
			}
		case *syntax.CallE:
			if (x.Name == "replace" || x.Name == "try_set") && len(x.Args) > 0 {
				mark(x.Args[0])
			}
			w := callWrites(c.writeSets, x, baseName)
			for j, a := range x.Args {
				// Also the whole array or record: f(g) may write g's rows.
				if v := rootVar(a); v != nil && j < len(w) && w[j] {
					out[v.Name] = true
				}
			}
		}
	})
}

// havocRows forgets what a loop (or a failed statement) may have written
// into the rows of the two-dimensional arrays b holds: their contents
// become fresh with every row's length kept (keepLens), and a record's
// invariant is assumed again. Of the structs of an array it forgets the
// fields written (keepFields); ws is nil if those are not known.
func (fs *fstate) havocRows(b *binding, ws *slotWrites) {
	paths := []string{""}
	if ws != nil {
		paths = ws.paths[b.name]
	}
	switch t := b.ty.(type) {
	case TyArr:
		if t.Data == nil || !writtenInside(t.Data.Sort()) {
			return
		}
		v := fs.fresh(b.name, t.Data.Sort())
		if v.S.Is2D() {
			fs.assume(keepLens(v, t.Data, t.Len))
		} else {
			fs.keepPaths(v, t.Data, t.Len, paths, "")
		}
		t.Data = v
		b.ty = t
	case TyTup:
		es := make([]Ty, len(t.Elems))
		for i, x := range t.Elems {
			part := &binding{name: fmt.Sprintf("%s.%d", b.name, i), ty: x}
			fs.havocRows(part, nil)
			es[i] = part.ty
		}
		b.ty = TyTup{es}
	case TyRec:
		def := fs.c.recs.at(t.Name)
		idx := append([]static.Term(nil), t.Idx...)
		changed := false
		for _, q := range def.Paths {
			j := def.Slots[q]
			if !writtenInside(idx[j].Sort()) {
				continue
			}
			if ws != nil && !ws.may(b.name, q) {
				continue
			}
			v := fs.fresh(b.name+"."+q, idx[j].Sort())
			if n := fs.c.slotLen(def, t.Idx, strings.Split(q, ".")); v.S.Is2D() {
				fs.assume(keepLens(v, idx[j], n))
			} else {
				fs.keepPaths(v, idx[j], n, paths, q)
			}
			idx[j] = v
			changed = true
		}
		if !changed {
			return
		}
		r := TyRec{t.Name, idx, t.Copy}
		for _, h := range fs.c.tyInvariants(r) {
			fs.assume(h)
		}
		b.ty = r
	}
}

// fnValues tells which calls inside e may be through a function value: a
// field call, one of a bound local of function type, or one of a name that
// the function (or e) declares itself, whatever is bound to it here: a
// 'let f = ...' inside e may hide it.
func (fs *fstate) fnValues(e syntax.Expr) func(*syntax.CallE) bool {
	locals := syntax.DeclLocals(&syntax.FnDecl{Body: e})
	if fs.sig != nil && fs.sig.Decl != nil {
		for n := range syntax.DeclLocals(fs.sig.Decl) {
			locals[n] = true
		}
	}
	return func(call *syntax.CallE) bool {
		if call.Field != nil || locals[call.Name] {
			return true
		}
		if b := fs.lookupBinding(call.Name); b != nil { // a capture
			_, isFn := b.ty.(TyFn)
			return isFn
		}
		return false
	}
}

// fnValueWritesIn adds to out (and deep, for places through an element)
// the roots of the arguments of every call through a function value
// inside e, which may write every argument it borrows (fnval.go). Loop
// havoc and poisonAfter need it because assignedIn does not see such
// writes.
func (fs *fstate) fnValueWritesIn(e syntax.Expr, out, deep map[string]bool) {
	isFn := fs.fnValues(e)
	walkExpr(e, func(x syntax.Expr) {
		call, ok := x.(*syntax.CallE)
		if !ok || !isFn(call) {
			return
		}
		for _, a := range call.Args {
			if v := rootVar(a); v != nil {
				if deepPlace(a) {
					deep[v.Name] = true
				} else {
					out[v.Name] = true
				}
			}
		}
	})
}

// dataSym is the sym of static contents t (a lemma's or spec fn's
// parameter, a ghost): the contents of an array of rows are reachable
// as rows (len(g[i]), g[i][j]).
func dataSym(t static.Term) sym {
	if t.Sort().Is2D() {
		return sym{arrData: t, rows: true, grid: true}
	}
	return sym{term: t}
}
