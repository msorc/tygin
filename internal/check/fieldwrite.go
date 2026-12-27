package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Writes into fields in place.
//
//   - 'a[i].f = v', 'a[i].items[k] = v': an element of an array of
//     records is a writable place when the array is: owned, a '&'
//     parameter, or a field of one (never a part bound by a borrowed
//     'match'). Each read of an element gets fresh indices (linarr.go),
//     so nothing about the element is remembered, and a write may give
//     it new indices: the indices that only field f carries take v's.
//     The element's invariant (and that of every record on the path to
//     an array) is proved for the values after the write.
//   - 'r.f = v' on a local record variable ('let' or 'var', owned): the
//     same rule, and the variable's type changes to the new indices
//     (like an array's contents after 'a[i] = v'); joins and loop havoc
//     treat it like any changing variable (mutables, fieldWritesIn).
//   - 'r.f = v' on a '&' parameter, and 'r.g.f = v' on any field path:
//     the type is fixed (a parameter's by its signature, which the
//     caller keeps; a field's by the indices of the record holding it),
//     so v must equal the index the field carries; a field that no
//     index carries ('id: int') takes any value of its type: it is a
//     slot (floatslot.go, writeSlot), and the parameter's post-state
//     tells the caller. C passes a borrowed record by pointer
//     (syntax.RType.Ref), so the caller sees the write.
//
// The field must hold a copyable value: a linear one would be dropped
// without being freed (take the record apart, or 'replace' an element).
// The root variable counts as written (computeWrites, assignedIn,
// fs.wrote), so a part of a borrowed value is never written through a
// call either.

// assignField checks 'x.f = v'.
func (fs *fstate) assignField(s *syntax.AssignFieldS) {
	const what = "cannot assign this field"
	if fs.ghost {
		errf(s.Pos, "lemmas cannot modify records")
	}
	if fs.erased > 0 {
		errf(s.Pos, "erased code (an assert or a lemma argument) cannot write a field: it never runs")
	}
	fe := s.Place
	fs.writesPlace(fe, s.Pos) // localborrow.go
	fs.held(fe, s.Val)
	if ie := elemRoot(fe); ie != nil {
		fs.heldElem(ie.Arr, s.Val)
	}
	if fs.assignTuplePart(s) { // tuples.go
		return
	}
	fs.parWrite(fe.X, s.Pos) // parallel.go
	root := fs.placeRoot(fe.X, what)
	pt := fs.borrowAny(fe.X)
	if hasErr(pt) {
		fs.taint++
		return
	}
	r, ok := pt.(TyRec)
	if !ok {
		errf(fe.Pos, "%s has no fields", shape(pt))
	}
	def := fs.c.recs.at(r.Name)
	fd, ok := def.field(fe.Field)
	if !ok {
		if v, isVar := fe.X.(*syntax.VarE); isVar && fs.c.recSym(r).idx[fe.Field] != nil {
			throw(diag.Errorf(fe.Pos, "'%s.%s' is an index of '%s': it exists only in proofs and cannot be assigned", v.Name, fe.Field, v.Name))
		}
		throw(fs.c.noField(fe.Pos, r.Name, fe.Field, def, false))
	}
	fs.fieldVisible(r.Name, fe.Field, fe.Pos) // fieldvis.go
	if isLinear(fd.Ty) {
		throw(diag.Errorf(s.Pos, "cannot assign the field '%s': it holds %s, and the old value would be dropped without being freed", describe(fe), shape(fd.Ty)).
			Note("take the record apart inside 'impl %s' (let %s { .. } = ..;) and build a new one, or change the parts in place (%s[i] = v)", r.Name, r.Name, describe(fe)))
	}
	fe.RT = rtOf(fd.Ty)
	_, gone := fs.consumed[root]
	vt := fs.inferTy(s.Val, fd.Ty)
	fs.notUsedUpBy(root, gone, describe(fe))
	if hasErr(vt) {
		return
	}
	ie, elem := fe.X.(*syntax.IndexE)
	if elem {
		r = fs.elemNow(ie, r) // the value may have written the element too
	}
	if !elem && fs.writeSlot(fe, r.Name, fd, vt, s) { // floatslot.go
		if root != nil {
			fs.wrote = append(fs.wrote, root)
		}
		return
	}
	// A local record variable written directly: its type follows.
	_, direct := fe.X.(*syntax.VarE)
	local := direct && root != nil && !root.borrowed
	// The indices this write may change: for an element or a local,
	// those that no other field carries.
	solv := map[string]bool{}
	if elem || local {
		solv = soleParams(def, fd)
	}
	if ft, ok := fd.Ty.(TyFloat); ok && ft.Idx != nil {
		// A float slot the root does not track (writeSlot): like a
		// hole, any value may go in.
		collectVars(ft.Idx, solv)
	}
	var params []*static.Var
	m := map[string]static.Term{}
	for i, p := range def.Params {
		if solv[p.ID] {
			params = append(params, p)
		} else {
			m[p.ID] = r.Idx[i]
		}
	}
	vals := []fieldVal{{fd: fd, val: s.Val, pre: vt}}
	eqs := fs.fillFields(r.Name, params, m, vals)
	idx := make([]static.Term, len(def.Params))
	for i, p := range def.Params {
		if _, ok := m[p.ID]; !ok {
			m[p.ID] = r.Idx[i] // a part of the field's index it does not fix
		}
		idx[i] = m[p.ID]
	}
	for _, q := range eqs {
		var note string
		switch {
		case elem || local:
			note = fmt.Sprintf("a write may change the indices only this field carries; this one is shared with another field of %s", r.Name)
		case root != nil && root.borrowed && direct:
			note = fmt.Sprintf("'%s' is borrowed, so its type is fixed by the signature (the caller keeps it) and a field it indexes keeps its value; take the record by value and return it to change it", describe(fe.X))
		default:
			note = fmt.Sprintf("the type of '%s' is fixed by the record holding it, so a field it indexes keeps its value; build a new %s (in 'impl %s') to change it", describe(fe.X), r.Name, r.Name)
		}
		fs.prove(static.Eq(static.Subst(q.want, m), q.have), q.pos,
			fmt.Sprintf("the value of field '%s' does not match the %s's index", q.field, r.Name), note)
	}
	fs.proveFields(r.Name, m, vals, nil)
	if local && len(params) > 0 {
		// The variable gets its new indices: a fresh name 'o.p' for each
		// that changed, equal to the value's.
		for i, p := range def.Params {
			if !solv[p.ID] {
				continue
			}
			if v, isVar := idx[i].(*static.Var); isVar && v == r.Idx[i] {
				continue
			}
			nv := fs.fresh(subDisplay(root.name, p.Display), p.S)
			nv.Names = p.Names
			fs.assume(static.Eq(nv, idx[i]))
			idx[i] = nv
		}
	}
	if elem || (local && len(params) > 0) {
		after := TyRec{r.Name, idx, r.Copy}
		for i, inv := range fs.c.tyInvariants(after) {
			fs.prove(inv, s.Pos, fmt.Sprintf("writing '%s' may break the invariant of %s", describe(fe), r.Name),
				fmt.Sprintf("'type %s' requires %s", def.Decl.Name, def.Inv[i]),
				"a record's invariant must hold again right after each write into it")
		}
	}
	if local && len(params) > 0 {
		root.ty = TyRec{r.Name, idx, r.Copy}
	}
	if elem {
		var js []int
		for i, p := range def.Params {
			if solv[p.ID] {
				js = append(js, i)
			}
		}
		after := &binding{name: describe(ie), ty: TyRec{r.Name, idx, r.Copy}}
		fs.reproveUp(fs.putElem(ie, after, js, nil), s.Pos) // structarr.go
	}
	if root != nil {
		fs.wrote = append(fs.wrote, root)
	}
}

// soleParams are the indices of def that field fd carries and no other
// field does: the ones a write into fd alone may change.
func soleParams(def *RecDef, fd FieldDef) map[string]bool {
	solv := map[string]bool{}
	other := map[string]bool{}
	for _, g := range def.Fields {
		if g.Name == fd.Name {
			continue
		}
		for _, t := range fieldTerms(g.Ty) {
			collectVars(t, other)
		}
	}
	for _, t := range fieldTerms(fd.Ty) {
		collectVars(t, solv)
	}
	for id := range other {
		delete(solv, id)
	}
	return solv
}

// fieldWritesIn collects, per variable, the fields written directly
// ('x.f = v') anywhere inside e: a loop forgets the indices only those
// fields carry (havocFields).
func fieldWritesIn(e syntax.Expr, out map[string]map[string]bool) {
	walkExpr(e, func(x syntax.Expr) {
		b, ok := x.(*syntax.BlockE)
		if !ok {
			return
		}
		for _, s := range b.Stmts {
			if a, ok := s.(*syntax.AssignFieldS); ok {
				if v, ok := a.Place.X.(*syntax.VarE); ok {
					if out[v.Name] == nil {
						out[v.Name] = map[string]bool{}
					}
					out[v.Name][a.Place.Field] = true
				}
			}
		}
	})
}

// havocFields gives a record variable fresh values for the indices that
// only the given fields carry (a loop that writes them), plus the
// record's invariant.
func (fs *fstate) havocFields(b *binding, fields map[string]bool) {
	r, ok := b.ty.(TyRec)
	if !ok || len(fields) == 0 || b.borrowed {
		return
	}
	def := fs.c.recs.at(r.Name)
	solv := map[string]bool{}
	for _, fd := range def.Fields {
		if fields[fd.Name] {
			for id := range soleParams(def, fd) {
				solv[id] = true
			}
		}
	}
	if len(solv) == 0 {
		return
	}
	idx := append([]static.Term(nil), r.Idx...)
	for i, p := range def.Params {
		if solv[p.ID] {
			v := fs.fresh(subDisplay(b.name, p.Display), p.S)
			v.Names = p.Names
			idx[i] = v
		}
	}
	r.Idx = idx
	for _, h := range fs.c.tyInvariants(r) {
		fs.assume(h)
	}
	b.ty = r
}

// fieldTerms are the static terms a field type mentions (an array's
// contents too).
func fieldTerms(t Ty) []static.Term {
	out := indexTerms(t)
	if a, ok := t.(TyArr); ok && a.Data != nil {
		out = append(out, a.Data)
	}
	return out
}

// collectVars adds the IDs of the variables of t to out.
func collectVars(t static.Term, out map[string]bool) {
	vs := map[string]*static.Var{}
	static.FreeVars(t, vs)
	for id := range vs {
		out[id] = true
	}
}

// placeRoot checks that the place x (a variable, a field path or an
// array element, which holds what is written) may be changed, and
// returns its root binding: an element's array must itself be
// writable, and no part of a value bound by a borrowed 'match' is.
func (fs *fstate) placeRoot(x syntax.Expr, what string) *binding {
	switch x := x.(type) {
	case *syntax.VarE:
		if fs.readOnly(x) {
			throw(fs.readOnlyErr(x, x.Pos, what))
		}
		return fs.lookupBinding(x.Name)
	case *syntax.IndexE:
		return fs.placeRoot(x.Arr, what)
	case *syntax.FieldE:
		if root, _ := fieldPath(x); root != nil {
			b, _ := fs.fieldTarget(x, what)
			return b
		}
		if ie := elemRoot(x); ie != nil {
			return fs.placeRoot(ie, what)
		}
	}
	errf(x.Info().Pos, "%s: '%s' is not inside a variable", what, describe(x))
	return nil
}

// notUsedUpBy rejects a value that used up the root of the place it is
// written into. Without it 'a[i] = f(a)' or 'r.f = g(r)' would compile
// to a store into memory the value had already freed (or given away).
func (fs *fstate) notUsedUpBy(root *binding, gone bool, place string) {
	if root == nil || gone {
		return
	}
	if at, now := fs.consumed[root]; now {
		throw(diag.Errorf(at, "'%s' is used up while '%s' is being written", root.name, place).
			Note("compute the value with 'let' before the write"))
	}
}

// writeElemField checks 'a[i].items[k] = v' (s.Arr is the field path
// fe, which passes through the element ie): the element is read once,
// the array is reached through its fields, and the invariants of the
// element and of the records on the path are proved after the write.
func (fs *fstate) writeElemField(s *syntax.AssignIdxS, fe *syntax.FieldE, ie *syntax.IndexE) {
	const what = "cannot write into this array"
	root := fs.placeRoot(ie, what)
	var chain []*syntax.FieldE
	for x := syntax.Expr(fe); x != syntax.Expr(ie); {
		f := x.(*syntax.FieldE)
		chain = append([]*syntax.FieldE{f}, chain...)
		x = f.X
	}
	et := fs.borrowAny(ie)
	if hasErr(et) {
		fs.taint++
		return
	}
	var t Ty = et
	var parts []string
	for _, f := range chain {
		if tt, isTup := t.(TyTup); isTup { // a part of a tuple (tuparr.go)
			t = fs.tuplePartOf(f, tt)
			parts = append(parts, f.Field)
			continue
		}
		r, ok := t.(TyRec)
		if !ok {
			errf(f.Pos, "%s has no fields", shape(t))
		}
		def := fs.c.recs.at(r.Name)
		fd, ok := def.field(f.Field)
		if !ok {
			throw(fs.c.noField(f.Pos, r.Name, f.Field, def, false))
		}
		fs.fieldVisible(r.Name, f.Field, f.Pos)
		t = fs.fieldTy(def.Params, r.Idx, fd, describe(f))
		f.RT = rtOf(t)
		parts = append(parts, f.Field)
	}
	a, ok := t.(TyArr)
	if !ok {
		errf(fe.Pos, "expected an array, found %s", shape(t))
	}
	if a.Elem.Kind == syntax.RByte {
		throw(diag.Errorf(s.Pos, "cannot write into the text '%s': texts are immutable", describe(fe)).
			Note("build a new one with append_byte, append_text, concat or slice"))
	}
	if fs.c.linElem(a.Elem) {
		throw(fs.c.archElem(linStoreErr(s, a), TyEnum{Name: a.Elem.Name}))
	}
	rec, isRec := et.(TyRec)
	j := -1
	if a.Data != nil && isRec {
		def := fs.c.recs.at(rec.Name)
		k, ok := def.Slots[strings.Join(parts, ".")]
		if !ok {
			throw(diag.Errorf(fe.Pos, "%s: the contents of '%s' are not tracked through its fields, so it is read-only", what, describe(fe)).
				Note("arrays inside an enum payload or a generic record are read-only through a field; take the value apart to change them"))
		}
		j = k
	}
	_, gone := fs.consumed[root]
	i := fs.wantInt(s.Idx, fs.infer(s.Idx))
	fs.boundsCheck(s.Idx.Info().Pos, s.Arr, i, a, &s.RTCheck, &s.RTProved)
	vt := fs.inferExpect(s.Val, fs.wantElem(a.Elem))
	if !fs.fitsElem(vt, a.Elem, s.Val, s.Val.Info().Pos, "the value") {
		errf(s.Val.Info().Pos, "cannot store %s in an array of %s", shape(vt), elemName(a.Elem))
	}
	fs.notUsedUpBy(root, gone, describe(fe))
	if root != nil {
		fs.wrote = append(fs.wrote, root)
	}
	if j < 0 || hasErr(vt) {
		return
	}
	v := fs.stored(a, vt)
	// A stand-in binding for the element: what the write leaves is
	// checked, and goes back into the array (putElem).
	rec = fs.elemNow(ie, rec) // the value may have written it too
	tb := &binding{name: describe(ie), ty: rec}
	fs.setSlots(tb, map[int]static.Term{j: static.Store(rec.Idx[j], i, v)})
	up := fs.putElem(ie, tb, []int{j}, nil)
	fs.reprove(tb, rec, parts, s.Pos)
	fs.reproveUp(up, s.Pos)
}
