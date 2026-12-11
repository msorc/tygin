package check

import (
	"fmt"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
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
//   - 'r.f = v', 'r.g.f = v' on a record variable or a field path: the
//     type of r is fixed (a '&' parameter's by its signature, a local's
//     by what was learned so far), so v must equal the index the field
//     carries; a field whose type is unconstrained ('id: int', a hole,
//     fresh at each read) takes any value of its type.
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
	root := fs.placeRoot(fe.X, what)
	if root != nil && root.borrowed && elemRoot(fe.X) == nil {
		// A borrowed record reaches the callee as a copy of its fields
		// (the arrays it holds are shared, so writes into them stay).
		throw(diag.Errorf(s.Pos, "%s: '%s' is borrowed, and a borrowed record's own fields cannot be assigned", what, root.name).
			Note("the arrays it holds can be written ('%s.items[k] = v') and so can its elements ('%s.items[k].f = v'); for its own fields take the record by value and return it", root.name, root.name))
	}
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
		errf(fe.Pos, "%s has no field '%s'", r.Name, fe.Field)
	}
	if isLinear(fd.Ty) {
		throw(diag.Errorf(s.Pos, "cannot assign the field '%s': it holds %s, and the old value would be dropped without being freed", describe(fe), shape(fd.Ty)).
			Note("take the record apart inside 'impl %s' (let %s { .. } = ..;) and build a new one, or change the parts in place (%s[i] = v)", r.Name, r.Name, describe(fe)))
	}
	fe.RT = rtOf(fd.Ty)
	_, gone := fs.consumed[root]
	vt := fs.inferWant(s.Val, wantOf(fd.Ty))
	fs.notUsedUpBy(root, gone, describe(fe))
	if hasErr(vt) {
		return
	}
	_, elem := fe.X.(*syntax.IndexE)
	// The indices this write may change: for an element, those that no
	// other field carries.
	solv := map[string]bool{}
	if elem {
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
		note := "an element of an array may change the indices only this field carries; this one is shared with another field"
		if !elem {
			note = fmt.Sprintf("the type of '%s' is fixed, so a field it indexes keeps its value; build a new %s (in 'impl %s') to change it", describe(fe.X), r.Name, r.Name)
		}
		fs.prove(static.Eq(static.Subst(q.want, m), q.have), q.pos,
			fmt.Sprintf("the value of field '%s' does not match the %s's index", q.field, r.Name), note)
	}
	fs.proveFields(r.Name, m, vals, nil)
	if elem {
		after := TyRec{r.Name, idx}
		for i, inv := range fs.c.tyInvariants(after) {
			fs.prove(inv, s.Pos, fmt.Sprintf("writing '%s' may break the invariant of %s", describe(fe), r.Name),
				fmt.Sprintf("'type %s' requires %s", def.Decl.Name, def.Inv[i]),
				"a record's invariant must hold again right after each write into it")
		}
	}
	if root != nil {
		fs.wrote = append(fs.wrote, root)
	}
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
// written into.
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
		r, ok := t.(TyRec)
		if !ok {
			errf(f.Pos, "%s has no fields", shape(t))
		}
		def := fs.c.recs.at(r.Name)
		fd, ok := def.field(f.Field)
		if !ok {
			errf(f.Pos, "%s has no field '%s'", r.Name, f.Field)
		}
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
		throw(linStoreErr(s, a))
	}
	rec, _ := et.(TyRec)
	j := -1
	if a.Data != nil {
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
	fs.boundsCheck(s.Idx.Info().Pos, s.Arr, i, a, &s.RTCheck)
	vt := fs.infer(s.Val)
	if !fs.fitsElem(vt, a.Elem, s.Val.Info().Pos, "the value") {
		errf(s.Val.Info().Pos, "cannot store %s in an array of %s", shape(vt), elemName(a.Elem))
	}
	fs.notUsedUpBy(root, gone, describe(fe))
	if root != nil {
		fs.wrote = append(fs.wrote, root)
	}
	if j < 0 || hasErr(vt) {
		return
	}
	v := elemIdx(vt)
	if v == nil {
		return
	}
	// A stand-in binding for the element: what the write leaves is
	// checked and then forgotten (the next read is fresh).
	tb := &binding{name: describe(ie), ty: rec}
	fs.setSlots(tb, map[int]static.Term{j: static.Store(rec.Idx[j], i, v)})
	fs.reprove(tb, rec, parts, s.Pos)
}
