package check

import (
	"fmt"
	"strconv"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Tuples. A tuple variable is a place: 't.0' reads a part (a copy of a
// copyable one; a linear one is borrowed in place: 'len(t.1)',
// 't.1[i]', 'f(t.1)' for a '&' parameter), 't.0 = v' writes a copyable
// part (a linear part would be dropped: an error), 't.1[i] = v' writes
// into an array part, and the tuple as a whole gets a new value by
// assignment ('t = (a, b);', 't = step(t);'). One with a linear part is
// linear like a var array (taken apart with 'let (a, b) = t;' or moved
// into a call). A loop that writes it gives the written parts a fresh
// value at its head (havocParts), so invariants state what is kept
// through the parts: 't.0' is the first part's value and 'len(t.1)' the
// second part's length.
//
// A '&(..)' parameter is passed by pointer: its written leaves (scalar
// parts, array contents) get post-states like a borrowed record's
// fields (tupPost), named in 'ensures' as 'p.0' and 'old(p.0)'; an
// indexed part keeps its value. In records and payloads a tuple field
// is a group of fields "f.0", "f.1", ... sharing the record's slots and
// paths (slots.go, enum.go); arrays of tuples are in tuparr.go.

// tupSym is what a tuple names in static expressions: its parts.
func (c *checker) tupSym(t TyTup) sym {
	parts := make([]sym, len(t.Elems))
	for i, e := range t.Elems {
		switch e := e.(type) {
		case TyInt:
			parts[i] = sym{term: e.Idx}
		case TyBool:
			parts[i] = sym{term: e.Idx}
		case TyArr:
			parts[i] = sym{arrLen: e.Len, arrData: e.Data, opaque: e.Data == nil, rows: isRow(e.Elem)}
		case TyTup:
			parts[i] = c.tupSym(e)
		case TyFloat:
			parts[i] = sym{term: e.Idx}
		default:
			parts[i] = sym{other: tyString(e)}
		}
	}
	return sym{other: "a tuple", tup: parts, whole: c.tupWhole(t)}
}

// tupWhole is the value of the scalar tuple t as one struct, the sort
// of an element of an array of such tuples (tuparr.go): what
// same_value(a[k], t) compares. It is nil when a part has no term.
func (c *checker) tupWhole(t TyTup) static.Term {
	el, ok := elemOfTy(t)
	if !ok || el.Kind != syntax.RTup {
		return nil
	}
	so, ok := c.tupStructSort(el)
	if !ok {
		return nil
	}
	var terms []static.Term
	var walk func(t TyTup) bool
	walk = func(t TyTup) bool {
		for _, e := range t.Elems {
			if inner, isTup := e.(TyTup); isTup {
				if !walk(inner) {
					return false
				}
				continue
			}
			x := elemIdx(e)
			if x == nil {
				return false
			}
			terms = append(terms, x)
		}
		return true
	}
	if !walk(t) || len(terms) != len(so.StructFields()) {
		return nil
	}
	for i, f := range so.StructFields() {
		if terms[i].Sort() != f.Sort {
			return nil
		}
	}
	return static.Struct(so, terms)
}

// tupPart resolves a part path t.0, t.1.0, ... of a tuple variable.
// It reports false when e is not such a path.
func tupPart(e *syntax.FieldE, look lookupFn) (sym, bool) { return tupPartAs(e, look, "") }

// tupPartAs is tupPart with the root looked up as prefix + its name:
// "old " for old(p.0) of a borrowed tuple parameter.
func tupPartAs(e *syntax.FieldE, look lookupFn, prefix string) (sym, bool) {
	var path []int
	var x syntax.Expr = e
	for {
		fe, ok := x.(*syntax.FieldE)
		if !ok {
			break
		}
		k, err := strconv.Atoi(fe.Field)
		if err != nil {
			return sym{}, false
		}
		path = append([]int{k}, path...)
		x = fe.X
	}
	v, ok := x.(*syntax.VarE)
	if !ok {
		return sym{}, false
	}
	s, ok := look(prefix + v.Name)
	if !ok || s.tup == nil {
		return sym{}, false
	}
	name := v.Name
	for _, k := range path {
		if s.tup == nil {
			errf(e.Pos, "'%s' is not a tuple, so it has no part %d", name, k)
		}
		if k >= len(s.tup) {
			errf(e.Pos, "the tuple '%s' has %d parts (%s.0 to %s.%d)", name, len(s.tup), name, name, len(s.tup)-1)
		}
		s = s.tup[k]
		name = fmt.Sprintf("%s.%d", name, k)
	}
	return s, true
}

// tupPartStatic converts t.0 in a static expression: an int or bool
// part's value.
func tupPartStatic(e *syntax.FieldE, look lookupFn) (static.Term, bool) {
	s, ok := tupPart(e, look)
	if !ok {
		return nil, false
	}
	switch {
	case s.term != nil:
		return s.term, true
	case s.arrLen != nil:
		noRows(s, e.Pos, describe(e))
		if s.arrData != nil {
			return s.arrData, true // its contents, like an array variable
		}
		errf(e.Pos, "'%s' is an array; in a static expression write len(%s) for its length", describe(e), describe(e))
	case s.tup != nil:
		errf(e.Pos, "'%s' is a tuple; name one of its parts (%s.0, ...)", describe(e), describe(e))
	}
	errf(e.Pos, "'%s' (%s) cannot appear in a static expression", describe(e), s.other)
	return nil, false
}

// tupleRead checks t.0 (t.1.0, ...) on a tuple variable: in erased
// code a static value; at run time a copy of a copyable part, which
// leaves the tuple alive. A linear part cannot be read out (that would
// move it): the tuple is taken apart with 'let (a, b) = t;'. It reports
// false when e is not a part path of a tuple variable.
func (fs *fstate) tupleRead(e *syntax.FieldE) (Ty, bool) {
	var path []*syntax.FieldE
	var x syntax.Expr = e
	for {
		fe, ok := x.(*syntax.FieldE)
		if !ok {
			break
		}
		if _, err := strconv.Atoi(fe.Field); err != nil {
			return nil, false
		}
		path = append([]*syntax.FieldE{fe}, path...)
		x = fe.X
	}
	v, ok := x.(*syntax.VarE)
	if !ok {
		return nil, false
	}
	b := fs.lookupBinding(v.Name)
	if b == nil {
		return nil, false
	}
	if _, isTup := b.ty.(TyTup); !isTup {
		return nil, false
	}
	if fs.ghost || fs.erased > 0 {
		return fs.staticOnly(e, "a tuple part"), true
	}
	fs.use(v) // alive; a copy of a part does not move the tuple
	v.RT = rtOf(b.ty)
	t := b.ty
	for _, fe := range path {
		tt, ok := t.(TyTup)
		if !ok {
			errf(fe.Pos, "'%s' is not a tuple, so it has no part %s", describe(fe.X), fe.Field)
		}
		k, _ := strconv.Atoi(fe.Field)
		if k >= len(tt.Elems) {
			errf(fe.Pos, "'%s' has %d parts (%s.0 to %s.%d)", describe(fe.X), len(tt.Elems), describe(fe.X), describe(fe.X), len(tt.Elems)-1)
		}
		t = tt.Elems[k]
		fe.RT = rtOf(t)
	}
	if isLinear(t) {
		throw(diag.Errorf(e.Pos, "cannot move '%s' out of the tuple '%s': reading a part only copies it, and %s is linear", describe(e), v.Name, shape(t)).
			Note("take the tuple apart to own its parts: let (a, b) = %s;", v.Name))
	}
	return t, true
}

// havocTuple gives every part of a tuple fresh indices (a loop head):
// ints and bools any value, arrays any length >= 0 and contents, enums
// and records any indices with their invariants.
func (fs *fstate) havocTuple(name string, t TyTup) TyTup {
	es := make([]Ty, len(t.Elems))
	for i, e := range t.Elems {
		part := &binding{name: fmt.Sprintf("%s.%d", name, i), ty: e}
		if inner, ok := e.(TyTup); ok {
			es[i] = fs.havocTuple(part.name, inner)
			continue
		}
		fs.havoc(part, true)
		es[i] = part.ty
	}
	return TyTup{es}
}

// tupleVar is the tuple held by the variable v, as the start of a part
// path ('t.1', 't.0.2'): v stays alive, nothing is moved or copied.
func (fs *fstate) tupleVar(v *syntax.VarE) Ty {
	b := fs.use(v)
	if fs.ghost {
		errf(v.Pos, "lemmas cannot touch tuples")
	}
	v.RT = rtOf(b.ty)
	return b.ty
}

// tuplePartOf is the type of the part e ('t.1') of a tuple of type t, a
// place: a linear part is borrowed in place ('len(t.1)', 't.1[i]', an
// argument for a '&' parameter), never moved out.
func (fs *fstate) tuplePartOf(e *syntax.FieldE, t TyTup) Ty {
	k, err := strconv.Atoi(e.Field)
	if err != nil {
		throw(diag.Errorf(e.Pos, "%s has no field '%s'", shape(t), e.Field).
			Note("the parts of a tuple are numbered: %s.0 to %s.%d", describe(e.X), describe(e.X), len(t.Elems)-1))
	}
	if k >= len(t.Elems) {
		errf(e.Pos, "'%s' has %d parts (%s.0 to %s.%d)", describe(e.X), len(t.Elems), describe(e.X), describe(e.X), len(t.Elems)-1)
	}
	p := t.Elems[k]
	e.RT = rtOf(p)
	return p
}

// tupPath is the part path of fe ('t.0.1' is [0 1]) from its root
// variable, when every step is a part number.
func tupPath(fe *syntax.FieldE) (*syntax.VarE, []int, bool) {
	root, parts := fieldPath(fe)
	if root == nil {
		return nil, nil, false
	}
	path := make([]int, len(parts))
	for i, p := range parts {
		k, err := strconv.Atoi(p)
		if err != nil {
			return nil, nil, false
		}
		path[i] = k
	}
	return root, path, true
}

// withPart is t with the part at path replaced by nt.
func withPart(t TyTup, path []int, nt Ty) TyTup {
	es := append([]Ty(nil), t.Elems...)
	if len(path) == 1 {
		es[path[0]] = nt
	} else {
		es[path[0]] = withPart(es[path[0]].(TyTup), path[1:], nt)
	}
	return TyTup{es}
}

// partAt is the part of t at path.
func partAt(t Ty, path []int) Ty {
	for _, k := range path {
		t = t.(TyTup).Elems[k]
	}
	return t
}

// assignTuplePart checks 't.0 = v' (also 't.1.0 = v') on a tuple held
// by a local variable: the variable is rebound with the part's new
// value (as 'o.id = v' rebinds a local record), so joins and loops treat
// it like any changing variable. A linear part cannot be overwritten:
// the old value would be dropped without being used up. It reports
// false when the place is not a part path of a local tuple.
func (fs *fstate) assignTuplePart(s *syntax.AssignFieldS) bool {
	fe := s.Place
	root, path, ok := tupPath(fe)
	if !ok {
		return fs.assignFieldPart(s)
	}
	b := fs.lookupBinding(root.Name)
	if b == nil {
		return false
	}
	if _, isTup := b.ty.(TyTup); !isTup {
		return false
	}
	what := "cannot assign this part"
	if b.view || b.captured && !b.mutable {
		throw(fs.readOnlyErr(root, s.Pos, what))
	}
	fs.parWrite(fe.X, s.Pos) // parallel.go
	pt := fs.fieldPlace(fe)
	if hasErr(pt) {
		fs.taint++
		return true
	}
	if isLinear(pt) {
		throw(diag.Errorf(s.Pos, "cannot assign the part '%s': it holds %s, and the old value would be dropped without being used up", describe(fe), shape(pt)).
			Note("take the tuple apart (let (a, b) = %s;) and build a new one, or change the part in place (%s[i] = v)", root.Name, describe(fe)))
	}
	mark := len(fs.vars)
	_, gone := fs.consumed[b]
	vt := fs.inferTy(s.Val, pt)
	fs.notUsedUpBy(b, gone, describe(fe))
	if hasErr(vt) {
		return true
	}
	vt = coerceWide(pt, s.Val, vt)
	if shape(vt) != shape(pt) {
		errf(s.Val.Info().Pos, "cannot assign %s to '%s', which holds %s", shape(vt), describe(fe), shape(pt))
	}
	if f, ok := pt.(TyFn); ok && vt.(TyFn).key != f.key {
		errf(s.Val.Info().Pos, "cannot assign %s to '%s', which holds %s", fs.c.typeText(vt), describe(fe), fs.c.typeText(pt))
	}
	if pi, ok := pt.(TyInt); ok && pi.Fixed != "" {
		fs.proveFit(fixedRange(pi.Fixed, vt.(TyInt).Idx), s.Val, pi.Fixed, s.Val.Info().Pos,
			fmt.Sprintf("'%s' is a %s but the new value may not fit in %s", describe(fe), pi.Fixed, rangeText(pi.Fixed)),
			fmt.Sprintf("bound it, or reduce it on purpose with wrap_%s(x)", pi.Fixed))
		vt = TyInt{Idx: vt.(TyInt).Idx, Fixed: pi.Fixed}
	}
	cur := b.ty.(TyTup) // the value may have changed the tuple too
	if b.borrowed {
		// Through '&': the caller keeps the type it passed, and learns
		// a free leaf's new value from the post-state.
		at := ""
		for i, k := range path {
			if i > 0 {
				at += "."
			}
			at += strconv.Itoa(k)
		}
		old := leafTerm(partAt(cur, path))
		switch {
		case old == nil:
			switch pt.(type) {
			case TyStr, TyUnit, TyFn:
			default:
				throw(diag.Errorf(s.Pos, "cannot assign the part '%s' of the borrowed tuple '%s': it holds %s, whose indices the caller keeps", describe(fe), root.Name, shape(pt)).
					Note("take the tuple by value and return it to change this part"))
			}
		case !fs.borrowedLeaf(b, at):
			fs.prove(static.Eq(leafTerm(vt), old), s.Val.Info().Pos,
				fmt.Sprintf("the value of '%s' does not match its index", describe(fe)),
				fmt.Sprintf("'%s' is borrowed, so its type is fixed by the signature (the caller keeps it) and a part it indexes keeps its value; take the tuple by value and return it to change it", root.Name))
			return true
		}
	}
	b.ty = withPart(cur, path, fs.named(describe(fe), vt, mark))
	fs.wrote = append(fs.wrote, b)
	fs.assigns++
	return true
}

// tupleStandIn is, for a place b.parts whose leading steps are parts of
// the tuple bound by b ('t.1' or 't.0.items'), a binding that stands for
// the part those steps reach, the steps left (into a record held by the
// part), and a commit that puts the stand-in's type back into the tuple
// after a write. ok is false when b holds no tuple.
func (fs *fstate) tupleStandIn(b *binding, parts []string) (sb *binding, rest []string, commit func(), ok bool) {
	t := b.ty
	var path []int
	for len(path) < len(parts) {
		tt, isTup := t.(TyTup)
		if !isTup {
			break
		}
		k, err := strconv.Atoi(parts[len(path)])
		if err != nil || k >= len(tt.Elems) {
			return nil, nil, nil, false
		}
		t = tt.Elems[k]
		path = append(path, k)
	}
	if len(path) == 0 {
		return nil, nil, nil, false
	}
	name := b.name
	for _, k := range path {
		name = fmt.Sprintf("%s.%d", name, k)
	}
	sb = &binding{name: name, ty: t, borrowed: b.borrowed}
	commit = func() {
		if cur, isTup := b.ty.(TyTup); isTup {
			b.ty = withPart(cur, path, sb.ty)
			fs.wrote = append(fs.wrote, b)
		}
	}
	return sb, parts[len(path):], commit, true
}

// intoTuple is the place b.parts as a write to it sees it: tupleStandIn's
// stand-in when b holds a tuple, else b itself (nothing to commit).
func (fs *fstate) intoTuple(b *binding, parts []string) (*binding, []string, func()) {
	if sb, rest, commit, ok := fs.tupleStandIn(b, parts); ok {
		return sb, rest, commit
	}
	return b, parts, func() {}
}

// tupleWritesIn collects, per variable, the part paths written inside
// e ('t.0 = v' gives [0], 't.1[i] = v' and 'fill(t.1)' give [1]): a
// loop that does not reassign a tuple forgets only those parts
// (havocParts). An empty path stands for the whole value.
func (fs *fstate) tupleWritesIn(e syntax.Expr) map[string][][]string {
	isFn := fs.fnValues(e)
	out := map[string][][]string{}
	add := func(x syntax.Expr) {
		root, parts := fieldPath(x)
		if root == nil {
			if v := rootVar(x); v != nil {
				out[v.Name] = append(out[v.Name], nil)
			}
			return
		}
		out[root.Name] = append(out[root.Name], parts)
	}
	walkWrites(e, func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.BlockE:
			for _, s := range x.Stmts {
				switch s := s.(type) {
				case *syntax.AssignIdxS:
					add(s.Arr)
				case *syntax.AssignFieldS:
					add(s.Place)
				}
			}
		case *syntax.CallE:
			if (x.Name == "try_set" || x.Name == "replace") && len(x.Args) > 0 {
				add(x.Args[0])
			}
			w := callWrites(fs.c.writeSets, x, baseName)
			for j, a := range x.Args {
				if j < len(w) && w[j] || isFn(x) {
					add(a)
				}
			}
		}
	})
	return out
}

// havocParts gives the parts of the tuple t, held by name, that paths
// may write fresh values (a loop head that does not reassign it): an
// array part keeps its length (only a whole new tuple changes it), any
// other written part gets a fresh value of its type with its
// invariants. Parts nothing writes keep theirs.
func (fs *fstate) havocParts(name string, t TyTup, paths [][]string) TyTup {
	es := append([]Ty(nil), t.Elems...)
	for i, e := range t.Elems {
		var sub [][]string
		whole := false
		for _, p := range paths {
			if len(p) == 0 {
				whole = true
				continue
			}
			if p[0] != strconv.Itoa(i) {
				continue
			}
			if len(p) == 1 {
				whole = true
			}
			sub = append(sub, p[1:])
		}
		if !whole && len(sub) == 0 {
			continue
		}
		part := &binding{name: fmt.Sprintf("%s.%d", name, i), ty: e}
		switch e := e.(type) {
		case TyTup:
			if whole {
				es[i] = fs.havocTuple(part.name, e)
			} else {
				es[i] = fs.havocParts(part.name, e, sub)
			}
			continue
		case TyArr:
			fs.havoc(part, false) // contents only
		default:
			fs.havoc(part, true)
		}
		es[i] = part.ty
	}
	return TyTup{es}
}

// A borrowed tuple ('p: &(int, arr(int, n))') is a place: C passes a
// pointer, as for '&R'. Its leaves (tupLeaves: the scalar parts' values,
// the arrays' contents and the slots of records) are what a write may change. A scalar part
// written with an index in the signature ('int(k)') keeps its value, as
// an indexed field of a '&R' does; the others, and the contents of
// array parts, may change, and a function that writes them has a
// post-state for each (ParamSig.PostIdx, aligned with tupLeaves) that
// its callers learn (writtenArgs) and its 'ensures' names ('p.0',
// 'old(p.0)'). The paths it writes come from fieldpaths.go, so a part it
// never writes keeps its value.

// tupLeaf is a part of a tuple that has a static value of its own.
type tupLeaf struct {
	path string      // "1", "0.2"
	term static.Term // its value, or an array's contents
}

// tupLeaves lists the leaves of t in order (prefix is the path of t). The
// slots of a record part ("0.count") are leaves too.
func (c *checker) tupLeaves(t TyTup, prefix string) []tupLeaf {
	var out []tupLeaf
	for i, e := range t.Elems {
		path := strconv.Itoa(i)
		if prefix != "" {
			path = prefix + "." + path
		}
		switch e := e.(type) {
		case TyTup:
			out = append(out, c.tupLeaves(e, path)...)
		case TyRec:
			def := c.recs.at(e.Name)
			for _, q := range def.Paths {
				out = append(out, tupLeaf{path + "." + q, e.Idx[def.Slots[q]]})
			}
		default:
			if x := leafTerm(e); x != nil {
				out = append(out, tupLeaf{path, x})
			}
		}
	}
	return out
}

// leafTerm is the static value of a part of type t that a write may
// change: a scalar's value, an array's contents (nil for others).
func leafTerm(t Ty) static.Term {
	switch t := t.(type) {
	case TyInt:
		return t.Idx
	case TyBool:
		return t.Idx
	case TyFloat:
		return t.Idx
	case TyU64:
		return t.Idx
	case TyI128:
		return t.Idx
	case TyArr:
		return t.Data
	}
	return nil
}

// withLeaf is the part type t with its leaf value replaced by x.
func withLeaf(t Ty, x static.Term) Ty {
	switch t := t.(type) {
	case TyInt:
		t.Idx = x
		return t
	case TyBool:
		t.Idx = x
		return t
	case TyFloat:
		t.Idx = x
		return t
	case TyU64:
		t.Idx = x
		return t
	case TyI128:
		t.Idx = x
		return t
	case TyArr:
		t.Data = x
		return t
	}
	return t
}

// setLeaves is t with the leaves in upd (by their index in tupLeaves)
// replaced.
func (c *checker) setLeaves(t TyTup, upd map[int]static.Term) TyTup {
	j := 0
	var walk func(t TyTup) TyTup
	walk = func(t TyTup) TyTup {
		es := append([]Ty(nil), t.Elems...)
		for i, e := range t.Elems {
			if inner, ok := e.(TyTup); ok {
				es[i] = walk(inner)
				continue
			}
			if r, ok := e.(TyRec); ok {
				def := c.recs.at(r.Name)
				r.Idx = append([]static.Term(nil), r.Idx...)
				for _, q := range def.Paths {
					if x, ok := upd[j]; ok {
						r.Idx[def.Slots[q]] = x
					}
					j++
				}
				es[i] = r
				continue
			}
			if leafTerm(e) == nil {
				continue
			}
			if x, ok := upd[j]; ok {
				es[i] = withLeaf(e, x)
			}
			j++
		}
		return TyTup{es}
	}
	return walk(t)
}

// postTup is the type of a borrowed tuple parameter after the call.
func (c *checker) postTup(ps ParamSig) TyTup {
	upd := map[int]static.Term{}
	for j, v := range ps.PostIdx {
		if v != nil {
			upd[j] = v
		}
	}
	return c.setLeaves(ps.Ty.(TyTup), upd)
}

// partInvariants are the invariants of the records that t holds.
func (c *checker) partInvariants(t TyTup) []static.Term {
	var out []static.Term
	for _, e := range t.Elems {
		switch e := e.(type) {
		case TyTup:
			out = append(out, c.partInvariants(e)...)
		case TyRec:
			out = append(out, c.tyInvariants(e)...)
		}
	}
	return out
}

// indexedParts are the paths of the scalar parts of the tuple type te
// written with an index ('int(k)'): through a borrow they keep their
// value.
func indexedParts(te *syntax.TTuple, prefix string, out map[string]bool) {
	for i, e := range te.Elems {
		path := strconv.Itoa(i)
		if prefix != "" {
			path = prefix + "." + path
		}
		switch e := e.(type) {
		case *syntax.TTuple:
			indexedParts(e, path, out)
		case *syntax.TInt:
			out[path] = e.Idx != nil
		case *syntax.TBool:
			out[path] = e.Idx != nil
		case *syntax.TU64:
			out[path] = e.Idx != nil
		case *syntax.TI128:
			out[path] = e.Idx != nil
		}
	}
}

// tupPost gives a borrowed tuple parameter p of d (parameter i), which d
// may write, a post-state for each leaf that is free (not an index in
// the signature) and that d may write.
func (c *checker) tupPost(ps *ParamSig, t TyTup, te *syntax.TTuple, d *syntax.FnDecl, i int) {
	fixed := map[string]bool{}
	indexedParts(te, "", fixed)
	leaves := c.tupLeaves(t, "")
	post := make([]*static.Var, len(leaves))
	any := false
	for j, l := range leaves {
		if fixed[l.path] || !c.writesSlot(d, i, l.path) {
			continue
		}
		shown := ps.Name + "." + l.path
		post[j] = c.freshVar(shown, l.term.Sort())
		if v, ok := l.term.(*static.Var); ok {
			post[j].Names = v.Names
			v.Display = "old(" + shown + ")"
		}
		any = true
	}
	if any {
		ps.PostIdx = post
	}
}

// borrowedLeaf is, for a write into the borrowed tuple parameter bound
// by b at path, whether the leaf there may change (it has a post-state).
func (fs *fstate) borrowedLeaf(b *binding, path string) bool {
	for i, p := range fs.sig.Params {
		if i >= len(fs.params) || fs.params[i] != b {
			continue
		}
		t, ok := p.Ty.(TyTup)
		if !ok || p.PostIdx == nil {
			return false
		}
		for j, l := range fs.c.tupLeaves(t, "") {
			if l.path == path {
				return p.PostIdx[j] != nil
			}
		}
	}
	return false
}

// tupFieldSym is the static meaning of a tuple held in a field or a
// payload (a template over the owner's indices): its parts by number,
// as fields ('r.p.0', 'len(r.p.1)'), so field paths walk into it.
func (c *checker) tupFieldSym(t TyTup, depth int) sym {
	fields := map[string]sym{}
	for i, e := range t.Elems {
		var s sym
		switch e := e.(type) {
		case TyTup:
			s = c.tupFieldSym(e, depth)
		case TyRec:
			inner := c.recPartSym(e, depth)
			s = sym{other: "a " + e.Name, idx: inner.idx, fields: inner.fields}
		case TyEnum:
			s = c.enumPartSym(e, depth)
		case TyArr:
			s = sym{arrData: e.Data, arrLen: e.Len, opaque: e.Data == nil, rows: isRow(e.Elem)}
		case TyFloat:
			if e.Idx == nil {
				continue
			}
			s = sym{term: e.Idx}
		default:
			if x := scalarOf(e); x != nil {
				s = sym{term: x}
			} else {
				continue
			}
		}
		fields[strconv.Itoa(i)] = s
	}
	return sym{other: "a tuple", fields: fields}
}

// assignFieldPart checks 'r.p.0 = v' (also 'r.p.1.0 = v', 'a[i].p.0 =
// v'): a part of a tuple held in a record field. The part is written
// as a field 'p.0' of the record would be: a slot takes v's value
// (writeSlot), a part that carries an index of the record keeps it.
// It reports false when the place is not such a part.
func (fs *fstate) assignFieldPart(s *syntax.AssignFieldS) bool {
	fe := s.Place
	var steps []int
	var x syntax.Expr = fe
	for {
		f, ok := x.(*syntax.FieldE)
		if !ok {
			break
		}
		k, err := strconv.Atoi(f.Field)
		if err != nil {
			break
		}
		steps = append([]int{k}, steps...)
		x = f.X
	}
	if len(steps) == 0 {
		return false
	}
	if ie, ok := x.(*syntax.IndexE); ok { // a part of an array's element (tuparr.go)
		fs.assignElemTuplePart(s, ie, steps)
		return true
	}
	base, ok := x.(*syntax.FieldE)
	if !ok {
		return false
	}
	const what = "cannot assign this part"
	fs.parWrite(fe.X, s.Pos) // parallel.go
	root := fs.placeRoot(base.X, what)
	rt := fs.borrowAny(base.X)
	if hasErr(rt) {
		fs.taint++
		return true
	}
	r, ok := rt.(TyRec)
	if !ok {
		errf(base.Pos, "%s has no fields", shape(rt))
	}
	def := fs.c.recs.at(r.Name)
	fd, ok := def.field(base.Field)
	if !ok {
		errf(base.Pos, "%s has no field '%s'", r.Name, base.Field)
	}
	fs.fieldVisible(r.Name, base.Field, base.Pos)
	pt := fs.fieldPlace(fe)
	if hasErr(pt) {
		fs.taint++
		return true
	}
	if isLinear(pt) {
		throw(diag.Errorf(s.Pos, "cannot assign the part '%s': it holds %s, and the old value would be dropped without being freed", describe(fe), shape(pt)).
			Note("take the record apart inside 'impl %s' and build a new one, or change the part in place (%s[i] = v)", r.Name, describe(fe)))
	}
	part := partDef(fd, steps)
	_, gone := fs.consumed[root]
	vt := fs.inferTy(s.Val, part.Ty)
	fs.notUsedUpBy(root, gone, describe(fe))
	if hasErr(vt) {
		return true
	}
	vt = coerceWide(part.Ty, s.Val, vt)
	if shape(vt) != shape(pt) {
		errf(s.Val.Info().Pos, "cannot assign %s to '%s', which holds %s", shape(vt), describe(fe), shape(pt))
	}
	if f, ok := pt.(TyFn); ok && vt.(TyFn).key != f.key {
		errf(s.Val.Info().Pos, "cannot assign %s to '%s', which holds %s", fs.c.typeText(vt), describe(fe), fs.c.typeText(pt))
	}
	_, elem := base.X.(*syntax.IndexE)
	if !elem && fs.writeSlot(fe, r.Name, part, vt, s) { // floatslot.go
		if root != nil {
			fs.wrote = append(fs.wrote, root)
		}
		return true
	}
	if elem {
		fs.assignElemPart(s, base, r, part, steps, vt)
		if root != nil {
			fs.wrote = append(fs.wrote, root)
		}
		return true
	}
	// Not a slot: a part with no static value (str, a function value),
	// or a part that carries an index of the record, which keeps its
	// value.
	m := map[string]static.Term{}
	vals := []fieldVal{{fd: part, val: s.Val, pre: vt}}
	eqs := fs.fillFields(r.Name, nil, m, vals)
	for _, q := range eqs {
		fs.prove(static.Eq(static.Subst(q.want, inst(def.Params, r.Idx)), q.have), q.pos,
			fmt.Sprintf("the value of '%s' does not match the %s's index", describe(fe), r.Name),
			fmt.Sprintf("'%s' carries an index of %s, so it keeps its value; build a new %s (in 'impl %s') to change it", describe(fe), r.Name, r.Name, r.Name))
	}
	fs.proveFields(r.Name, m, vals, nil)
	if root != nil {
		fs.wrote = append(fs.wrote, root)
	}
	return true
}

// partDef is the field fd of tuple type seen as the field of its part at
// steps ('p.0'): the part's template, with the holes and facts that
// mention it, named by its path.
func partDef(fd FieldDef, steps []int) FieldDef {
	t := fd.Ty
	name := fd.Name
	for _, k := range steps {
		t = t.(TyTup).Elems[k]
		name = fmt.Sprintf("%s.%d", name, k)
	}
	vars := map[string]bool{}
	var walk func(t Ty)
	walk = func(t Ty) {
		if tt, ok := t.(TyTup); ok {
			for _, e := range tt.Elems {
				walk(e)
			}
			return
		}
		for _, x := range fieldTerms(t) {
			collectVars(x, vars)
		}
	}
	walk(t)
	out := FieldDef{Name: name, Ty: t}
	for _, h := range fd.Holes {
		if vars[h.ID] {
			out.Holes = append(out.Holes, h)
		}
	}
	for _, h := range fd.Hyps {
		hv := map[string]bool{}
		collectVars(h, hv)
		for id := range hv {
			if vars[id] {
				out.Hyps = append(out.Hyps, h)
				break
			}
		}
	}
	switch p := t.(type) {
	case TyInt:
		out.Fixed = p.Fixed
	case TyU64:
		out.Fixed = "u64"
	case TyI128:
		out.Fixed = "i128"
	}
	return out
}

// assignElemPart checks 'a[i].p.0 = v': the element r, as this read gave
// it, stands for itself; a scalar part that is a slot of it takes v's
// value, and the element's invariant is proved for the result (which is
// then forgotten: the next read is fresh). Other parts carry no value
// (str, function values) or an index of the element, which cannot
// change here.
func (fs *fstate) assignElemPart(s *syntax.AssignFieldS, base *syntax.FieldE, r TyRec, part FieldDef, steps []int, vt Ty) {
	def := fs.c.recs.at(r.Name)
	m := map[string]static.Term{}
	vals := []fieldVal{{fd: part, val: s.Val, pre: vt}}
	j, slot := def.Slots[part.Name]
	var params []*static.Var
	if slot {
		params = []*static.Var{def.Params[j]} // the part's template is the slot
	}
	eqs := fs.fillFields(r.Name, params, m, vals)
	if len(eqs) > 0 || !slot && leafTerm(part.Ty) != nil {
		throw(diag.Errorf(s.Pos, "cannot assign '%s': the part carries an index of %s, which an element keeps", describe(s.Place), r.Name).
			Note("swap the element out with replace(..) and build a new one"))
	}
	fs.proveFields(r.Name, m, vals, nil)
	if !slot {
		return
	}
	v, ok := m[def.Params[j].ID]
	if !ok {
		return
	}
	tb := &binding{name: describe(base.X), ty: r}
	fs.setSlots(tb, map[int]static.Term{j: v})
	parts := []string{base.Field}
	for _, k := range steps {
		parts = append(parts, strconv.Itoa(k))
	}
	fs.reprove(tb, r, parts, s.Pos)
}
