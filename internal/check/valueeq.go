package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Structural '==' and '<' known to the checker.
//
// A record or enum value is its tracked parts: indices and slots
// (slots.go). 'a == b' on two such values is the conjunction, over the
// fields (or the active variant's payloads), of the parts' equalities:
// ints, bools and tags as terms, floats with IEEE '==' (as the generated
// C does), arrays and texts as their lengths and a bounded 'forall' over
// their contents, nested records and enums recursively. That is what
// the C functions tl_eq_rec_* and tl_eq_* compute, so the term K agrees
// with the run time wherever every tracked term equals the C value (the
// invariant the checker keeps). A part that no term holds (an array of
// records, an index left out of a field's type, the tail of a list, an
// indexed enum's variant) makes K incomplete: in code the result is then
// 'K && u' with u a fresh bool, which is sound since u is free; in a
// contract or an assert it is an error naming the part (or, in an
// instance of a generic, the clause is dropped: opaque.go).
//
// '<' mirrors tl_cmp_rec_*: each field gives -1, 0 or 1 by '>' and '<'
// (IEEE for floats, so a NaN gives 0 and the next field decides), and
// the first field that is not 0 decides. same_value(a, b) is '==' with
// floats compared as values (the model's one NaN equals itself).

// valWalk builds the terms; it records the first part it cannot express.
type valWalk struct {
	c     *checker
	ident bool // same_value: floats by identity
	miss  string
	known bool            // some part was compared, if only with itself
	deep  bool            // the missing part is a recursive enum's inner node
	stack map[string]bool // enums being walked (a cycle is not followed)
	// In code: a fresh term for an untracked part of an order, and a
	// fact about it. Nil in contracts.
	fresh  func(display string, s static.Sort) static.Term
	assume func(static.Term)
}

func (c *checker) newWalk(ident bool) *valWalk {
	return &valWalk{c: c, ident: ident, stack: map[string]bool{}}
}

// drops reports whether a clause with the comparison is dropped or an error:
// a part is missing, and it may not be about the others alone (Known,
// opaque.go) or there are none.
func (w *valWalk) drops(known bool) bool {
	return w.miss != "" && !(known && w.known)
}

func (w *valWalk) untracked(format string, args ...any) {
	if w.miss == "" {
		w.miss = fmt.Sprintf(format, args...)
	}
}

// withHoles is holes and the variables vs.
func withHoles(holes map[string]bool, vs ...[]*static.Var) map[string]bool {
	n := 0
	for _, l := range vs {
		n += len(l)
	}
	if n == 0 {
		return holes
	}
	out := make(map[string]bool, len(holes)+n)
	for k := range holes {
		out[k] = true
	}
	for _, l := range vs {
		for _, v := range l {
			out[v.ID] = true
		}
	}
	return out
}

// mentions reports whether t uses one of the holes: a part that is fresh
// at every read, so it says nothing about the value.
func mentions(t static.Term, holes map[string]bool) bool {
	if t == nil {
		return true
	}
	if len(holes) == 0 {
		return false
	}
	fv := map[string]*static.Var{}
	static.FreeVars(t, fv)
	for id := range fv {
		if holes[id] {
			return true
		}
	}
	return false
}

func sameTerm(a, b static.Term) bool {
	if a == nil || b == nil {
		return false
	}
	if va, ok := a.(*static.Var); ok {
		vb, ok := b.(*static.Var)
		return ok && va == vb
	}
	return a.String() == b.String()
}

// eq is the known part of 'a == b', two values of one type; path names a.
func (w *valWalk) eq(a, b Ty, holes map[string]bool, path string) static.Term {
	scalar := func(x, y static.Term) static.Term {
		if mentions(x, holes) || mentions(y, holes) {
			w.untracked("'%s' is not recorded by the type that holds it", path)
			return static.Bool(true)
		}
		w.known = true
		if sameTerm(x, y) {
			return static.Bool(true)
		}
		return static.Eq(x, y)
	}
	switch x := a.(type) {
	case TyInt:
		if y, ok := b.(TyInt); ok {
			return scalar(x.Idx, y.Idx)
		}
	case TyU64:
		if y, ok := b.(TyU64); ok {
			return scalar(x.Idx, y.Idx)
		}
	case TyI128:
		if y, ok := b.(TyI128); ok {
			return scalar(x.Idx, y.Idx)
		}
	case TyBool:
		if y, ok := b.(TyBool); ok {
			return scalar(x.Idx, y.Idx)
		}
	case TyFloat:
		if y, ok := b.(TyFloat); ok {
			if mentions(x.Idx, holes) || mentions(y.Idx, holes) {
				w.untracked("the float '%s' is not recorded by the type that holds it", path)
				return static.Bool(true)
			}
			w.known = true
			if w.ident {
				if sameTerm(x.Idx, y.Idx) {
					return static.Bool(true)
				}
				return static.Eq(x.Idx, y.Idx)
			}
			return static.FBin("==", x.Idx, y.Idx, nil)
		}
	case TyArr:
		if y, ok := b.(TyArr); ok {
			return w.arr(x, y, holes, path)
		}
	case TyRec:
		if y, ok := b.(TyRec); ok && y.Name == x.Name {
			return w.rec(x, y, holes, path)
		}
	case TyEnum:
		if y, ok := b.(TyEnum); ok && y.Name == x.Name {
			return w.enum(x, y, holes, path)
		}
	case TyTup: // part by part, as tl_eq_tup_* does
		if y, ok := b.(TyTup); ok && len(y.Elems) == len(x.Elems) {
			var conj []static.Term
			for i := range x.Elems {
				conj = append(conj, w.eq(x.Elems[i], y.Elems[i], holes, fmt.Sprintf("%s.%d", path, i)))
			}
			return static.And(conj...)
		}
	}
	w.untracked("'%s' is %s, which has no static value", path, shape(a))
	return static.Bool(true)
}

// arr compares two arrays or texts: lengths, then the elements below it.
func (w *valWalk) arr(x, y TyArr, holes map[string]bool, path string) static.Term {
	what := "the array"
	if x.Elem.Kind == syntax.RByte {
		what = "the text"
	}
	if mentions(x.Len, holes) || mentions(y.Len, holes) {
		w.untracked("the length of %s '%s' is not tracked", what, path)
		return static.Bool(true)
	}
	w.known = true
	n := static.Eq(x.Len, y.Len)
	if sameTerm(x.Len, y.Len) {
		n = static.Bool(true)
	}
	if x.Elem.Kind == syntax.RArr || mentions(x.Data, holes) || mentions(y.Data, holes) || x.Data.Sort() != y.Data.Sort() || !x.Data.Sort().IsArray() {
		if x.Elem.Kind == syntax.RByte {
			w.untracked("the bytes of the text '%s' are not tracked", path)
		} else {
			w.untracked("'%s' is an array of %s, whose contents are not tracked", path, elemName(x.Elem))
		}
		return n
	}
	el := static.ElemOf(x.Data.Sort())
	if sameTerm(x.Data, y.Data) && !w.floats(el) {
		if miss := w.c.unknownPart(el, path+"[k]"); miss != "" {
			w.untracked("%s", miss)
		}
		return n // the same contents, as far as they are known
	}
	k := &static.Var{ID: boundID(), Display: "k", S: static.SInt}
	ea, eb := static.Select(x.Data, k), static.Select(y.Data, k)
	var e static.Term
	switch {
	case el.IsStruct() && !w.c.oneTerm(el):
		e = w.eq(structValue(ea), structValue(eb), holes, path+"[k]")
	case el.IsStruct():
		var conj []static.Term
		for i, f := range el.StructFields() {
			conj = append(conj, w.scalarEq(f.Sort, static.Field(ea, i), static.Field(eb, i)))
		}
		e = static.And(conj...)
	default:
		e = w.scalarEq(el, ea, eb)
	}
	in := static.And(static.Bin("<=", static.Int(0), k), static.Bin("<", k, x.Len))
	q := &static.Quant{All: true, Vars: []*static.Var{k}, Body: static.Implies(in, e)}
	return static.And(n, q)
}

// unknownPart says which part of a value of the sort s, called name, or of an
// element of such contents, its term says nothing about: "'a[k].s' is str,
// which ..". It is empty when there is none.
func (c *checker) unknownPart(s static.Sort, name string) string {
	for s.IsArray() || s.Is2D() {
		if s.Is2D() {
			s = static.CellsOf(s)
		} else {
			s = static.ElemOf(s)
		}
		name += "[k]"
	}
	if !s.IsStruct() || c.oneTerm(s) {
		return ""
	}
	w := c.newWalk(true)
	v := func() Ty { return structValue(&static.Var{ID: boundID(), Display: name, S: s}) }
	w.eq(v(), v(), nil, name)
	return w.miss
}

// floats reports whether elements of sort s hold a float, whose '=='
// is not reflexive.
func (w *valWalk) floats(s static.Sort) bool {
	if w.ident {
		return false
	}
	if static.IsFloatSort(s) {
		return true
	}
	if s.IsStruct() {
		for _, f := range s.StructFields() {
			if static.IsFloatSort(f.Sort) {
				return true
			}
		}
	}
	return false
}

func (w *valWalk) scalarEq(s static.Sort, a, b static.Term) static.Term {
	if static.IsFloatSort(s) && !w.ident {
		return static.FBin("==", a, b, nil)
	}
	return static.Eq(a, b)
}

func (w *valWalk) rec(x, y TyRec, holes map[string]bool, path string) static.Term {
	def, ok := w.c.recs.get(x.Name)
	if !ok || def == nil || len(x.Idx) != len(def.Params) || len(y.Idx) != len(def.Params) {
		w.untracked("'%s' is a value of %s, which has no static value here", path, archDisplay(x.Name))
		return static.Bool(true)
	}
	ma, mb := def.inst(x.Idx), def.inst(y.Idx)
	var conj []static.Term
	for _, fd := range def.Fields {
		conj = append(conj, w.eq(substTy(fd.Ty, ma), substTy(fd.Ty, mb), withHoles(holes, fd.Holes), path+"."+fd.Name))
	}
	return static.And(conj...)
}

func (w *valWalk) enum(x, y TyEnum, holes map[string]bool, path string) static.Term {
	def, ok := w.c.enums.get(x.Name)
	switch {
	case !ok || def == nil || def.Arch != nil || def.Dyn != "":
		w.untracked("'%s' is a value of a type parameter, which has no static value", path)
		return static.Bool(true)
	case w.stack[x.Name]:
		w.untracked("'%s' holds another %s, and only the outer node is known", path, archDisplay(x.Name))
		w.deep = true
		return static.Bool(true)
	case !def.Tagged || len(x.Idx) != len(def.Params) || len(y.Idx) != len(def.Params):
		w.untracked("'%s' is a value of the indexed enum '%s', whose variant is not tracked", path, archDisplay(x.Name))
		return static.Bool(true)
	}
	ta, tb := x.Idx[0], y.Idx[0]
	if mentions(ta, holes) || mentions(tb, holes) {
		w.untracked("the variant of '%s' is not tracked", path)
		return static.Bool(true)
	}
	w.stack[x.Name] = true
	defer delete(w.stack, x.Name)
	conj := []static.Term{static.Eq(ta, tb)}
	if sameTerm(ta, tb) {
		conj[0] = static.Bool(true)
	}
	ma, mb := def.inst(x.Idx), def.inst(y.Idx)
	for _, v := range def.Variants {
		if len(v.Fields) == 0 {
			continue
		}
		var pc []static.Term
		for _, f := range v.Fields {
			pc = append(pc, w.eq(substTy(f.Ty, ma), substTy(f.Ty, mb), withHoles(holes, f.Holes, v.Locals), path+"."+f.Name))
		}
		if p := static.And(pc...); !isTrue(p) {
			conj = append(conj, static.Implies(static.Eq(ta, v.tagConst()), p))
		}
	}
	return static.And(conj...)
}

func isTrue(t static.Term) bool {
	b, ok := t.(static.BoolC)
	return ok && b.V
}

// ord is the order of two values as tl_cmp_* computes it: below (the
// C function gives -1), above (1), or neither (0: equal there, which for
// a float NaN is not '==').
type ord struct{ lt, gt, eq static.Term }

// someOrd is an untracked part's place in an order: in code a fresh
// -1, 0 or 1 (with 0 exactly when eq holds, if eq is given), in a
// contract nothing (the walk is incomplete).
func (w *valWalk) someOrd(path string, eq static.Term) ord {
	if w.fresh == nil {
		return ord{static.Bool(false), static.Bool(false), static.Bool(true)}
	}
	c := w.fresh("cmp("+path+")", static.SInt)
	w.assume(static.And(static.Bin(">=", c, static.Int(-1)), static.Bin("<=", c, static.Int(1))))
	if eq != nil {
		w.assume(static.Eq(static.Eq(c, static.Int(0)), eq))
	}
	return ord{static.Bin("<", c, static.Int(0)), static.Bin(">", c, static.Int(0)), static.Eq(c, static.Int(0))}
}

// order is the order of a and b, field by field as tl_cmp_rec_* does:
// the first field where they are not equal decides.
func (w *valWalk) order(a, b Ty, holes map[string]bool, path string) ord {
	scalar := func(x, y static.Term) ord {
		if mentions(x, holes) || mentions(y, holes) {
			w.untracked("'%s' is not recorded by the type that holds it", path)
			return w.someOrd(path, nil)
		}
		if sameTerm(x, y) {
			return ord{static.Bool(false), static.Bool(false), static.Bool(true)}
		}
		return ord{static.Bin("<", x, y), static.Bin(">", x, y), static.Eq(x, y)}
	}
	switch x := a.(type) {
	case TyInt:
		if y, ok := b.(TyInt); ok {
			return scalar(x.Idx, y.Idx)
		}
	case TyU64:
		if y, ok := b.(TyU64); ok {
			return scalar(x.Idx, y.Idx)
		}
	case TyI128:
		if y, ok := b.(TyI128); ok {
			return scalar(x.Idx, y.Idx)
		}
	case TyFloat:
		if y, ok := b.(TyFloat); ok {
			if mentions(x.Idx, holes) || mentions(y.Idx, holes) {
				w.untracked("the float '%s' is not recorded by the type that holds it", path)
				return w.someOrd(path, nil)
			}
			lt, gt := static.FBin("<", x.Idx, y.Idx, nil), static.FBin(">", x.Idx, y.Idx, nil)
			return ord{lt, gt, static.And(static.Not(lt), static.Not(gt))}
		}
	case TyEnum:
		if y, ok := b.(TyEnum); ok && len(x.Idx) == 1 && len(y.Idx) == 1 {
			if def, ok := w.c.enums.get(x.Name); ok && def != nil && def.Simple {
				return scalar(x.Idx[0], y.Idx[0])
			}
		}
	case TyArr:
		if y, ok := b.(TyArr); ok && x.Elem.Kind == syntax.RByte {
			// Texts: bytes, a proper prefix first. Only whether they are
			// equal is known.
			sub := w.c.newWalk(false)
			eq := sub.eq(x, y, holes, path)
			if sub.miss != "" {
				eq = nil
			}
			w.untracked("the order of the texts '%s' is not tracked", path)
			return w.someOrd(path, eq)
		}
	case TyRec:
		if y, ok := b.(TyRec); ok && y.Name == x.Name {
			def, ok := w.c.recs.get(x.Name)
			if ok && def != nil && len(x.Idx) == len(def.Params) && len(y.Idx) == len(def.Params) {
				ma, mb := def.inst(x.Idx), def.inst(y.Idx)
				fs := make([]ord, len(def.Fields))
				for i, fd := range def.Fields {
					fs[i] = w.order(substTy(fd.Ty, ma), substTy(fd.Ty, mb), withHoles(holes, fd.Holes), path+"."+fd.Name)
				}
				return lexOrd(fs)
			}
		}
	case TyTup: // lexicographic, as tl_cmp_tup_* does
		if y, ok := b.(TyTup); ok && len(y.Elems) == len(x.Elems) {
			fs := make([]ord, len(x.Elems))
			for i := range x.Elems {
				fs[i] = w.order(x.Elems[i], y.Elems[i], holes, fmt.Sprintf("%s.%d", path, i))
			}
			return lexOrd(fs)
		}
	}
	w.untracked("'%s' is %s, which has no static order", path, shape(a))
	return w.someOrd(path, nil)
}

// lexOrd folds the orders of the fields (or parts) fs from the last:
// the first one where the values differ decides.
func lexOrd(fs []ord) ord {
	res := ord{static.Bool(false), static.Bool(false), static.Bool(true)}
	for i := len(fs) - 1; i >= 0; i-- {
		f := fs[i]
		res = ord{
			static.Or(f.lt, static.And(f.eq, res.lt)),
			static.Or(f.gt, static.And(f.eq, res.gt)),
			static.And(f.eq, res.eq),
		}
	}
	return res
}

// cmpOp is the bool of 'a op b' for op '<', '<=', '>' or '>=' and the
// order o of a and b.
func cmpOp(op string, o ord) static.Term {
	switch op {
	case "<":
		return o.lt
	case ">":
		return o.gt
	case "<=":
		return static.Not(o.gt)
	}
	return static.Not(o.lt)
}

// err is the error for a comparison e whose value has a part with no
// static value (the walk's miss).
func (w *valWalk) err(e syntax.Expr) *diag.Error {
	err := diag.Errorf(e.Info().Pos, "'%s' has no static value: %s", srcText(e), w.miss)
	if w.deep {
		return err.Note("write a spec fn for deep equality, or compare the parts you need")
	}
	return err.Note("compare the parts you need (as 'len(a.items) == len(b.items)' or 'a.id == b.id'), or state the fact with a spec fn")
}

// valView is a whole record or enum value named in a static expression:
// its type and the variables in it that are fresh at every read.
type valView struct {
	ty    Ty
	holes map[string]bool
}

// valueView resolves e to a whole record or payload enum value: a name,
// a path of record fields from one, or old(..) of those. ok is false for
// anything else (conv handles it).
func valueView(e syntax.Expr, look lookupFn) (valView, bool) {
	when := ""
	if call, ok := e.(*syntax.CallE); ok && call.Name == "old" && len(call.Args) == 1 && call.Field == nil {
		when, e = "old ", call.Args[0]
	}
	root, parts := fieldPath(e)
	if root == nil {
		return valView{}, false
	}
	s, ok := look(when + root.Name)
	if !ok || s.val == nil {
		return valView{}, false
	}
	k, _ := look(checkerKey)
	c := k.c
	if c == nil {
		return valView{}, false
	}
	v := valView{ty: s.val}
	for _, p := range parts {
		r, isRec := v.ty.(TyRec)
		if !isRec {
			return valView{}, false
		}
		def, ok := c.recs.get(r.Name)
		if !ok || def == nil || len(r.Idx) != len(def.Params) {
			return valView{}, false
		}
		fd, ok := def.field(p)
		if !ok {
			return valView{}, false
		}
		v.holes = withHoles(v.holes, fd.Holes)
		v.ty = substTy(fd.Ty, def.inst(r.Idx))
	}
	switch t := v.ty.(type) {
	case TyRec:
		return v, true
	case TyEnum:
		def, ok := c.enums.get(t.Name)
		return v, ok && def != nil && !def.Simple
	}
	return valView{}, false
}

// convValueOp converts '==', '!=', '<', '<=', '>' or '>=' between two
// whole record or enum values in a static expression (ok false if e is
// not one).
func convValueOp(e *syntax.BinE, look lookupFn) (static.Term, bool) {
	switch e.Op {
	case "==", "!=", "<", "<=", ">", ">=":
	default:
		return nil, false
	}
	a, okA := valueView(e.L, look)
	b, okB := valueView(e.R, look)
	if !okA || !okB {
		return nil, false
	}
	k, _ := look(checkerKey)
	c := k.c
	if valName(a.ty) != valName(b.ty) {
		errf(e.R.Info().Pos, "cannot compare %s with %s", shape(a.ty), shape(b.ty))
	}
	bound := "Eq"
	if e.Op != "==" && e.Op != "!=" {
		bound = "Ord"
	}
	if ok, why := c.satisfies(&syntax.TNamed{Name: valName(a.ty)}, bound); !ok {
		err := diag.Errorf(e.Pos, "'%s' cannot be used on %s: not every part of it has %s", e.Op, shape(a.ty), opName(bound))
		if why != "" {
			err.Note("%s", why)
		}
		throw(err)
	}
	w := c.newWalk(false)
	holes := withHoles(a.holes)
	for id := range b.holes {
		if holes == nil {
			holes = map[string]bool{}
		}
		holes[id] = true
	}
	var t static.Term
	if bound == "Eq" {
		t = w.eq(a.ty, b.ty, holes, describeOld(e.L))
		if e.Op == "!=" {
			t = static.Not(t)
		}
	} else {
		t = cmpOp(e.Op, w.order(a.ty, b.ty, holes, describeOld(e.L)))
	}
	if w.drops(e.Known) {
		throwIf(true, w.err(e))
	}
	return t, true
}

// convSameWhole is same_value(a, b) on two whole record or enum values.
func convSameWhole(e *syntax.CallE, look lookupFn) (static.Term, bool) {
	a, okA := valueView(e.Args[0], look)
	b, okB := valueView(e.Args[1], look)
	if !okA || !okB {
		return nil, false
	}
	if valName(a.ty) != valName(b.ty) {
		errf(e.Pos, "same_value compares two values of one type, not %s with %s", shape(a.ty), shape(b.ty))
	}
	k, _ := look(checkerKey)
	w := k.c.newWalk(true)
	holes := map[string]bool{}
	for id := range a.holes {
		holes[id] = true
	}
	for id := range b.holes {
		holes[id] = true
	}
	t := w.eq(a.ty, b.ty, holes, describeOld(e.Args[0]))
	if w.drops(e.Known) {
		throwIf(true, w.err(e))
	}
	return t, true
}

func valName(t Ty) string {
	switch t := t.(type) {
	case TyRec:
		return t.Name
	case TyEnum:
		return t.Name
	}
	return ""
}

// describeOld is describe, with old(..) kept.
func describeOld(e syntax.Expr) string {
	if call, ok := e.(*syntax.CallE); ok && call.Name == "old" && len(call.Args) == 1 {
		return "old(" + describe(call.Args[0]) + ")"
	}
	return describe(e)
}

// codeWalk is a walk for '==' or '<' in code: untracked parts of an
// order get fresh signs.
func (fs *fstate) codeWalk() *valWalk {
	w := fs.c.newWalk(false)
	w.fresh = func(d string, s static.Sort) static.Term { return fs.fresh(d, s) }
	w.assume = fs.assume
	return w
}

// erasedCmp reports whether a comparison is in erased code (an assert,
// a ghost let, a lemma), where it must have a static value.
func (fs *fstate) erasedCmp() bool { return fs.ghost || fs.erased > 0 }
