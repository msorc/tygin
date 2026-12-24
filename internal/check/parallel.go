package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Parallel loops.
//
//	parallel for i in lo..hi owns a[e(i)], b[l(i)..h(i)] ensures P(i) { body }
//
// The iterations run on several threads, in any order, and leave the
// same bits as the sequential loop. That holds because
//
//  1. what two iterations own is disjoint (proved here, ownsDisjoint);
//  2. an iteration touches an array that some clause names only inside
//     its own part, reads included (ownedPart, inRegion), and never names
//     it as a whole (parUse): a callee could read the rest;
//  3. every other value from outside the loop is read-only: no
//     assignment, no write in place, no move (parWrite, loopLinear);
//  4. the body and all it calls only compute (effects.go).
//
// Aliasing needs no rule of its own: two names never reach one array
// (noOverlap, linear values), but for a part bound by a borrowed 'match',
// and a write to the array such a part comes from is an error already
// (matchElemWrites reads fs.wrote, which the loop extends).
//
// The body is checked once, for an arbitrary i in lo..hi. The contents of
// an owned array that the body writes are then unknown, except that i's
// own part is as it was before the loop: what the other iterations have
// done by now can be anything. So a fact proved about the array at the
// end of the body holds whatever the rest of the array is, and in
// particular for the final contents, where i's part is as i left it.
// That is why 'forall i :: P(i)' may be assumed of the final contents
// after the loop. Cells before the first part and after the last one are
// unchanged when the parts are in order (ownedPart.ordered).
//
// Inside the loop and its clauses old(a) is a when the loop started.

// parCtx is the parallel loop whose body is being checked.
type parCtx struct {
	s     *syntax.ForS
	outer map[*binding]bool // the bindings around the loop
	pre   map[*binding]Ty   // their types when it started
	parts []*ownedPart
	// ok are the mentions of an owned array that only lead to an element
	// or to its length: not a use of the whole.
	ok   map[syntax.Expr]bool
	caps map[*binding]bool
	// reds are the reductions (reduce.go), by var and in clause order.
	reds    map[*binding]*redVar
	redList []*redVar
}

// ownedPart is one a[e] or a[l..h] of an 'owns' clause.
type ownedPart struct {
	src     syntax.Expr
	arr     syntax.Expr // a, a variable or a field path
	b       *binding    // its root
	path    string      // the fields from b to a, "" for b itself
	lo, hi  static.Term // the part is lo..hi; hi is nil for the one cell lo
	ordered bool        // the parts follow each other as the counter grows
	written bool
	resized bool          // its elements are rows, and replace may change their lengths
	facts   []static.Term // the widths of the array elements that lo and hi read
}

func (p *ownedPart) text() string { return "owns " + format.ExprString(p.src) }

// end is one past the last cell.
func (p *ownedPart) end() static.Term {
	if p.hi == nil {
		return static.Bin("+", p.lo, static.Int(1))
	}
	return p.hi
}

func (p *ownedPart) sameArray(q *ownedPart) bool { return p.b == q.b && p.path == q.path }

// at is the part with the counter iv replaced by t.
func (p *ownedPart) at(iv *static.Var, t static.Term) *ownedPart {
	q := *p
	m := map[string]static.Term{iv.ID: t}
	q.lo = static.Subst(p.lo, m)
	if p.hi != nil {
		q.hi = static.Subst(p.hi, m)
	}
	q.facts = nil
	for _, f := range p.facts {
		q.facts = append(q.facts, static.Subst(f, m))
	}
	return &q
}

// running reports whether the code being checked runs in a parallel
// loop: erased code never does, so it may mention anything.
func (fs *fstate) running() bool { return fs.par != nil && !fs.ghost && fs.erased == 0 }

func (fs *fstate) parallelFor(s *syntax.ForS) {
	switch {
	case fs.ghost || fs.erased > 0:
		errf(s.Pos, "a proof has no parallel loops: use an ordinary 'for'")
	case fs.par != nil:
		throw(diag.Errorf(s.Pos, "a parallel loop cannot stand directly inside another one").
			Note("the outer loop uses every thread already: write the inner one as an ordinary 'for'"))
	case fs.clo != nil:
		throw(diag.Errorf(s.Pos, "a closure cannot hold a parallel loop").
			Note("put the loop in a function and call it from the closure"))
	case len(s.Par.Owns) == 0 && len(s.Par.Reduce) == 0:
		throw(diag.Errorf(s.Pos, "a parallel loop needs 'owns' or 'reduce': the part of an array each iteration writes, or a var it adds to").
			Note("as in 'parallel for i in 0..n owns out[i] { out[i] = f(a[i]); }' or 'parallel for i in 0..n reduce s with + { s += a[i]; }'; nothing else that is outside the loop can be changed in it"))
	}
	if s.Iter != nil && fs.forIn(s) {
		return // a list: forList has reported it
	}
	lo := fs.wantInt(s.Lo, fs.infer(s.Lo))
	hi := fs.wantInt(s.Hi, fs.infer(s.Hi))
	if prev := fs.lookupOwn(s.Var); prev != nil && fs.mustUse(prev) {
		fs.report(diag.Errorf(s.VarPos, "this 'for' shadows '%s' while it is still live", s.Var).
			Note("the previous '%s' (%s) would leak; use it up first or pick another name", s.Var, shape(prev.ty)))
		fs.setLenient(prev)
	}
	par := &parCtx{s: s, outer: map[*binding]bool{}, pre: map[*binding]Ty{}, ok: map[syntax.Expr]bool{}, caps: map[*binding]bool{}}
	s.Par.Captures = nil
	for sc := fs.scope; sc != nil; sc = sc.up {
		par.outer[sc.b] = true
		par.pre[sc.b] = sc.b.ty
	}
	fs.reductions(par) // reduce.go
	outer, mark, start, dead, loop := fs.scope, len(fs.hyps), copyConsumed(fs.consumed), fs.dead, fs.loop
	views := map[*binding]bool{}
	leave := func() {
		for b, v := range views {
			b.view = v
		}
		fs.par, fs.loop = nil, loop
	}
	defer func() { leave(); fs.scope = outer }()

	iv := fs.fresh(s.Var, static.SInt)
	ctr := fs.bind(s.Var, TyInt{Idx: iv}, false, s.VarPos)
	ctr.counter = true
	in := func(t static.Term) static.Term {
		return static.And(static.Bin("<=", lo, t), static.Bin("<", t, hi))
	}
	fs.assume(in(iv))
	if !hiddenIndex(s.Var) {
		fs.recordBind(s.Var, ctr.ty, ctr.ty, s.VarPos)
	}
	for _, e := range s.Par.Owns {
		par.parts = append(par.parts, fs.ownedPart(e, par))
	}
	fs.ownsDisjoint(par.parts, iv, hi)

	names, rows := map[string]bool{}, map[string]bool{}
	fs.c.assignedIn(s.Body, names)
	fs.c.rowWritesIn(s.Body, rows)
	sw := fs.slotWritesIn(s.Body)
	replaced := map[string]bool{}
	walkExpr(s.Body, func(x syntax.Expr) {
		if c, ok := x.(*syntax.CallE); ok && c.Name == "replace" && len(c.Args) > 0 {
			if v, path := fieldPath(c.Args[0]); v != nil { // not a row: replace(g[y], k, v)
				replaced[v.Name+"."+strings.Join(path, ".")] = true
			}
		}
	})
	for i, p := range par.parts {
		p.written = names[p.b.name] || rows[p.b.name]
		p.resized = replaced[p.b.name+"."+p.path]
		if p.written && !seenPart(par.parts[:i], p) {
			fs.havocPart(p, sw)
		}
	}
	for _, p := range par.parts {
		if now, before := fs.partData(p.b.ty, p), fs.partData(par.pre[p.b], p); !p.written || now == nil {
			continue
		} else if p.hi == nil {
			fs.assume(static.Eq(static.Select(now, p.lo), static.Select(before, p.lo)))
		} else {
			fs.assumeSame(now, before, func(k static.Term) static.Term {
				return static.And(static.Bin("<=", p.lo, k), static.Bin("<", k, p.hi))
			})
		}
	}
	for b := range par.outer {
		if views[b] = b.view; !par.owned(b) {
			b.view = true // nothing may write it in place
		}
	}
	fs.par = par
	fs.startShares(par)
	ensures := trackedClauses(inInstanceOf(fs.sig.Decl), s.Par.Ensures, func(e syntax.Expr) { fs.clauseTerm(e) })
	wrote := len(fs.wrote)
	headTy := map[*binding]Ty{}
	for b := range par.outer {
		headTy[b] = b.ty
	}
	l := &loopCtx{start: start, scope: fs.scope, mark: len(fs.hyps), par: true}
	l.end = func(cont string) {
		for sc := outer; sc != nil; sc = sc.up {
			if b := sc.b; par.reds[b] == nil {
				fs.stillKept(b, par.pre[b], headTy[b], b.ty, s.Body.Pos, "the loop body changes '%s' in a way the code after the loop does not see", // kept.go
					"write it directly in the body, not through another name")
				if par.owned(b) {
					fs.fieldsKept(b, par.pre[b], headTy[b], b.ty, sw.paths[b.name], s.Body.Pos, "the loop body changes '%s' in a way the code after the loop does not see",
						"write it directly in the body, not through another name")
				}
			}
		}
		at := ""
		if cont != "" {
			at = " (here: at " + cont + ")"
		}
		inner := fs.scope // the clauses speak of the names outside the body
		fs.scope = l.scope
		defer func() { fs.scope = inner }()
		for _, e := range ensures {
			fs.sliceBounds(e)
			fs.prove(fs.clauseTerm(e), e.Info().Pos, "an iteration may not do what the parallel loop 'ensures'",
				"it must hold at the end of every iteration"+at,
				"an iteration knows only its own part of an owned array; old(a) is a when the loop started")
		}
		if len(par.redList) > 0 {
			mark := len(fs.hyps)
			for _, e := range ensures {
				fs.assume(fs.clauseTerm(e))
			}
			fs.reduceEnd(par, lo, hi)
			fs.hyps = fs.hyps[:mark]
		}
	}
	fs.loop = l
	if bt := fs.inferExpect(s.Body, wantVal(TyUnit{})); !hasErr(bt) {
		if _, ok := bt.(TyUnit); !ok {
			errf(s.Body.Pos, "a loop body must produce unit, but this one produces %s", shape(bt))
		}
	}
	if fs.dead == alive {
		fs.loopLinear(l, s.Body.Pos)
		l.end("")
	}
	for _, b := range fs.wrote[wrote:] {
		if par.outer[b] && !par.owned(b) { // parWrite or the view should have said so
			errf(s.Pos, "the body may change '%s', which the iterations share", b.name)
		}
	}

	// After the loop.
	fs.hyps, fs.consumed, fs.dead = fs.hyps[:mark], start, dead
	for b, t := range par.pre {
		b.ty = t
	}
	leave()
	for i, p := range par.parts {
		if !p.written || seenPart(par.parts[:i], p) {
			continue
		}
		fs.havocPart(p, sw)
		fs.wrote = append(fs.wrote, p.b)
		after, before := fs.partData(p.b.ty, p), fs.partData(par.pre[p.b], p)
		if after == nil {
			continue
		}
		fs.assume(static.Implies(static.Bin("<=", hi, lo), static.Eq(after, before))) // no iteration
		ordered := true
		for _, q := range par.parts {
			ordered = ordered && (q.ordered || !q.sameArray(p))
		}
		if !ordered {
			continue
		}
		last := static.Bin("-", hi, static.Int(1))
		if fs.coversAll(par.parts, p, iv, lo, hi) {
			continue // no cell lies outside
		}
		fs.assumeSame(after, before, func(k static.Term) static.Term {
			out := []static.Term{static.Bin("<", lo, hi)}
			for _, q := range par.parts {
				if q.sameArray(p) {
					out = append(out, static.Or(static.Bin("<", k, q.at(iv, lo).lo), static.Bin(">=", k, q.at(iv, last).end())))
				}
			}
			return static.And(out...)
		})
	}
	if len(ensures) > 0 || len(par.redList) > 0 {
		fs.par = par // for old(a)
		q := &static.Var{ID: boundID(), Display: s.Var, S: static.SInt}
		ctr.ty = TyInt{Idx: q}
		shares := fs.shareArrays(par, q) // reduce.go: s is iteration q's share
		for _, e := range ensures {
			fs.assume(&static.Quant{All: true, Vars: []*static.Var{q}, Body: static.Implies(in(q), fs.clauseTerm(e))})
		}
		fs.reduceAfter(par, shares, lo, hi)
	}
}

// clauseTerm converts an 'ensures' of the loop.
func (fs *fstate) clauseTerm(e syntax.Expr) static.Term {
	fs.pure(e)
	t := conv(e, fs.look, nil)
	wantSort(e, t, static.SBool)
	return t
}

// ownedPart checks one a[i] or a[lo..hi] of an 'owns' clause, for the
// arbitrary iteration whose facts are assumed.
func (fs *fstate) ownedPart(e syntax.Expr, par *parCtx) *ownedPart {
	p := &ownedPart{src: e}
	var ends []syntax.Expr
	switch x := e.(type) {
	case *syntax.IndexE:
		p.arr, ends = x.Arr, []syntax.Expr{x.Idx}
	case *syntax.SliceE:
		p.arr, ends = x.Arr, []syntax.Expr{x.Lo, x.Hi}
	}
	pos := e.Info().Pos
	root, parts := fieldPath(p.arr)
	if root == nil {
		throw(diag.Errorf(pos, "'%s' names a part of '%s', which is not a variable or a field", p.text(), describe(p.arr)).
			Note("a row of an array of arrays is owned as a whole: 'owns g[y]'"))
	}
	t := fs.borrowAny(syntax.CloneExpr(p.arr))
	a, ok := t.(TyArr)
	if !ok {
		if hasErr(t) {
			fs.taint++
		}
		errf(pos, "'owns' names a part of an array, but '%s' is %s", describe(p.arr), shape(t))
	}
	const what = "a parallel loop cannot own this array"
	if a.Elem.Kind == syntax.RByte {
		throw(diag.Errorf(pos, "%s: '%s' is a text, and texts are immutable", what, describe(p.arr)).
			Note("the iterations may read it without owning it"))
	}
	p.b, p.path = fs.lookupBinding(root.Name), strings.Join(parts, ".")
	fs.notBorrowed(p.b, pos, "owned in parts by a parallel loop")
	if fs.readOnly(root) {
		throw(fs.readOnlyErr(p.arr, pos, what))
	}
	if fs.c.elemHoldsResource(a.Elem, map[string]bool{}) {
		throw(diag.Errorf(pos, "%s: its elements may hold a file, a socket, a channel, a C handle, a linear function value or a trait object", what).
			Note("freeing one of those does more than compute, and a parallel loop may only compute"))
	}
	if fe, ok := p.arr.(*syntax.FieldE); ok {
		fs.fieldTarget(fe, what)
		if a.Data != nil {
			fs.slotOf(p.b, parts, fe, what)
		}
		if inv := fs.c.slotInvariant(p.b.ty.(TyRec).Name, parts); inv != "" {
			throw(diag.Errorf(pos, "%s: the invariant of '%s' speaks of the contents of '%s'", what, inv, describe(p.arr)).
				Note("while other iterations write, nobody can tell whether it holds; fill a plain array in parallel and build the record from it"))
		}
	}
	ts := make([]static.Term, len(ends))
	for i, x := range ends {
		fs.pure(x)
		fs.par = par // for old(a)
		ts[i] = conv(x, fs.look, nil)
		p.facts = append(p.facts, fs.widthsRead(x)...)
		fs.par = nil
		wantSort(x, ts[i], static.SInt)
	}
	for _, f := range p.facts {
		fs.assume(f)
	}
	zero := static.Int(0)
	p.lo = ts[0]
	length := fmt.Sprintf("'%s' has length %s", describe(p.arr), a.Len)
	if len(ts) == 1 {
		fs.prove(static.And(static.Bin("<=", zero, p.lo), static.Bin("<", p.lo, a.Len)), pos,
			fmt.Sprintf("'%s' may be outside the array", p.text()), length)
		return p
	}
	p.hi = ts[1]
	fs.prove(static.And(static.Bin("<=", zero, p.lo), static.Bin("<=", p.lo, p.hi), static.Bin("<=", p.hi, a.Len)), pos,
		fmt.Sprintf("'%s' may not be a range of the array", p.text()), length, "a range a[lo..hi] needs 0 <= lo <= hi <= len(a)")
	return p
}

// widthsRead are the ranges of the fixed-width elements that e reads, as
// idx[k] does in 'owns a[idx[k]]' (when it runs, readElem assumes them).
func (fs *fstate) widthsRead(e syntax.Expr) []static.Term {
	var out []static.Term
	under := map[syntax.Expr]bool{} // in a quantifier: its names mean nothing here
	walkExpr(e, func(x syntax.Expr) {
		if q, ok := x.(*syntax.QuantE); ok {
			walkExpr(q.Body, func(y syntax.Expr) { under[y] = true })
		}
	})
	var elem func(arr syntax.Expr) Elem
	elem = func(arr syntax.Expr) Elem {
		if row, ok := arr.(*syntax.IndexE); ok {
			if el := elem(row.Arr); isRow(el) {
				return innerOf(el)
			}
			return Elem{}
		}
		if root, path := fieldPath(arr); root != nil {
			if b := fs.lookupBinding(root.Name); b != nil {
				a, _ := fs.typeAt(b.ty, path).(TyArr)
				return a.Elem
			}
		}
		return Elem{}
	}
	walkExpr(e, func(x syntax.Expr) {
		ie, ok := x.(*syntax.IndexE)
		if !ok || under[x] {
			return
		}
		if w := fixedElem(elem(ie.Arr)); w != "" {
			i := conv(ie.Idx, fs.look, nil)
			n := conv(&syntax.CallE{Node: ie.Node, Name: "len", Args: []syntax.Expr{ie.Arr}}, fs.look, nil)
			out = append(out, static.Implies(static.And(static.Bin("<=", static.Int(0), i), static.Bin("<", i, n)), fixedRange(w, conv(ie, fs.look, nil))))
		}
	})
	return out
}

// ownsDisjoint proves that two iterations never own the same cell: for
// iv (assumed in range) and a later jv < hi, every two parts of one
// array, also the same clause's, have no cell in common.
func (fs *fstate) ownsDisjoint(parts []*ownedPart, iv *static.Var, hi static.Term) {
	jv := fs.fresh("other "+iv.Display, static.SInt)
	mark := len(fs.hyps)
	fs.assume(static.And(static.Bin("<", iv, jv), static.Bin("<", jv, hi)))
	for _, p := range parts {
		for _, f := range p.at(iv, jv).facts {
			fs.assume(f)
		}
	}
	apart := func(a, b *ownedPart) static.Term {
		if a.hi == nil && b.hi == nil {
			return static.Bin("distinct", a.lo, b.lo)
		}
		return static.Or(static.Bin("<=", a.end(), b.lo), static.Bin("<=", b.end(), a.lo))
	}
	for i, p := range parts {
		for j, q := range parts[i:] {
			if !p.sameArray(q) {
				continue
			}
			pj, qj := p.at(iv, jv), q.at(iv, jv)
			clause := fmt.Sprintf("'%s'", p.text())
			if j > 0 {
				clause += fmt.Sprintf(" and '%s'", q.text())
			}
			msg := "two iterations may own the same cell: " + clause
			note := fmt.Sprintf("iterations '%s' and 'other %s' run at the same time, so what they own must not overlap", iv.Display, iv.Display)
			if j == 0 {
				// In order is what most loops have, and it is easier to
				// prove (and more useful after the loop) than apart.
				if p.ordered = fs.c.solver.Try(fs.vars, fs.hyps, static.Bin("<=", p.end(), pj.lo)); p.ordered {
					continue
				}
				fs.prove(apart(p, pj), p.src.Info().Pos, msg, note)
				continue
			}
			fs.prove(static.And(apart(p, qj), apart(q, pj)), q.src.Info().Pos, msg, note)
		}
	}
	fs.hyps = fs.hyps[:mark]
}

// coversAll reports whether a clause for p's array, all in order, starts
// at its first cell and ends after its last one. The fact that the cells
// outside are unchanged would then say nothing and only cost the solver.
func (fs *fstate) coversAll(parts []*ownedPart, p *ownedPart, iv *static.Var, lo, hi static.Term) bool {
	var n static.Term
	switch t := p.b.ty.(type) {
	case TyArr:
		n = t.Len
	case TyRec:
		n = fs.c.slotLen(fs.c.recs.at(t.Name), t.Idx, strings.Split(p.path, "."))
	}
	if n == nil {
		return false
	}
	// Only a wish: facts with quantifiers could keep the solver busy for
	// seconds before it says no.
	hyps := []static.Term{static.Bin("<", lo, hi)}
	for _, h := range fs.hyps {
		if !static.HasQuant(h) {
			hyps = append(hyps, h)
		}
	}
	for _, q := range parts {
		if q.sameArray(p) && fs.valid(hyps, static.And(static.Bin("<=", q.at(iv, lo).lo, static.Int(0)),
			static.Bin(">=", q.at(iv, static.Bin("-", hi, static.Int(1))).end(), n))) {
			return true
		}
	}
	return false
}

// seenPart reports whether one of parts is of p's array.
func seenPart(parts []*ownedPart, p *ownedPart) bool {
	for _, q := range parts {
		if q.sameArray(p) {
			return true
		}
	}
	return false
}

// partData is the contents of p's array in a value of type t of its
// root, nil when they are not tracked.
func (fs *fstate) partData(t Ty, p *ownedPart) static.Term {
	switch t := t.(type) {
	case TyArr:
		return t.Data
	case TyRec:
		if j, ok := fs.c.recs.at(t.Name).Slots[p.path]; ok {
			return t.Idx[j]
		}
	}
	return nil
}

// havocPart forgets the contents of p's array. Its length stays, and so
// do the lengths of its rows unless the body replaces some, and the fields
// of its structs that the body does not write (sw).
func (fs *fstate) havocPart(p *ownedPart, sw *slotWrites) {
	switch t := p.b.ty.(type) {
	case TyArr:
		if t.Data == nil || isRow(t.Elem) && !p.resized && !t.Data.Sort().Is2D() {
			return
		}
		v := fs.fresh(p.b.name, t.Data.Sort())
		fs.c.markElems(v, t.Elem)
		if v.S.Is2D() && !p.resized {
			fs.assume(keepLens(v, t.Data, t.Len))
		} else if v.S.IsStructArray() {
			fs.keepPaths(v, t.Data, t.Len, sw.paths[p.b.name], "")
		}
		t.Data = v
		p.b.ty = t
	case TyRec:
		def := fs.c.recs.at(t.Name)
		j, ok := def.Slots[p.path]
		if !ok || !p.resized && isRow(fs.partElem(t, p)) && !t.Idx[j].Sort().Is2D() {
			return
		}
		v := fs.fresh(p.b.name+"."+p.path, t.Idx[j].Sort())
		v.Names = def.Params[j].Names
		if n := fs.c.slotLen(def, t.Idx, strings.Split(p.path, ".")); v.S.Is2D() && !p.resized {
			fs.assume(keepLens(v, t.Idx[j], n))
		} else if v.S.IsStructArray() {
			fs.keepPaths(v, t.Idx[j], n, sw.paths[p.b.name], p.path)
		}
		idx := append([]static.Term(nil), t.Idx...)
		idx[j] = v
		p.b.ty = TyRec{t.Name, idx, t.Copy}
	}
}

// partElem is the element of the array at p's path in a record.
func (fs *fstate) partElem(r TyRec, p *ownedPart) Elem {
	a, _ := fs.typeAt(r, strings.Split(p.path, ".")).(TyArr)
	return a.Elem
}

// typeAt is the type of the field at path in a value of type t (nil if
// there is none).
func (fs *fstate) typeAt(t Ty, path []string) Ty {
	for _, f := range path {
		rec, ok := t.(TyRec)
		if !ok {
			return nil
		}
		fd, ok := fs.c.recs.at(rec.Name).field(f)
		if !ok {
			return nil
		}
		t = fd.Ty
	}
	return t
}

// assumeSame assumes that two contents agree at every k in region.
func (fs *fstate) assumeSame(now, before static.Term, region func(k static.Term) static.Term) {
	k := &static.Var{ID: boundID(), Display: "k", S: static.SInt}
	fs.assume(&static.Quant{All: true, Vars: []*static.Var{k},
		Body: static.Implies(region(k), static.Eq(static.Select(now, k), static.Select(before, k)))})
}

// ---- what the body may touch ----

func (par *parCtx) owned(b *binding) bool {
	for _, p := range par.parts {
		if p.b == b {
			return true
		}
	}
	return false
}

// partsOf are the parts of the array at path in b.
func (par *parCtx) partsOf(b *binding, path string) []*ownedPart {
	var out []*ownedPart
	for _, p := range par.parts {
		if p.b == b && p.path == path {
			out = append(out, p)
		}
	}
	return out
}

// parUse is called for every mention of a variable that runs: it
// records what the loop's C function captures, and rejects an owned
// array used as a whole.
func (fs *fstate) parUse(e *syntax.VarE, b *binding) {
	if !fs.running() || !fs.par.outer[b] || fs.reduceUse(e, b) {
		return
	}
	fs.parCapture(b)
	if fs.par.owned(b) && !fs.par.ok[e] {
		throw(fs.wholeUse(e, b, e.Pos))
	}
}

func (fs *fstate) parCapture(b *binding) {
	if !fs.running() || !fs.par.outer[b] || fs.par.caps[b] || fs.par.reds[b] != nil || b.ghost || hasErr(b.ty) {
		return
	}
	fs.par.caps[b] = true
	fs.par.s.Par.Captures = append(fs.par.s.Par.Captures, syntax.Capture{Name: b.name, RT: rtOf(b.ty)})
}

func (fs *fstate) wholeUse(e syntax.Expr, b *binding, pos diag.Pos) *diag.Error {
	var p *ownedPart
	for _, q := range fs.par.parts {
		if q.b == b && p == nil {
			p = q
		}
	}
	return diag.Errorf(pos, "'%s' cannot be used as a whole here: other iterations are writing their parts of '%s'", describe(e), describe(p.arr)).
		Note("an iteration may read and write only what '%s' gives it, and take len(%s)", p.text(), describe(p.arr)).
		Note("to read more, write the results into a second array")
}

// parField is parUse for a field path: a record whose array is owned
// may be read through its other fields.
func (fs *fstate) parField(e *syntax.FieldE) {
	if !fs.running() || fs.par.ok[e] {
		return
	}
	root, parts := fieldPath(e)
	if root == nil {
		return // through an element: index checks it
	}
	b := fs.lookupBinding(root.Name)
	if b == nil || !fs.par.owned(b) {
		return
	}
	path := strings.Join(parts, ".")
	for _, p := range fs.par.parts {
		if p.b == b && (p.path == path || strings.HasPrefix(p.path, path+".")) {
			throw(fs.wholeUse(e, b, e.Pos))
		}
	}
	fs.par.leads(e)
}

// leads marks the mentions that make up the place e as fine.
func (par *parCtx) leads(e syntax.Expr) {
	for {
		par.ok[e] = true
		f, ok := e.(*syntax.FieldE)
		if !ok {
			return
		}
		e = f.X
	}
}

// parPlace is called before the array arr is looked up to reach one of
// its elements (or its length). It returns the parts the iteration owns
// of it: none if the array is not owned.
func (fs *fstate) parPlace(arr syntax.Expr) []*ownedPart {
	if !fs.running() {
		return nil
	}
	root, path := fieldPath(arr)
	if root == nil {
		return nil // an element of an element: the outer one is checked
	}
	b := fs.lookupBinding(root.Name)
	if b == nil {
		return nil
	}
	parts := fs.par.partsOf(b, strings.Join(path, "."))
	if len(parts) > 0 {
		fs.par.leads(arr)
	}
	return parts
}

// inRegion proves that index i of an owned array is in one of the
// iteration's own parts.
func (fs *fstate) inRegion(parts []*ownedPart, i static.Term, pos diag.Pos) {
	if len(parts) == 0 {
		return
	}
	var in []static.Term
	for _, p := range parts {
		if p.hi == nil {
			in = append(in, static.Eq(i, p.lo))
		} else {
			in = append(in, static.And(static.Bin("<=", p.lo, i), static.Bin("<", i, p.hi)))
		}
	}
	arr := describe(parts[0].arr)
	fs.prove(static.Or(in...), pos, fmt.Sprintf("this element of '%s' may belong to another iteration", arr),
		fmt.Sprintf("this loop says %s, and an iteration may neither read nor write outside of that", ownsText(parts)),
		"to read other elements, write the results into a second array")
}

// ownsText names the parts as the loop's clauses write them.
func ownsText(parts []*ownedPart) string {
	var texts []string
	for _, p := range parts {
		texts = append(texts, "'"+p.text()+"'")
	}
	return strings.Join(texts, " and ")
}

// parWrite rejects a write in place (an element, a field, a '&' argument
// that the callee may write) unless it goes into an owned array; that it
// stays in the iteration's part is proved where the element is reached.
func (fs *fstate) parWrite(place syntax.Expr, pos diag.Pos) {
	if !fs.running() {
		return
	}
	arr := place // the array reached first from the root, or the place
	for e := place; e != nil; {
		switch x := e.(type) {
		case *syntax.IndexE:
			arr, e = x.Arr, x.Arr
		case *syntax.SliceE: // a view: part of x.Arr
			if arr == e {
				arr = x.Arr
			}
			e = x.Arr
		case *syntax.FieldE:
			e = x.X
		default:
			e = nil
		}
	}
	root, path := fieldPath(arr)
	if root == nil {
		return
	}
	b := fs.lookupBinding(root.Name)
	if b == nil || !fs.par.outer[b] || len(fs.par.partsOf(b, strings.Join(path, "."))) > 0 {
		return
	}
	if _, isArr := fs.typeAt(b.ty, path).(TyArr); isArr {
		throw(diag.Errorf(pos, "'%s' is shared by the iterations of a parallel loop, so none may change it", describe(arr)).
			Note("give each iteration its part: 'owns %s[%s]'", describe(arr), fs.par.s.Var))
	}
	throw(diag.Errorf(pos, "'%s' is shared by the iterations of a parallel loop, so none may change it", describe(arr)).
		Note("write into an array, one element per iteration, and combine them after the loop"))
}

// parAssign rejects an assignment to a variable around the loop.
func (fs *fstate) parAssign(b *binding, pos diag.Pos) {
	if fs.par == nil || !fs.par.outer[b] || b.counter || !b.mutable {
		return // what cannot be assigned at all has its own error
	}
	throw(diag.Errorf(pos, "'%s' is shared by the iterations of a parallel loop, so none may change it", b.name).
		Note("for a sum, a count, a minimum or a maximum, name it in the loop: 'reduce %s with +' (or min, max, ...)", b.name))
}

// oldSym is what 'old(a)' means in a parallel loop: a as it was when
// the loop started.
func (fs *fstate) oldSym(name string) (sym, bool) {
	b := fs.lookupBinding(name)
	if b == nil || !fs.par.outer[b] {
		return sym{}, false
	}
	switch t := fs.par.pre[b].(type) {
	case TyArr:
		rows, grid := gridSym(t.Elem, t.Data, inInstanceOf(fs.sig.Decl))
		return sym{arrLen: t.Len, arrData: t.Data, opaque: t.Data == nil, rows: rows, grid: grid}, true
	case TyRec:
		return fs.c.recParamSym(t), true
	}
	return sym{}, false
}

// ---- types ----

// slotInvariant names the first record type on the path from a record
// of type rec to an array whose invariant mentions the array's contents
// ("" if none does).
func (c *checker) slotInvariant(rec string, path []string) string {
	for i := range path {
		def := c.recs.at(rec)
		if j, ok := def.Slots[strings.Join(path[i:], ".")]; ok {
			for _, inv := range def.Inv {
				vs := map[string]*static.Var{}
				static.FreeVars(inv, vs)
				if vs[def.Params[j].ID] != nil {
					return def.Decl.Name
				}
			}
		}
		fd, ok := def.field(path[i])
		if !ok {
			return ""
		}
		rec = recName(fd.Ty)
	}
	return ""
}

// holdsResource reports whether a value of type t may hold, at any
// depth, something whose drop does more than free memory, or that other
// threads reach too.
func (c *checker) holdsResource(t Ty, seen map[string]bool) bool {
	switch t := t.(type) {
	case TyFile, TyHandle, TyChan:
		return true
	case TyFn:
		return t.lin()
	case TyArr:
		return c.elemHoldsResource(t.Elem, seen)
	case TyTup:
		for _, e := range t.Elems {
			if c.holdsResource(e, seen) {
				return true
			}
		}
	case TyRec:
		return c.namedHoldsResource(t.Name, seen)
	case TyEnum:
		return c.namedHoldsResource(t.Name, seen)
	}
	return false
}

func (c *checker) elemHoldsResource(e Elem, seen map[string]bool) bool {
	switch e.Kind {
	case syntax.RInt, syntax.RBool, syntax.RStr, syntax.RFloat, syntax.RF32, syntax.RU64, syntax.RI128, syntax.RByte:
		return false
	case syntax.RFn:
		return syntax.FnKeyKind(e.Name) != ""
	case syntax.REnum, syntax.RRec:
		return c.namedHoldsResource(e.Name, seen)
	case syntax.RArr:
		return e != textItem && c.elemHoldsResource(innerOf(e), seen)
	}
	return true
}

func (c *checker) namedHoldsResource(name string, seen map[string]bool) bool {
	if syntax.IsDyn(name) {
		return true
	}
	if seen[name] {
		return false
	}
	seen[name] = true
	if r, ok := c.recs.get(name); ok {
		for _, f := range r.Fields {
			if c.holdsResource(f.Ty, seen) {
				return true
			}
		}
		return false
	}
	def, ok := c.enums.get(name)
	if !ok {
		return false
	}
	if def.Dyn != "" {
		return true
	}
	for _, v := range def.Variants {
		for _, f := range v.Fields {
			if c.holdsResource(f.Ty, seen) {
				return true
			}
		}
	}
	return false
}
