package check

import (
	"strconv"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// 'for x in a' and 'for i, x in a' walk an array. Before anything is
// checked, desugarFors rewrites them into the counted loop
//
//	for i in 0..len(a) [rev] [step k] invariant I { let x = a[i]; body }
//
// where i is the user's index or a hidden one named 'index of x' (no
// program can write that name). So x is an immutable copy of the element
// read at the start of each iteration: for int and bool arrays the read
// gives the fact x == a[i] from the contents, and writes into a in the
// body are sound (x was read before them). len(a) is evaluated once;
// forIn (at check time) makes sure the body never gives a a new array,
// so it is still the length of a in every iteration.

// desugarFors rewrites the array loops of d (see above). It runs once
// per declaration, before '?' is desugared; a loop already rewritten has
// Lo set.
func desugarFors(d *syntax.FnDecl) {
	walkExpr(d.Body, func(x syntax.Expr) {
		b, ok := x.(*syntax.BlockE)
		if !ok {
			return
		}
		for _, s := range b.Stmts {
			f, ok := s.(*syntax.ForS)
			if !ok || f.Iter == nil || f.Lo != nil {
				continue
			}
			pos := f.Iter.Info().Pos
			if f.Var == "" {
				f.Var, f.VarPos = "index of "+f.Elem, f.ElemPos
			}
			f.Lo = &syntax.IntE{Node: syntax.Node{Pos: pos}, Val: 0}
			f.Hi = &syntax.CallE{Node: syntax.Node{Pos: pos}, Name: "len", Args: []syntax.Expr{syntax.CloneExpr(f.Iter)}}
			read := &syntax.IndexE{Node: syntax.Node{Pos: f.ElemPos}, Arr: syntax.CloneExpr(f.Iter),
				Idx: &syntax.VarE{Node: syntax.Node{Pos: f.ElemPos}, Name: f.Var}}
			let := &syntax.LetS{Pos: f.ElemPos, Name: f.Elem, Val: read}
			f.Body.Stmts = append([]syntax.Stmt{let}, f.Body.Stmts...)
		}
	})
}

// forIn checks the array of 'for x in a' before the loop: it must be a
// place (a variable or a field path), an array whose elements can be
// copied, and the body may not give it a new array. A list (a linear
// enum) goes to forList instead, which checks the whole loop; forIn
// then reports true.
func (fs *fstate) forIn(s *syntax.ForS) bool {
	what := "for " + s.Elem + " in ..."
	if s.Cursor != "" {
		fs.forList(s) // already rewritten (a body checked again)
		return true
	}
	if root := rootVar(s.Iter); root == nil || !placeExpr(s.Iter) {
		throw(diag.Errorf(s.Iter.Info().Pos, "'%s' walks an array, a list or an iterator named by a variable or a field, not a computed value", what).
			Note("bind it first and free it after the loop: 'let a = ...; for %s in a { ... } free(a);'", s.Elem))
	}
	var t Ty
	if v, ok := s.Iter.(*syntax.VarE); ok {
		if b := fs.lookupBinding(v.Name); b != nil {
			if _, arr := b.ty.(TyArr); !arr {
				t = b.ty // not an array: a list, or an error below
			}
		}
	}
	if t == nil {
		t = fs.borrowAny(syntax.CloneExpr(s.Iter))
	}
	if tr := fs.c.iterTrait(t); tr != "" {
		fs.forIter(s, tr)
		return false // now a range loop
	}
	if et, ok := t.(TyEnum); ok && et.Lin {
		fs.forList(s)
		return true
	}
	a, ok := t.(TyArr)
	if !ok {
		if _, poisoned := t.(TyErr); poisoned {
			return false
		}
		throw(diag.Errorf(s.Iter.Info().Pos, "'%s' walks an array, a text, a list or an iterator, but this is %s", what, shape(t)).
			Note("for a range of numbers write 'for i in lo..hi'").
			Note("an iterator is a value whose type has an 'impl Iter' (import \"std/iter\")"))
	}
	if fs.c.linElem(a.Elem) {
		hint := "match a[i] { ... }"
		if a.Elem.Kind != syntax.REnum {
			hint = "... a[i].f ..."
		}
		throw(fs.c.archElem(diag.Errorf(s.Iter.Info().Pos, "'%s' cannot copy the elements of this array: they are linear (%s)", what, elemName(a.Elem)).
			Note("walk the indices and borrow each element in place: 'for i in 0..len(a) { %s }'", hint), TyEnum{Name: a.Elem.Name}))
	}
	re := map[string]bool{}
	reassignedIn(s.Body, re)
	if root := rootVar(s.Iter); re[root.Name] {
		throw(diag.Errorf(s.Iter.Info().Pos, "'%s' cannot be given a new array inside a loop over it", root.Name).
			Note("the loop reads len(%s) once; walk the indices with a 'while' loop instead", root.Name))
	}
	return false
}

// 'for x in l' and 'for i, x in l' also walk a list: a linear enum of
// list shape, one variant without fields and one with exactly two, the
// element and the rest of the list (of the enum's own type):
//
//	enum list(n: nat) { Nil where n == 0, Cons(head: int, tail: list(m)) where n == m + 1 }
//
// Whether the iterated value is a list is known only from its type, so
// the rewrite happens here, at check time, rather than in desugarFors
// (whose array read 'let x = l[i];' is taken out again). The loop is
// checked as
//
//	cursor = l;  // borrowed for the loop: l is not moved
//	for i in 0.. invariant I {
//	  match cursor { Nil => { break; } Cons(x, t) => { cursor = t; body } }
//	}
//
// with a hidden borrowing cursor ('x?rest') and tail ('x?tail'); cgen
// emits the same (ForS.Cursor). The cursor steps before the body, so a
// 'continue' needs nothing more; i counts the elements before x and is
// stepped by the loop, like the counter of a range. x binds like a field
// of a borrowed 'match': a copy of a scalar head, a read-only borrow of
// a linear one.
//
// When the enum has a length index (Nil where n == 0, Cons where n is
// the tail's n plus 1; listLength), the loop head knows
// 'i + cursor.n == n0' and 'cursor.n >= 0' (n0 is l's length at the
// start). Both hold of every list value by induction over it, and they
// give the body 'i < n0' and the exit 'i == n0', so the loop is total
// with no 'decreases'. Without a length index the loop is partial (like
// a 'while' without 'decreases'), which a lemma does not allow.
//
// l stays borrowed: the body may not use it up (loopLinear) or give it
// a new value (reassignedIn). When l is owned (or borrowed only for a
// part of the function), the cursor and every binding taken from it
// carry binding.loan = l's root: they may not flow into a borrowing
// 'var' declared outside the loop, which could outlive l.
func (fs *fstate) forList(s *syntax.ForS) {
	what := "for " + s.Elem + " in ..."
	if s.Par != nil {
		throw(diag.Errorf(s.Iter.Info().Pos, "a parallel loop cannot walk a list: an element is reached only through the ones before it").
			Note("copy the elements into an array first"))
	}
	if s.Rev || s.Step != nil {
		throw(diag.Errorf(s.Iter.Info().Pos, "'%s' walks a list from its first element: 'rev' and 'step' are for ranges and arrays", what).
			Note("reverse the list first, or walk it with a 'while' loop"))
	}
	first := s.Cursor == ""
	if first {
		re := map[string]bool{}
		reassignedIn(s.Body, re)
		if root := rootVar(s.Iter); re[root.Name] {
			throw(diag.Errorf(s.Iter.Info().Pos, "'%s' cannot be given a new value inside a loop over it", root.Name).
				Note("the loop walks the list '%s' held when it started; use a 'while' loop with a 'var' to step through another one", root.Name))
		}
	}
	t := fs.borrowAny(s.Iter) // the place itself: it gets its runtime type
	if _, poisoned := t.(TyErr); poisoned {
		return
	}
	cur, ok := t.(TyEnum)
	if !ok || !cur.Lin {
		errf(s.Iter.Info().Pos, "'%s' walks an array, a text or a list, but this is %s", what, shape(t))
	}
	def := fs.c.enums.at(cur.Name)
	nilV, consV, elem, tail := listShape(def)
	if nilV == nil {
		throw(diag.Errorf(s.Iter.Info().Pos, "'%s' walks a list, but %s is not shaped like one", what, def.Name).
			Note("a list enum has one variant without fields and one with exactly two: the element and the rest, of type %s (like 'Cons(head: int, tail: %s)')", def.Name, def.Name).
			Note("walk other enums with a 'var' and 'match' (docs/language/loops.md)"))
	}
	root := fs.lookupBinding(rootVar(s.Iter).Name)
	cursorName, tailName := s.Elem+"?rest", s.Elem+"?tail"
	if first {
		// Take out desugarFors' array read and wrap the body.
		body := s.Body
		if len(body.Stmts) > 0 {
			if l, ok := body.Stmts[0].(*syntax.LetS); ok && l.Name == s.Elem {
				if _, read := l.Val.(*syntax.IndexE); read {
					body = &syntax.BlockE{Node: body.Node, Stmts: body.Stmts[1:], Result: body.Result}
				}
			}
		}
		pos := s.ElemPos
		binds := []string{"_", "_"}
		binds[elem], binds[tail] = s.Elem, tailName
		cons := &syntax.MatchArm{Pos: pos, Variant: consV.Name, Binds: binds, BindPos: []diag.Pos{pos, pos},
			Body: &syntax.BlockE{Node: syntax.Node{Pos: body.Pos}, Stmts: []syntax.Stmt{
				&syntax.AssignS{Pos: pos, Name: cursorName, Val: &syntax.VarE{Node: syntax.Node{Pos: pos}, Name: tailName}},
				&syntax.ExprS{Pos: body.Pos, X: body},
			}}}
		empty := &syntax.MatchArm{Pos: pos, Variant: nilV.Name,
			Body: &syntax.BlockE{Node: syntax.Node{Pos: pos}, Stmts: []syntax.Stmt{&syntax.BreakS{Pos: pos}}}}
		m := &syntax.MatchE{Node: syntax.Node{Pos: pos}, Scrut: &syntax.VarE{Node: syntax.Node{Pos: pos}, Name: cursorName},
			Arms: []*syntax.MatchArm{empty, cons}}
		s.Body = &syntax.BlockE{Node: syntax.Node{Pos: body.Pos}, Result: m}
		s.Cursor = cursorName
	}
	if prev := fs.lookupOwn(s.Var); prev != nil && fs.mustUse(prev) {
		fs.report(diag.Errorf(s.VarPos, "this 'for' shadows '%s' while it is still live", s.Var).
			Note("the previous '%s' (%s) would leak; use it up first or pick another name", s.Var, shape(prev.ty)))
		fs.setLenient(prev)
	}
	j := fs.listLength(def, nilV, consV, tail)
	if j < 0 && fs.ghost {
		errf(s.Pos, "a loop in a lemma must terminate, but %s has no length index", def.Name)
	}
	outer := fs.scope
	defer func() { fs.scope = outer }()
	c := fs.bind(cursorName, cur, true, s.ElemPos)
	c.mutable, c.lent = true, true
	if root != nil && root.borrowed && root.lent {
		c.loan = root.loan // lent for the call (nil), or for an outer loop
	} else {
		c.loan = root // owned here: only while this loop runs
	}
	var n0 static.Term
	if j >= 0 {
		n0 = cur.Idx[j]
	}
	zero := static.Int(0)
	rb := forBounds{
		start: zero,
		by:    1,
		head: func(iv static.Term) static.Term {
			f := static.Bin("<=", zero, iv)
			if ct, ok := c.ty.(TyEnum); ok && j >= 0 {
				f = static.And(f, static.Bin(">=", ct.Idx[j], zero), static.Eq(static.Bin("+", iv, ct.Idx[j]), n0))
			}
			return f
		},
		cond:      func(static.Term) static.Term { return static.Bool(true) },
		next:      func(iv static.Term) static.Term { return static.Bin("+", iv, static.Int(1)) },
		startNote: "when the loop starts '" + s.Var + "' is 0 (no element walked yet)",
		step:      "one larger",
	}
	b := fs.bind(s.Var, TyInt{Idx: zero}, false, s.VarPos)
	b.counter = true
	if hiddenIndex(s.Var) {
		rb.startNote = "when the loop starts no element has been walked yet"
	}
	fs.loopStmt(s.Pos, nil, nil, s.Invs, nil, s.Body, &forCtr{b: b, forBounds: rb})
	// The body is a statement of the checker's 'match' arm: say here
	// what loopStmt says of other loop bodies.
	arm := s.Body.Result.(*syntax.MatchE).Arms[1].Body.(*syntax.BlockE)
	if user := arm.Stmts[1].(*syntax.ExprS).X; user.Info().RT != nil && user.Info().RT.Kind != syntax.RUnit {
		errf(user.Info().Pos, "a loop body must produce unit, but this one produces a value")
	}
}

// 'for x in it' and 'for i, x in it' also walk an iterator: a value
// whose type has an impl of a trait named Iter with the methods
// 'left(it: &Self) -> nat' (at most this many more items) and
// 'next(it: &Self) -> option[Self.Item]' (std/iter.tgn's, or one of the
// same shape). Like a list, this is known only from the type, so the
// rewrite happens here, into the counted loop
//
//	for i in 0..left(it) invariant I {
//	  match next(it) { Some(x) => body, None => { break; } }
//	}
//
// which then is checked (and compiled) as any range loop: it terminates
// with no 'decreases', i < left(it) at the start holds in the body,
// and an impl whose 'left' is too small only stops the loop early. x
// is owned by the body, as a 'match' on next's result binds it: a
// linear item must be used up there. it stays borrowed: the body may
// not use it up (loopLinear) or give it a new value; it may call next
// on it itself (the loop then sees None sooner and stops).
//
// Dispatch is by the type of the walked value: arrays and texts walk
// their indices, a type with an Iter impl is an iterator, and other
// linear enums of list shape are lists.

// iterTrait is the trait that makes values of type t iterators: a
// trait named Iter (also through 'as') with 'left' and 'next', that t
// implements; "" if none.
func (c *checker) iterTrait(t Ty) string {
	if _, arr := t.(TyArr); arr {
		return ""
	}
	ta, ok := typeArg(t)
	if !ok {
		return ""
	}
	for _, name := range c.traitNames() {
		if bareMethod(name) != "Iter" {
			continue
		}
		def := c.traits[name]
		if def.methods[c.qualifiedMethod(name, "left")] == nil || def.methods[c.qualifiedMethod(name, "next")] == nil {
			continue
		}
		if ok, _ := c.satisfiesTrait(ta, name); ok {
			return name
		}
	}
	return ""
}

// forIter rewrites 'for x in it' over an iterator of trait tr into the
// counted loop above (once: Iter is nil afterwards).
func (fs *fstate) forIter(s *syntax.ForS, tr string) {
	what := "for " + s.Elem + " in ..."
	pos := s.Iter.Info().Pos
	if s.Par != nil {
		throw(diag.Errorf(pos, "a parallel loop cannot walk an iterator: each item comes from the one call to 'next' before it").
			Note("collect the items into an array first (iter_collect in std/iter.tgn)"))
	}
	if s.Rev || s.Step != nil {
		throw(diag.Errorf(pos, "'%s' walks an iterator from its next item: 'rev' and 'step' are for ranges and arrays", what).
			Note("collect the items into an array first, or skip items in the body"))
	}
	re := map[string]bool{}
	reassignedIn(s.Body, re)
	if root := rootVar(s.Iter); re[root.Name] {
		throw(diag.Errorf(pos, "'%s' cannot be given a new value inside a loop over it", root.Name).
			Note("the loop calls 'next' on the iterator '%s' held when it started; use a 'while' loop to step through another one", root.Name))
	}
	body := s.Body
	if len(body.Stmts) > 0 { // take out desugarFors' array read
		if l, ok := body.Stmts[0].(*syntax.LetS); ok && l.Name == s.Elem {
			if _, read := l.Val.(*syntax.IndexE); read {
				body = &syntax.BlockE{Node: body.Node, Stmts: body.Stmts[1:], Result: body.Result}
			}
		}
	}
	call := func(m string) *syntax.CallE {
		return &syntax.CallE{Node: syntax.Node{Pos: pos}, Name: fs.c.qualifiedMethod(tr, m), Args: []syntax.Expr{syntax.CloneExpr(s.Iter)}}
	}
	at := s.ElemPos
	some := &syntax.MatchArm{Pos: at, Variant: "Some", Binds: []string{s.Elem}, BindPos: []diag.Pos{at}, Body: body}
	none := &syntax.MatchArm{Pos: at, Variant: "None",
		Body: &syntax.BlockE{Node: syntax.Node{Pos: at}, Stmts: []syntax.Stmt{&syntax.BreakS{Pos: at}}}}
	s.Hi = call("left")
	s.Body = &syntax.BlockE{Node: syntax.Node{Pos: body.Pos}, Result: &syntax.MatchE{Node: syntax.Node{Pos: at}, Scrut: call("next"), Arms: []*syntax.MatchArm{some, none}}}
	s.Iter = nil
}

// hiddenIndex reports whether name is the hidden counter of 'for x in a'.
func hiddenIndex(name string) bool { return strings.HasPrefix(name, "index of ") }

// listShape finds the variants of a list-shaped enum: one without
// fields, one with exactly two fields of which one (tail) has the enum's
// own type and the other (elem) does not. nilV is nil for other enums.
func listShape(def *EnumDef) (nilV, consV *VariantDef, elem, tail int) {
	if len(def.Variants) != 2 {
		return nil, nil, 0, 0
	}
	for _, v := range def.Variants {
		switch len(v.Fields) {
		case 0:
			nilV = v
		case 2:
			consV = v
		}
	}
	if nilV == nil || consV == nil {
		return nil, nil, 0, 0
	}
	self := func(f FieldDef) bool {
		t, ok := f.Ty.(TyEnum)
		return ok && t.Name == def.Name
	}
	switch {
	case self(consV.Fields[1]) && !self(consV.Fields[0]):
		return nilV, consV, 0, 1
	case self(consV.Fields[0]) && !self(consV.Fields[1]):
		return nilV, consV, 1, 0
	}
	return nil, nil, 0, 0
}

// listLength is the position of a list enum's length index, or -1: a
// declared int index n with 'Nil ==> n == 0' and 'Cons ==> n == the
// tail's n + 1' (from the variants' 'where's and payload types).
func (fs *fstate) listLength(def *EnumDef, nilV, consV *VariantDef, tail int) int {
	if def.Tagged {
		return -1
	}
	tt, ok := consV.Fields[tail].Ty.(TyEnum)
	if !ok {
		return -1
	}
	for j := 0; j < len(def.Params)-def.Extra && j < len(tt.Idx); j++ {
		if def.Params[j].S != static.SInt || def.Params[j].Names != nil {
			continue // a bool or an enum-sorted index
		}
		idx := make([]static.Term, len(def.Params))
		for k, p := range def.Params {
			idx[k] = fs.fresh(p.Display, p.S)
		}
		var hyps []static.Term
		for _, h := range def.Inv {
			hyps = append(hyps, static.Subst(h, def.inst(idx)))
		}
		empty := append(hyps[:len(hyps):len(hyps)], fs.variantFacts(nilV, def.inst(idx)))
		if !fs.valid(empty, static.Eq(idx[j], static.Int(0))) {
			continue
		}
		m := def.inst(idx)
		for _, l := range consV.Locals {
			m[l.ID] = fs.fresh(l.Display, l.S)
		}
		next := static.Bin("+", static.Subst(tt.Idx[j], m), static.Int(1))
		if fs.valid(append(hyps, fs.variantFacts(consV, m)), static.Eq(idx[j], next)) {
			return j
		}
	}
	return -1
}

// valid asks the solver whether hyps imply goal (without the path
// facts; nothing is reported).
func (fs *fstate) valid(hyps []static.Term, goal static.Term) bool {
	r, _, err := fs.c.solver.Check(fs.vars, hyps, goal)
	return err == nil && r == static.Valid
}

// placeExpr reports whether e is a variable or a field path of one.
func placeExpr(e syntax.Expr) bool {
	for {
		switch x := e.(type) {
		case *syntax.VarE:
			return true
		case *syntax.FieldE:
			e = x.X
		default:
			return false
		}
	}
}

// forBounds is the counter of a 'for' loop, from its range: where it
// starts, the fact that holds at every loop head, the condition of
// another iteration, the next value and what a note calls the step.
type forBounds struct {
	start           static.Term
	by              int64 // the step, negative with rev (0: not a constant)
	head            func(iv static.Term) static.Term
	cond            func(iv static.Term) static.Term
	next            func(iv static.Term) static.Term
	startNote, step string
	exact           func(iv static.Term) static.Term // the counter after a normal exit, when known exactly (nil: !cond)
}

// rangeBounds builds the counter's facts for lo..hi, with rev and a step
// k > 0 (k1: its value when it is a literal, else 0):
//
//	forward:  i = lo, lo + k, ... while i < hi;
//	          head: lo <= i && (i == lo || i < hi + k)
//	reverse:  i = hi - 1, hi - 1 - k, ... while i >= lo;
//	          head: i <= hi - 1 && (i == hi - 1 || i > lo - 1 - k)
//
// plus, for a literal k > 1, that i is a multiple of k away from where
// it started. For k == 1 forward this is lo <= i <= max(lo, hi), and a
// normal exit leaves i == max(lo, hi).
func rangeBounds(name string, lo, hi, k static.Term, k1 int64, rev bool) forBounds {
	one := static.Int(1)
	if !rev && k1 == 1 {
		top := static.Ite(static.Bin("<=", lo, hi), hi, lo)
		return forBounds{
			start: lo,
			by:    1,
			head: func(iv static.Term) static.Term {
				return static.And(static.Bin("<=", lo, iv), static.Bin("<=", iv, top))
			},
			cond:      func(iv static.Term) static.Term { return static.Bin("<", iv, hi) },
			next:      func(iv static.Term) static.Term { return static.Bin("+", iv, one) },
			startNote: "when the loop starts '" + name + "' is the lower bound, " + lo.String(),
			step:      "one larger",
			exact:     func(iv static.Term) static.Term { return static.Eq(iv, top) },
		}
	}
	congruent := func(dist static.Term) static.Term {
		if k1 > 1 {
			return static.Eq(static.Bin("%", dist, k), static.Int(0))
		}
		return static.Bool(true)
	}
	if !rev {
		return forBounds{
			start: lo,
			by:    k1,
			head: func(iv static.Term) static.Term {
				return static.And(static.Bin("<=", lo, iv),
					static.Or(static.Eq(iv, lo), static.Bin("<", iv, static.Bin("+", hi, k))),
					congruent(static.Bin("-", iv, lo)))
			},
			cond:      func(iv static.Term) static.Term { return static.Bin("<", iv, hi) },
			next:      func(iv static.Term) static.Term { return static.Bin("+", iv, k) },
			startNote: "when the loop starts '" + name + "' is the lower bound, " + lo.String(),
			step:      "larger by " + k.String(),
		}
	}
	last := static.Bin("-", hi, one)
	return forBounds{
		start: last,
		by:    -k1,
		head: func(iv static.Term) static.Term {
			return static.And(static.Bin("<=", iv, last),
				static.Or(static.Eq(iv, last), static.Bin(">", iv, static.Bin("-", static.Bin("-", lo, one), k))),
				congruent(static.Bin("-", last, iv)))
		},
		cond:      func(iv static.Term) static.Term { return static.Bin(">=", iv, lo) },
		next:      func(iv static.Term) static.Term { return static.Bin("-", iv, k) },
		startNote: "when the loop starts '" + name + "' is the upper bound minus one, " + last.String(),
		step:      "smaller by " + k.String(),
	}
}

// A 'for x in it' over an iterator calls 'next(it)', which writes it, but
// is rewritten into that call only when its body is checked. What looks
// for writes in the syntax before that (loop heads, closures,
// computeWrites) goes through walkWrites, which shows it the call; the
// loops that need one are marked first (ForS.Next).

// walkWrites is walkExpr, with the calls of 'next' that the loops over
// iterators inside e stand for.
func walkWrites(e syntax.Expr, f func(syntax.Expr)) {
	walkExpr(e, func(x syntax.Expr) {
		f(x)
		if b, ok := x.(*syntax.BlockE); ok {
			for _, s := range b.Stmts {
				if l, ok := s.(*syntax.ForS); ok && l.Iter != nil {
					for _, next := range l.Next {
						f(&syntax.CallE{Node: syntax.Node{Pos: l.Pos}, Name: next, Args: []syntax.Expr{l.Iter}})
					}
				}
			}
		}
	})
}

// markIters sets ForS.Next of the loops inside e. nexts gives the 'next'
// methods that a loop over the place root.path may call; known is false
// when it cannot tell (the mark stays).
func markIters(e syntax.Expr, nexts func(root string, path []string) (names []string, known bool)) {
	walkExpr(e, func(x syntax.Expr) {
		b, ok := x.(*syntax.BlockE)
		if !ok {
			return
		}
		for _, s := range b.Stmts {
			l, ok := s.(*syntax.ForS)
			if !ok || l.Iter == nil {
				continue
			}
			root, path := fieldPath(l.Iter)
			if root == nil {
				continue
			}
			if names, known := nexts(root.Name, path); known {
				l.Next = names
			}
		}
	})
}

// iterNexts are the 'next' methods of the traits that make iterators
// (iterTrait).
func (c *checker) iterNexts() []string {
	var out []string
	for _, tr := range c.traitNames() {
		if bareMethod(tr) == "Iter" && c.traits[tr].methods[c.qualifiedMethod(tr, "next")] != nil {
			out = append(out, c.qualifiedMethod(tr, "next"))
		}
	}
	return out
}

// markParamIters marks, for computeWrites, the loops over what a function
// borrows. Only written types are known yet: a type parameter, or a part
// that cannot be told, counts as an iterator.
func (c *checker) markParamIters(prog *syntax.Program) {
	all := c.iterNexts()
	if len(all) == 0 {
		return
	}
	iters := map[string]bool{} // the types with such a 'next'
	for _, d := range prog.Decls {
		if n, ok := d.For.(*syntax.TNamed); ok {
			for _, next := range all {
				iters[baseName(n.Name)] = iters[baseName(n.Name)] || baseName(d.Name) == next
			}
		}
	}
	fields := map[string][]syntax.FieldDecl{}
	for _, t := range prog.Types {
		fields[t.Name] = t.Fields
	}
	declared := map[string]bool{"text": true}
	for _, e := range prog.Enums {
		declared[e.Name] = true
	}
	var iterates func(t syntax.TypeExpr, path []string) bool
	iterates = func(t syntax.TypeExpr, path []string) bool {
		if r, ok := t.(*syntax.TRef); ok {
			t = r.Inner
		}
		if len(path) == 0 {
			switch t := t.(type) {
			case *syntax.TArr:
				return false
			case *syntax.TNamed:
				_, rec := fields[baseName(t.Name)]
				return iters[baseName(t.Name)] || !rec && !declared[baseName(t.Name)]
			}
			return true
		}
		switch t := t.(type) {
		case *syntax.TNamed:
			for _, f := range fields[baseName(t.Name)] {
				if f.Name == path[0] {
					return iterates(f.Ty, path[1:])
				}
			}
		case *syntax.TTuple:
			for i, e := range t.Elems {
				if strconv.Itoa(i) == path[0] {
					return iterates(e, path[1:])
				}
			}
		}
		return true
	}
	for _, d := range prog.Decls {
		markIters(d.Body, func(root string, path []string) ([]string, bool) {
			for _, p := range d.Params {
				if p.Name == root {
					if iterates(p.Ty, path) {
						return all, true
					}
					return nil, true
				}
			}
			return nil, false
		})
	}
}

// markIters marks the loops inside e over what is bound here, by its type.
// A name that is not bound here is one e binds itself: what e writes into
// it is gone after e.
func (fs *fstate) markIters(e syntax.Expr) {
	markIters(e, func(root string, path []string) ([]string, bool) {
		b := fs.lookupOwn(root)
		if b == nil {
			return nil, false
		}
		t := b.ty
		for _, f := range path {
			if tt, ok := t.(TyTup); ok {
				k, err := strconv.Atoi(f)
				if err != nil || k >= len(tt.Elems) {
					return nil, false
				}
				t = tt.Elems[k]
			} else if t = fs.typeAt(t, []string{f}); t == nil {
				return nil, false
			}
		}
		tr := fs.c.iterTrait(t)
		if tr == "" {
			return nil, true
		}
		return []string{fs.c.qualifiedMethod(tr, "next")}, true
	})
}
