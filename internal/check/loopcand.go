package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// The candidates for inferred loop invariants (loopinfer.go). Below, v0
// is the value of v where the loop starts, and the clock x is a variable
// that moves by constants in one direction: the counter of a 'for', or
// the first such variable of a 'while'.
//
//	A  v0 <= v, v <= v0         every int var the body assigns
//	B  m*(v - v0) <= K*(x - x0) if every assignment of v adds a constant:
//	                            an iteration adds at most K to v and at
//	                            least m to x (and the same for decreases);
//	                            '==' if both always add the same
//	C  x <= e + K - 1           from 'while x < e' (x <= e + K from '<='),
//	                            else 'or x is no further than x0'
//	D  r <= x, r < x            if the body copies the clock: r = x
//	E  the written invariants of the loops around, about what this loop
//	   changes
//
// They may be wrong: each is proved like a written one. So a mistake in
// what is read off the syntax here only costs a proof that fails.

// candidates lists the candidates of a loop about to be checked, whose
// body assigns the names in assigned.
func (fs *fstate) candidates(pos diag.Pos, test syntax.Expr, body *syntax.BlockE, invs []syntax.Expr, assigned map[string]bool, ctr *forCtr) []*cand {
	var out []*cand
	// What the program states itself is not a candidate.
	seen := map[string]bool{}
	for _, inv := range invs {
		for _, c := range conjuncts(inv) {
			seen[format.ExprString(c)] = true
		}
	}
	mk := func(text string, term func() static.Term) *cand {
		return &cand{key: candKey{pos, text}, text: text, term: term}
	}
	add := func(c *cand) {
		if !seen[c.key.what] {
			seen[c.key.what] = true
			out = append(out, c)
		}
	}
	w := &wording{fs: fs, changed: assigned}
	// The int vars the body assigns, in the order they were declared.
	var vars []moving
	for _, b := range fs.mutables() {
		if t, ok := b.ty.(TyInt); ok && b.mutable && !b.ghost && assigned[b.name] {
			vars = append([]moving{{b: b, from: t.Idx, step: stepOf(b.name, body)}}, vars...)
		}
	}
	for _, v := range vars {
		at := w.entry(v)
		add(mk(at.text+" <= "+v.name(), func() static.Term { return le(v.from, v.now()) }))
		add(mk(v.name()+" <= "+at.text, func() static.Term { return le(v.now(), v.from) }))
	}
	clock := theClock(vars, test, ctr)
	if clock != nil {
		for _, v := range vars {
			if v.b != clock.b && v.step != nil {
				for _, c := range w.paced(v, *clock) {
					add(mk(c.text, c.term))
				}
			}
		}
	}
	for _, c := range fs.fromTest(test, vars, w) {
		n := mk(c.text, c.term)
		if c.instead != nil {
			n.instead = mk(c.instead.text, c.instead.term)
		}
		add(n)
	}
	if ctr == nil {
		for _, x := range vars {
			if x.dir() != 0 {
				copiesOf(add, mk, x, vars, body)
			}
		}
	} else if clock != nil {
		copiesOf(add, mk, *clock, vars, body)
	}
	for l := fs.loop; l != nil; l = l.outer {
		for _, inv := range l.invs {
			for _, c := range conjuncts(inv) {
				if !namesAny(c, assigned) {
					continue
				}
				n := mk(srcText(c), func() static.Term { // candTerm puts the scope back
					fs.scope = l.scope
					fs.pure(c)
					t := conv(c, fs.look, nil)
					wantSort(c, t, static.SBool)
					return t
				})
				n.key.what = format.ExprString(c)
				add(n)
			}
		}
	}
	return out
}

func le(l, r static.Term) static.Term {
	if l == nil || r == nil {
		return nil
	}
	return static.Bin("<=", l, r)
}

// namesAny reports whether e names one of names.
func namesAny(e syntax.Expr, names map[string]bool) bool {
	found := false
	walkExpr(e, func(x syntax.Expr) {
		if v, ok := x.(*syntax.VarE); ok && names[v.Name] {
			found = true
		}
	})
	return found
}

// moving is an int var of a loop.
type moving struct {
	b    *binding
	from static.Term // its value where the loop starts
	step *span       // what one iteration adds to it (nil: not known)
}

func (v moving) name() string {
	if hiddenIndex(v.b.name) {
		return "(" + v.b.name + ")"
	}
	return v.b.name
}

// now is its current value (nil if its check failed).
func (v moving) now() static.Term {
	if t, ok := v.b.ty.(TyInt); ok {
		return t.Idx
	}
	return nil
}

// gone is how far it has moved since the loop started, up or down.
func (v moving) gone(dir int) static.Term {
	t := v.now()
	if t == nil {
		return nil
	}
	if dir < 0 {
		return static.Bin("-", v.from, t)
	}
	return static.Bin("-", t, v.from)
}

// dir is 1 if every iteration moves it up, -1 if down, else 0.
func (v moving) dir() int {
	switch {
	case v.step == nil:
		return 0
	case v.step.lo > 0:
		return 1
	case v.step.hi < 0:
		return -1
	}
	return 0
}

// theClock picks the variable that counts the iterations (nil: none): the
// counter of a 'for' with a constant step, else a var that moves in one
// direction, best one the condition names, best by the same step each
// time.
func theClock(vars []moving, test syntax.Expr, ctr *forCtr) *moving {
	if ctr != nil {
		if ctr.by == 0 {
			return nil
		}
		return &moving{b: ctr.b, from: ctr.start, step: &span{ctr.by, ctr.by}}
	}
	var best *moving
	score := -1
	for i, v := range vars {
		if v.dir() == 0 {
			continue
		}
		s := 0
		if namesAny(test, map[string]bool{v.b.name: true}) {
			s += 2 // most likely it has a bound
		}
		if v.step.lo == v.step.hi {
			s++
		}
		if s > score {
			best, score = &vars[i], s
		}
	}
	return best
}

// paced are the candidates of group B for v against the clock x.
func (w *wording) paced(v, x moving) []*cand {
	per := min(abs64(x.step.lo), abs64(x.step.hi)) // x moves at least this much
	xd := x.dir()
	bound := func(dir int, most int64, op string) *cand {
		g := gcd(per, most)
		m, k := per/g, most/g
		return &cand{text: w.times(m, w.moved(v, dir)) + " " + op + " " + w.times(k, w.moved(x, xd)),
			term: func() static.Term {
				l, r := v.gone(dir), x.gone(xd)
				if l == nil || r == nil {
					return nil
				}
				l, r = static.Bin("*", static.Int(m), l), static.Bin("*", static.Int(k), r)
				if op == "==" {
					return static.Eq(l, r)
				}
				return static.Bin("<=", l, r)
			}}
	}
	if v.step.lo == v.step.hi && x.step.lo == x.step.hi && v.step.lo != 0 {
		return []*cand{bound(v.dir(), abs64(v.step.lo), "==")}
	}
	var out []*cand
	if v.step.hi > 0 {
		out = append(out, bound(1, v.step.hi, "<="))
	}
	if v.step.lo < 0 {
		out = append(out, bound(-1, -v.step.lo, "<="))
	}
	return out
}

func gcd(a, b int64) int64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// fromTest are the candidates of group C.
func (fs *fstate) fromTest(test syntax.Expr, vars []moving, w *wording) []*cand {
	var out []*cand
	find := func(e syntax.Expr) *moving {
		if b, ok := e.(*syntax.BinE); ok && (b.Op == "+" || b.Op == "-") { // x + 1 < n
			if _, lit := b.R.(*syntax.IntE); lit {
				e = b.L
			}
		}
		if n, ok := e.(*syntax.VarE); ok {
			b := fs.lookupBinding(n.Name)
			for i := range vars {
				if vars[i].b == b {
					return &vars[i]
				}
			}
		}
		return nil
	}
	for _, c := range conjuncts(test) {
		cmp, ok := c.(*syntax.BinE)
		if !ok {
			continue
		}
		low, high, op := cmp.L, cmp.R, cmp.Op
		if op == ">" || op == ">=" {
			low, high, op = high, low, map[string]string{">": "<", ">=": "<="}[op]
		}
		lv, hv := find(low), find(high)
		if op != "<" && op != "<=" || lv == nil && hv == nil {
			continue
		}
		// How far one iteration can bring the sides past each other.
		var past int64
		if lv != nil && lv.step != nil {
			past += max(0, lv.step.hi)
		}
		if hv != nil && hv.step != nil {
			past += max(0, -hv.step.lo)
		}
		past = max(past, 1)
		if op == "<" {
			past--
		}
		val := func(e syntax.Expr) static.Term {
			fs.pure(e)
			t := conv(e, fs.look, nil)
			wantSort(e, t, static.SInt)
			return t
		}
		term := func() static.Term { return le(val(low), static.Bin("+", val(high), static.Int(past))) }
		text := srcText(low) + " <= " + srcText(high)
		if k, ok := high.(*syntax.IntE); ok && k.Const == "" && k.Val < maxStep {
			text = fmt.Sprintf("%s <= %d", srcText(low), k.Val+past)
		} else if past > 0 {
			text += fmt.Sprintf(" + %d", past)
		}
		cd := &cand{text: text, term: term}
		// Or both sides are no further than where they started.
		var still []string
		var same []func() static.Term
		if lv != nil {
			still = append(still, lv.name()+" <= "+w.entry(*lv).text)
			same = append(same, func() static.Term { return le(lv.now(), lv.from) })
		}
		if hv != nil {
			still = append(still, w.entry(*hv).text+" <= "+hv.name())
			same = append(same, func() static.Term { return le(hv.from, hv.now()) })
		}
		cd.instead = &cand{text: text + " || " + strings.Join(still, " && "), term: func() static.Term {
			var all []static.Term
			for _, f := range same {
				t := f()
				if t == nil {
					return nil
				}
				all = append(all, t)
			}
			return static.Or(term(), static.And(all...))
		}}
		out = append(out, cd)
	}
	return out
}

// copiesOf adds the candidates of group D for the clock x.
func copiesOf(add func(*cand), mk func(string, func() static.Term) *cand, x moving, vars []moving, body *syntax.BlockE) {
	from := map[string]bool{} // the vars given x, or x and a constant
	walkExpr(body, func(e syntax.Expr) {
		b, ok := e.(*syntax.BlockE)
		if !ok {
			return
		}
		for _, s := range b.Stmts {
			if a, ok := s.(*syntax.AssignS); ok && a.Name != x.b.name {
				if d := added(a.Val, x.b.name); d != nil {
					from[a.Name] = true
				}
			}
		}
	})
	for _, r := range vars {
		if !from[r.b.name] {
			continue
		}
		low, high := r, x
		if x.dir() < 0 {
			low, high = x, r
		}
		add(mk(low.name()+" <= "+high.name(), func() static.Term { return le(low.now(), high.now()) }))
		add(mk(low.name()+" < "+high.name(), func() static.Term {
			l, h := low.now(), high.now()
			if l == nil || h == nil {
				return nil
			}
			return static.Bin("<", l, h)
		}))
	}
}

// ---- what an iteration adds ----

// span is the least and the most that some code adds to a variable.
type span struct{ lo, hi int64 }

// maxStep keeps the arithmetic on steps far from overflow.
const maxStep = 1 << 31

func (s span) plus(t span) *span {
	r := span{s.lo + t.lo, s.hi + t.hi}
	if r.lo < -maxStep || r.hi > maxStep {
		return nil
	}
	return &r
}

// either is the span of two alternatives (nil: one that is not taken).
func either(s, t *span) *span {
	if s == nil {
		return t
	}
	if t == nil {
		return s
	}
	return &span{min(s.lo, t.lo), max(s.hi, t.hi)}
}

// added is the span of e - name, if e is name with constants added on
// each of its paths (nil otherwise).
func added(e syntax.Expr, name string) *span {
	switch e := e.(type) {
	case *syntax.VarE:
		if e.Name == name {
			return &span{}
		}
	case *syntax.BinE:
		x, c, sign := e.L, e.R, int64(1)
		if _, ok := x.(*syntax.IntE); ok && e.Op == "+" {
			x, c = c, x
		}
		k, ok := c.(*syntax.IntE)
		if !ok || e.Op != "+" && e.Op != "-" || k.Wide || k.Big != "" || k.Val > maxStep || k.Val < -maxStep {
			return nil
		}
		if e.Op == "-" {
			sign = -1
		}
		if s := added(x, name); s != nil {
			return s.plus(span{sign * k.Val, sign * k.Val})
		}
	case *syntax.IfE:
		a, b := added(e.Then, name), added(e.Else, name)
		if a != nil && b != nil {
			return either(a, b)
		}
	case *syntax.BlockE:
		if len(e.Stmts) == 0 {
			return added(e.Result, name)
		}
	}
	return nil
}

// stepOf is what one iteration of body adds to the var name, over every
// path that goes on to the next one (nil: not a constant, or no such
// path). A 'break' or an early return ends the loop, so it does not count.
func stepOf(name string, body *syntax.BlockE) *span {
	st := &stepper{name: name}
	end := st.run(body, &span{}, false)
	if st.bad {
		return nil
	}
	return either(end, st.next)
}

// stepper follows the paths of a loop body.
type stepper struct {
	name string
	bad  bool  // an assignment it cannot bound
	next *span // at the 'continue's
}

// run gives what name has had added after e, from at before it (nil: e
// does not get there). With hidden, name means another variable in e.
func (st *stepper) run(e syntax.Expr, at *span, hidden bool) *span {
	if at == nil || st.bad || e == nil {
		return at
	}
	binds := func(names []string) bool {
		for _, n := range names {
			if n == st.name {
				return true
			}
		}
		return hidden
	}
	switch e := e.(type) {
	case *syntax.BlockE:
		for _, s := range e.Stmts {
			if at = st.stmt(s, at, hidden); at == nil {
				return nil
			}
			for _, n := range boundBy(s) {
				hidden = hidden || n.name == st.name
			}
		}
		return st.run(e.Result, at, hidden)
	case *syntax.IfE:
		at = st.run(e.Cond, at, hidden)
		return either(st.run(e.Then, at, hidden), st.run(e.Else, at, hidden))
	case *syntax.MatchE:
		at = st.run(e.Scrut, at, hidden)
		var out *span
		for _, a := range e.Arms {
			out = either(out, st.run(a.Body, at, binds(a.Binds)))
		}
		return out
	case *syntax.SelectE:
		var out *span
		for _, a := range e.Arms {
			out = either(out, st.run(a.Body, at, binds([]string{a.Bind})))
		}
		return out
	}
	st.opaque(e, hidden)
	return at
}

// opaque gives up if e, whose order of evaluation is not followed, assigns
// the variable.
func (st *stepper) opaque(e syntax.Expr, hidden bool) {
	if re := map[string]bool{}; !hidden && e != nil {
		reassignedIn(e, re)
		st.bad = st.bad || re[st.name]
	}
}

func (st *stepper) stmt(s syntax.Stmt, at *span, hidden bool) *span {
	switch s := s.(type) {
	case *syntax.AssignS:
		if s.Name != st.name || hidden {
			return st.run(s.Val, at, hidden)
		}
		d := added(s.Val, st.name)
		if d != nil {
			d = at.plus(*d)
		}
		st.bad = st.bad || d == nil
		return d
	case *syntax.ExprS:
		return st.run(s.X, at, hidden)
	case *syntax.LetS:
		return st.run(s.Val, at, hidden)
	case *syntax.VarS:
		return st.run(s.Val, at, hidden)
	case *syntax.ContinueS:
		st.next = either(st.next, at)
		return nil
	case *syntax.BreakS, *syntax.ReturnS:
		return nil
	}
	// Anything else, a loop inside this one among them: fine if it
	// leaves the variable alone.
	st.opaque(&syntax.BlockE{Stmts: []syntax.Stmt{s}}, hidden)
	return at
}

// ---- wording ----

// wording prints candidates in the program's names.
type wording struct {
	fs      *fstate
	changed map[string]bool // by the loop: their names mean a later value
}

type phrase struct {
	text string
	zero bool
}

// entry says what v was where the loop starts: a constant or an
// expression over what the loop leaves alone, else 'v at loop entry'.
func (w *wording) entry(v moving) phrase {
	if p, ok := w.known(v.from); ok {
		return p
	}
	if x, ok := v.from.(*static.Var); ok {
		// The fact that its 'var' or last assignment made: x == e.
		for _, h := range w.fs.hyps {
			if eq, ok := h.(*static.App); ok && eq.Op == "=" && len(eq.Args) == 2 && eq.Args[0].SMT() == x.SMT() {
				if p, ok := w.known(eq.Args[1]); ok {
					return p
				}
			}
		}
	}
	return phrase{text: v.b.name + " at loop entry"}
}

// known prints t if every name in it still has that value in the loop.
func (w *wording) known(t static.Term) (phrase, bool) {
	if c, ok := t.(static.IntC); ok {
		return phrase{fmt.Sprint(c.V), c.V == 0}, true
	}
	free := map[string]*static.Var{}
	static.FreeVars(t, free)
	for _, x := range free {
		b := w.fs.lookupOwn(x.Display)
		switch {
		case x.Display == "" || w.changed[x.Display]:
			return phrase{}, false
		case b != nil:
			if i, ok := b.ty.(TyInt); !ok || i.Idx.SMT() != x.SMT() {
				return phrase{}, false
			}
		case w.fs.sig.Names[x.Display] != x:
			return phrase{}, false
		}
	}
	s := t.String()
	return phrase{text: s}, len(s) <= 40
}

// moved prints how far v has gone in direction dir.
func (w *wording) moved(v moving, dir int) phrase {
	at := w.entry(v)
	if dir > 0 && at.zero {
		return phrase{text: v.name()}
	}
	if strings.Contains(at.text, " ") && dir > 0 {
		at.text = "(" + at.text + ")"
	}
	if dir > 0 {
		return phrase{text: v.name() + " - " + at.text}
	}
	return phrase{text: at.text + " - " + v.name()}
}

func (w *wording) times(k int64, p phrase) string {
	if k == 1 {
		return p.text
	}
	if strings.Contains(p.text, " ") {
		p.text = "(" + p.text + ")"
	}
	return fmt.Sprintf("%d * %s", k, p.text)
}
