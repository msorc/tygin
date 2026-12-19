package check

import (
	"fmt"
	"slices"
	"strings"
	"time"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Inferred loop invariants (docs/language/loops.md, DESIGN.md "Loops").
//
// When a proof in a declaration with loops fails, or a checked fn would
// get a runtime check, the declaration is checked again with candidates
// (loopcand.go) at each of its loops. A candidate is proved on entry,
// assumed at the loop head next to the written invariants, and proved
// again at the end of the body and at each 'continue'. One that fails is
// dropped for good and the declaration is checked once more, until a pass
// drops nothing that it had assumed. In that pass everything assumed was
// proved, which is all that soundness needs: how a candidate was found
// does not matter. (The Houdini algorithm, known from ESC/Java.)
//
// The passes that look for the candidates (search) do not ask for the
// other proofs, which would fail again and again; the last pass proves
// everything, the candidates included, and its errors, its tree (with the
// marks of runtime checks) and its facts for tools are the result. Each
// pass checks a fresh copy of the body, as the checker writes into it.

const (
	maxCandidates = 64 // per declaration
	maxPasses     = 8  // after the plain one
)

// inferLoops is turned off by tests that compare with the plain check.
var inferLoops = true

// candKey names a candidate: its loop's position and what it says. A loop
// that is checked more than once in a pass (the copies of a 'defer')
// has the candidate only if it holds every time.
type candKey struct {
	loop diag.Pos
	what string
}

// failedAt is where a candidate's proof failed.
type failedAt int

const (
	atEntry failedAt = iota + 1
	atEnd
)

// LoopFacts are the invariants the checker found for one loop.
type LoopFacts struct {
	Pos      diag.Pos // the 'for' or 'while'
	Decl     string   // the declaration (an instance name like "f[int]")
	Inferred []string
	done     bool // the loop was checked to its end
}

// declPass is one check of a declaration's body, closures included.
type declPass struct {
	infer   bool                 // candidates are offered
	search  bool                 // other proofs are not asked for
	dropped map[candKey]failedAt // shared by the passes: candidates that failed
	offered map[candKey]bool     // shared by the passes
	assumed map[candKey]bool     // at some loop head of this pass
	failed  bool                 // one of assumed was dropped
	reached bool                 // a loop was checked
	errs    int                  // proofs that failed since, and
	checks  int                  // runtime checks put in since: what an invariant may help with
	loops   []*LoopFacts
	about   map[*diag.Error][]*LoopFacts // the loops a failed proof is in or after
	info    *Info                        // what tools are told (nil: nothing)
	obs     []Obligation                 // for Observe
}

func (c *checker) newPass() *declPass {
	p := &declPass{about: map[*diag.Error][]*LoopFacts{}}
	if c.info != nil {
		p.info = &Info{at: map[diag.Pos][]*Entry{}}
	}
	return p
}

// checkDecl checks a body and returns its errors in source order,
// inferring loop invariants if it does not verify without.
func (c *checker) checkDecl(sig *Sig) []*diag.Error {
	d := sig.Decl
	var orig syntax.Expr
	if inferLoops && hasLoop(d.Body) {
		orig = syntax.CloneExpr(d.Body)
	}
	plain := c.newPass()
	errs := c.checkBody(sig, plain)
	if orig == nil || plain.errs+plain.checks == 0 {
		return c.settle(sig, plain, errs)
	}
	tree := d.Body
	dropped, offered := map[candKey]failedAt{}, map[candKey]bool{}
	search, limit := true, ""
	for n := 1; ; n++ {
		if n > maxPasses {
			limit = fmt.Sprintf("no set of them was stable after %d passes", maxPasses)
			break
		}
		p := c.newPass()
		p.infer, p.search, p.dropped, p.offered, p.assumed = true, search, dropped, offered, map[candKey]bool{}
		d.Body = syntax.CloneExpr(orig)
		es := c.checkBody(sig, p)
		if len(offered) > maxCandidates {
			limit = fmt.Sprintf("there are more than %d to try", maxCandidates)
			break
		}
		if len(p.assumed) == 0 {
			break // none holds: the plain check says it all
		}
		switch {
		case p.failed:
		case search:
			search = false
		default:
			if hardErrors(es) > hardErrors(errs) || hardErrors(es) == hardErrors(errs) && p.checks > plain.checks {
				// The facts only made the proofs harder.
				d.Body = tree
				return c.settle(sig, plain, errs)
			}
			return c.settle(sig, p, es)
		}
	}
	d.Body = tree
	if limit != "" {
		for _, e := range errs {
			if e.Verdict != "" {
				e.Note("the checker looked for loop invariants itself but gave up: %s in '%s'; write those it needs, or split the function", limit, archDisplay(d.Name))
			}
		}
	}
	return c.settle(sig, plain, errs)
}

// settle makes p the check of sig's body: tools learn what it found, and
// its failed proofs say which invariants were inferred.
func (c *checker) settle(sig *Sig, p *declPass, errs []*diag.Error) []*diag.Error {
	for _, o := range p.obs {
		Observe(o)
	}
	if c.info != nil {
		c.info.take(p.info)
		for _, l := range p.loops {
			if l.done && len(l.Inferred) > 0 {
				c.info.addLoop(l)
			}
		}
	}
	for _, e := range errs {
		ls := slices.DeleteFunc(slices.Clone(p.about[e]), func(l *LoopFacts) bool { return !l.done || len(l.Inferred) == 0 })
		for _, l := range ls {
			at := ""
			if len(ls) > 1 {
				at = fmt.Sprintf(" for the loop on line %d", l.Pos.Line)
			}
			e.Note("the checker found these invariants itself%s: %s", at, strings.Join(l.Inferred, ", "))
		}
	}
	return errs
}

// tested counts a runtime check put in.
func (p *declPass) tested() {
	if p.reached {
		p.checks++
	}
}

func hardErrors(errs []*diag.Error) int {
	hard, _ := diag.Split(errs)
	return len(hard)
}

func hasLoop(e syntax.Expr) bool {
	found := false
	walkExpr(e, func(x syntax.Expr) {
		if b, ok := x.(*syntax.BlockE); ok {
			for _, s := range b.Stmts {
				switch s.(type) {
				case *syntax.WhileS, *syntax.ForS:
					found = true
				}
			}
		}
	})
	return found
}

// cand is a candidate invariant of the loop being checked.
type cand struct {
	key  candKey
	text string
	// term is the invariant about the current values (nil: it cannot be
	// said here).
	term func() static.Term
	// instead is offered when this one does not hold on entry (nil: none).
	instead *cand
}

// enter proves the candidates where the loop starts, before anything is
// forgotten, and returns those that hold.
func (fs *fstate) enter(cs []*cand) []*cand {
	p := fs.pass
	offer := func(cs []*cand) (out []*cand) {
		for _, c := range cs {
			if p.offered[c.key] = true; p.dropped[c.key] == 0 {
				out = append(out, c)
			}
		}
		return out
	}
	live := offer(cs)
	if len(p.offered) > maxCandidates {
		return nil
	}
	hold := fs.proveCands(live, atEntry)
	var second []*cand
	for _, c := range cs {
		if p.dropped[c.key] == atEntry && c.instead != nil {
			second = append(second, c.instead)
		}
	}
	return append(hold, fs.proveCands(offer(second), atEntry)...)
}

// proveCands proves each candidate about the current values and drops
// those that fail.
func (fs *fstate) proveCands(cs []*cand, where failedAt) []*cand {
	p := fs.pass
	var live []*cand
	var goals []static.Term
	for _, c := range cs {
		if p.dropped[c.key] != 0 {
			continue
		}
		if t := fs.candTerm(c); t != nil {
			live, goals = append(live, c), append(goals, t)
		} else {
			p.drop(c, where)
		}
	}
	if len(live) > 1 && fs.candHolds(static.And(goals...), live[0].key.loop) {
		return live // the usual case, with one query
	}
	var hold []*cand
	for i, c := range live {
		if fs.candHolds(goals[i], c.key.loop) {
			hold = append(hold, c)
		} else {
			p.drop(c, where)
		}
	}
	return hold
}

func (p *declPass) drop(c *cand, where failedAt) {
	p.dropped[c.key] = where
	p.failed = p.failed || p.assumed[c.key]
}

// candHolds asks for a proof with a small, fixed amount of work, so that
// what is inferred does not depend on the machine or its load.
func (fs *fstate) candHolds(goal static.Term, loop diag.Pos) bool {
	start := time.Now()
	r, err := fs.c.solver.Cheap(fs.vars, fs.hyps, goal)
	if err != nil {
		throw(diag.Errorf(loop, "SMT solver error: %v", err))
	}
	if r == static.Valid { // a failure is no obligation: the candidate goes
		fs.observe(goal, loop, "inferred loop invariants", r, nil, start)
	}
	return r == static.Valid
}

// candTerm is c about the current values, nil if it has no meaning here
// (a value whose check failed, contents an instance does not track).
func (fs *fstate) candTerm(c *cand) (t static.Term) {
	taint, scope := fs.taint, fs.scope
	defer func() {
		fs.taint, fs.scope = taint, scope // trying is no use of a value
		if r := recover(); r != nil {
			if _, ok := r.(fail); !ok {
				panic(r)
			}
			t = nil
		}
	}()
	return c.term()
}

// assumeCands assumes candidates at the loop head and gives the record of
// what the loop was given.
func (fs *fstate) assumeCands(cs []*cand, pos diag.Pos) *LoopFacts {
	fs.pass.reached = true
	l := &LoopFacts{Pos: pos, Decl: fs.fnName()}
	for _, c := range cs {
		t := fs.candTerm(c)
		if t == nil {
			fs.pass.drop(c, atEnd)
			continue
		}
		fs.pass.assumed[c.key] = true
		fs.assume(t)
		l.Inferred = append(l.Inferred, c.text)
	}
	fs.pass.loops = append(fs.pass.loops, l)
	return l
}

// aboutLoops remembers, for the notes of a failed proof, the loops it is
// in, or else the last ones before it.
func (fs *fstate) aboutLoops(e *diag.Error) {
	p := fs.pass
	if p.reached && !e.Warning {
		p.errs++
	}
	if !p.infer {
		return
	}
	var in []*LoopFacts
	for l := fs.loop; l != nil; l = l.outer {
		if l.found != nil && len(l.found.Inferred) > 0 {
			in = append(in, l.found)
		}
	}
	slices.Reverse(in)
	if len(in) == 0 {
		for i := len(p.loops) - 1; i >= 0 && len(in) < 2; i-- {
			if l := p.loops[i]; l.done && len(l.Inferred) > 0 && !slices.ContainsFunc(in, func(o *LoopFacts) bool { return o.Pos == l.Pos }) {
				in = append([]*LoopFacts{l}, in...)
			}
		}
	}
	p.about[e] = in
}
