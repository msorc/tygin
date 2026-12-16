package check

import (
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Proof hints: ways for a program to make a proof easier for the
// solver and less dependent on its luck (docs/language/specs.md,
// "Proof hints").
//
//   - 'assert e by { steps }' proves e with the facts of the steps
//     (lemma calls, asserts, ghost lets, reveals) and keeps only e: the
//     steps' facts never reach the queries after it, so they cannot
//     slow them down or steer their search.
//   - 'forall i {a[i]} :: ...' gives the quantifier its trigger
//     (static/trigger.go, quant in spec.go).
//   - 'opaque spec fn f' is uninterpreted except where 'reveal f;'
//     states its definition (as an assumed 'forall' with the trigger
//     f(args)): until the end of the path, or of the 'by' block it is in.

// assertBy checks 'assert e by { ... }'; goal is e, already converted.
func (fs *fstate) assertBy(s *syntax.AssertS, goal static.Term) {
	proofSteps(s.By)
	fs.proofCalls(s.By)
	mark := len(fs.hyps)
	fs.block(s.By)
	ok := fs.prove(goal, s.Cond.Info().Pos, "assertion may not hold",
		"'assert ... by' proves it with the facts of its block, which are dropped afterwards")
	if len(fs.hyps) > mark {
		fs.hyps = fs.hyps[:mark]
	}
	if ok {
		fs.assume(goal)
	} else {
		fs.assumeIfConsistent(goal)
	}
}

// proofSteps rejects statements that are not proof steps in the block
// of an 'assert ... by'.
func proofSteps(b *syntax.BlockE) {
	bad := func(pos diag.Pos) {
		throw(diag.Errorf(pos, "an 'assert ... by' block holds only proof steps").
			Note("use lemma calls, 'assert', 'ghost let' and 'reveal' there: its facts prove the assertion and are dropped after it"))
	}
	for _, s := range b.Stmts {
		switch s := s.(type) {
		case *syntax.AssertS:
			if s.Assume {
				bad(s.Pos)
			}
		case *syntax.LetS:
			if !s.Ghost {
				bad(s.Pos)
			}
		case *syntax.RevealS:
		case *syntax.ExprS:
			if _, ok := s.X.(*syntax.CallE); !ok {
				bad(s.Pos)
			}
		default:
			bad(s.StmtPos())
		}
	}
	if b.Result != nil {
		if _, ok := b.Result.(*syntax.CallE); !ok {
			bad(b.Result.Info().Pos)
		}
	}
}

// proofCalls checks that a call in an 'assert ... by' block calls a
// lemma or an axiom (a function would run, or at least be expected to).
func (fs *fstate) proofCalls(b *syntax.BlockE) {
	check := func(e syntax.Expr) {
		if c, ok := e.(*syntax.CallE); ok && !fs.lemmaCall(c) {
			throw(diag.Errorf(c.Pos, "'%s' is not a lemma: an 'assert ... by' block calls only lemmas and axioms", callName(c)).
				Note("call functions outside the proof, and state what you need of them with 'ensures'"))
		}
	}
	for _, s := range b.Stmts {
		if x, ok := s.(*syntax.ExprS); ok {
			check(x.X)
		}
	}
	if b.Result != nil {
		check(b.Result)
	}
}

// callName is the name of a call as written.
func callName(c *syntax.CallE) string {
	if c.Method != "" && c.Name == "" {
		return c.Method
	}
	return c.Name
}

// reveal checks 'reveal f;': the definition of the opaque spec fn f
// becomes a fact.
func (fs *fstate) reveal(s *syntax.RevealS) {
	name := s.Fn.Name
	sp := fs.c.specs[name]
	if sp == nil || fs.lookupBinding(name) != nil {
		throw(diag.Errorf(s.Fn.Pos, "'reveal' takes an opaque spec fn, and '%s' is not a spec fn", name).
			Note("declare it 'opaque spec fn %s(...) -> T = body'", name))
	}
	if !sp.Decl.Opaque {
		throw(diag.Errorf(s.Fn.Pos, "'%s' is not opaque: its definition is known everywhere", name).
			Note("declare it 'opaque spec fn %s' to keep its body out of the proofs that do not 'reveal' it", name))
	}
	fs.assume(sp.definition())
}

// definition is the defining fact of an opaque spec fn:
// forall p.. {f(p..)} :: f(p..) == body.
func (s *SpecDef) definition() static.Term {
	bound := make([]*static.Var, len(s.Params))
	args := make([]static.Term, len(s.Params))
	m := map[string]static.Term{}
	for i, p := range s.Params {
		v := &static.Var{ID: boundID(), Display: p.Display, S: p.S}
		bound[i], args[i], m[p.ID] = v, v, v
	}
	app := s.uf(args)
	if len(bound) == 0 {
		return static.Eq(app, s.Body)
	}
	return &static.Quant{All: true, Vars: bound, Body: static.Eq(app, static.Subst(s.Body, m)), Triggers: [][]static.Term{{app}}}
}
