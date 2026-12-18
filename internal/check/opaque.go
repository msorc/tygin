package check

import (
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// Contents specs in generic code.
//
// A generic is checked per instance (and once at its archetypes, when
// it has bounds). Contents are tracked only for int, bool, float and
// simple-enum arrays (dataSort), so a clause like 'sorted(m.keys, n)'
// over an 'arr(K, c)' means something in the instance at K = int or
// K = Color and nothing at K = float or at the archetype. In an
// instance, a conjunct of a 'requires', 'ensures', record invariant,
// loop invariant or 'assert' whose conversion needs such untracked
// contents (or a value of an archetype type, a str, or a float) is dropped
// there: it is neither proved nor assumed. So is a lemma call
// statement (lemmaCall), which only adds facts.
//
// That is sound: a dropped 'ensures' or invariant only gives callers
// and readers fewer facts; a dropped 'requires' or record invariant
// asks less of callers and builders, but the body (checked in the same
// instance) gets the same fewer facts, and anything about untracked
// contents could not have been used there anyway. Every concrete
// instance is checked on its own, so at K = int the clause is proved.
// Outside instances (ordinary functions and types) the same conversion
// failures stay errors.

// throwIf throws e, tagged as opaque when opaque is set.
func throwIf(opaque bool, e *diag.Error) { panic(fail{err: e, opaque: opaque}) }

// conjuncts splits e at its top-level '&&'s.
func conjuncts(e syntax.Expr) []syntax.Expr {
	if b, ok := e.(*syntax.BinE); ok && b.Op == "&&" {
		return append(conjuncts(b.L), conjuncts(b.R)...)
	}
	return []syntax.Expr{e}
}

// keepTracked runs f on the clause e. In an instance of a generic
// (drop), it runs f on each conjunct of e and skips those whose
// conversion fails only because they name something untracked there.
// It returns the dropped conjuncts.
func keepTracked(drop bool, e syntax.Expr, f func(syntax.Expr)) (dropped []syntax.Expr) {
	if !drop {
		f(e)
		return nil
	}
	for _, c := range conjuncts(e) {
		if !tryTracked(c, f) {
			dropped = append(dropped, c)
		}
	}
	return dropped
}

// tryTracked runs f(e) and reports false if it failed as opaque.
func tryTracked(e syntax.Expr, f func(syntax.Expr)) (ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if fl, isFail := r.(fail); isFail && fl.opaque {
				ok = false
				return
			}
			panic(r)
		}
	}()
	f(e)
	return true
}

// inInstanceOf reports whether d is an instance of a generic function.
func inInstanceOf(d *syntax.FnDecl) bool {
	return d != nil && d.InstPos != (diag.Pos{})
}

// lemmaCall reports whether e calls a lemma or an axiom (erased code
// that only adds facts, so an instance may skip it).
func (fs *fstate) lemmaCall(e *syntax.CallE) bool {
	if e.Field != nil || fs.lookupBinding(e.Name) != nil {
		return false // through a function value
	}
	if g := fs.c.generics[e.Name]; g != nil {
		return g.decl.Kind != syntax.KFn
	}
	s, ok := fs.c.sig(e.Name)
	return ok && s.Decl != nil && (s.Decl.Kind == syntax.KLemma || s.Decl.Kind == syntax.KAxiom)
}

// trackedClauses filters the loop invariants of an instance: the
// conjuncts that convert (check runs the conversion) are kept.
func trackedClauses(drop bool, es []syntax.Expr, check func(syntax.Expr)) []syntax.Expr {
	if !drop {
		return es
	}
	var out []syntax.Expr
	for _, e := range es {
		for _, c := range conjuncts(e) {
			if tryTracked(c, check) {
				out = append(out, c)
			}
		}
	}
	return out
}
