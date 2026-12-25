package check

import (
	"fmt"
	"slices"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
)

// What a loop body, a closure body or a function writes is found from
// its syntax before its types are known (assignedIn, writtenCaptures,
// computeWrites), so that only that is forgotten: at the loop head, when
// a closure is called again, after a call. The rest is *kept*: the code
// around goes on knowing it. That is an invariant like any other, and it
// is checked as one: where an iteration, a call of the closure or the
// function ends, a kept index that is not the term it was at the start
// must be proved equal to it. The terms are the same unless the syntactic
// pass missed a write, so this normally costs nothing; a miss is an
// error here instead of a false fact there. The same goes for the fields of
// the elements of an array (fieldsKept) and for the elements that are not written
// (elemsKept): there it is a fact about them all.

// stateTerms are the static terms of a value that a write may change,
// in an order that depends only on its shape.
func stateTerms(t Ty) []static.Term {
	switch t := t.(type) {
	case TyArr:
		if t.Data != nil {
			return []static.Term{t.Len, t.Data}
		}
	case TyData:
		return []static.Term{t.Idx}
	case TyTup:
		var out []static.Term
		for _, e := range t.Elems {
			out = append(out, stateTerms(e)...)
		}
		return out
	}
	return indexTerms(t)
}

// stillKept proves that now has every index of start that was kept from
// before: those that start took over unchanged.
func (fs *fstate) stillKept(b *binding, before, start, now Ty, pos diag.Pos, msg, note string) {
	if hasErr(before) || hasErr(start) || hasErr(now) {
		return
	}
	bt, st, nt := stateTerms(before), stateTerms(start), stateTerms(now)
	if len(bt) != len(st) || len(st) != len(nt) {
		return // a type error, reported elsewhere
	}
	var changed []static.Term
	for i, t := range st {
		if t != nil && nt[i] != nil && bt[i] != nil && nt[i].SMT() != t.SMT() && bt[i].SMT() == t.SMT() {
			changed = append(changed, static.Eq(nt[i], t))
		}
	}
	if len(changed) > 0 {
		fs.prove(static.And(changed...), pos, fmt.Sprintf(msg, b.name), note)
	}
}

// follow notes that the contents of now are those of was, after some writes.
func (fs *fstate) follow(now, was Ty) {
	switch now := now.(type) {
	case TyArr:
		if was, ok := was.(TyArr); ok {
			fs.followTerm(now.Data, was.Data)
		}
	case TyRec:
		if was, ok := was.(TyRec); ok && was.Name == now.Name {
			for j := range now.Idx {
				fs.followTerm(now.Idx[j], was.Idx[j])
			}
		}
	}
}

func (fs *fstate) followTerm(now, was static.Term) {
	v, ok := now.(*static.Var)
	if !ok || was == nil || !writtenInside(v.S) {
		return
	}
	if w, ok := was.(*static.Var); ok && w.ID == v.ID {
		return
	}
	if fs.follows == nil {
		fs.follows = map[string]static.Term{}
	}
	fs.follows[v.ID] = was
}

// manyJoins is from how many joins on a proof of what is kept goes in steps.
const manyJoins = 3

// keptGoal is facts(now), where facts says what holds of contents that came
// from was by writes. After several 'if's that write, the solver would try
// every way through them, so the facts of the contents where the branches of
// each 'if' meet are proved first, from the earliest on, and assumed for the
// next. The caller drops these hypotheses after its own proof.
func (fs *fstate) keptGoal(now, was static.Term, facts func(now static.Term) []static.Term) []static.Term {
	goal := facts(now)
	if len(goal) == 0 || fs.pass.search {
		return goal
	}
	joins := fs.joinsBetween(was, now)
	if len(joins) < manyJoins {
		return goal
	}
	for _, j := range joins {
		step := facts(j.at)
		if len(step) == 0 {
			continue
		}
		lemma := static.Implies(static.And(j.where...), static.And(step...))
		if r, _, err := fs.c.solver.Check(fs.vars, fs.hyps, lemma); err != nil || r != static.Valid {
			break // the goal itself says what is wrong
		}
		fs.assume(lemma)
	}
	return goal
}

// contentsJoin is where contents of several branches meet: at is one of them,
// where the conditions of the branches around it, under which alone something
// is known of it.
type contentsJoin struct {
	at    static.Term
	where []static.Term
}

// joinsBetween are the joins that made now out of was, the earliest first.
func (fs *fstate) joinsBetween(was, now static.Term) []contentsJoin {
	type step struct {
		to   static.Term
		cond static.Term // nil: always
	}
	name := map[static.Term]static.Term{} // the variable that stands for a join
	from := func(t static.Term) []step {
		switch t := t.(type) {
		case *static.Var:
			if f := fs.follows[t.ID]; f != nil {
				name[f] = t
				return []step{{f, nil}}
			}
		case *static.App:
			switch t.Op {
			case "store":
				return []step{{t.Args[0], nil}}
			case "ite":
				return []step{{t.Args[1], t.Args[0]}, {t.Args[2], static.Not(t.Args[0])}}
			}
		}
		return nil
	}
	var order []static.Term // each after those it came from
	next := map[static.Term][]step{}
	seen := map[static.Term]bool{was: true}
	var walk func(t static.Term)
	walk = func(t static.Term) {
		if seen[t] {
			return
		}
		seen[t] = true
		next[t] = from(t)
		for _, s := range next[t] {
			walk(s.to)
		}
		order = append(order, t)
	}
	walk(now)
	// Contents that several branches start from are those before the 'if': the
	// conditions around them are what the ways to them have in common.
	where := map[static.Term][]static.Term{now: nil}
	for _, t := range slices.Backward(order) {
		for _, s := range next[t] {
			w := slices.Clip(where[t])
			if s.cond != nil {
				w = append(w, s.cond)
			}
			if old, ok := where[s.to]; ok {
				n := 0
				for n < len(w) && n < len(old) && w[n] == old[n] {
					n++
				}
				w = w[:n]
			}
			where[s.to] = w
		}
	}
	var out []contentsJoin
	for _, t := range order {
		if a, ok := t.(*static.App); ok && a.Op == "ite" {
			at := t
			if v := name[t]; v != nil {
				at = v
			}
			out = append(out, contentsJoin{at, where[t]})
		}
	}
	return out
}

// paramsKept proves, where the function returns, that what a borrowed
// parameter has no post-state for is as the caller lent it.
func (fs *fstate) paramsKept() {
	if fs.dead != alive || fs.params == nil {
		return
	}
	for i, p := range fs.sig.Params {
		b := fs.params[i]
		if !p.Borrow {
			continue
		}
		start, now := p.Ty, b.ty
		if fs.sig.Decl != nil {
			fs.fieldsKept(b, start, start, now, fs.c.paramPaths(fs.sig.Decl, i), fs.sig.Decl.Pos, "the function changes '%s', which its callers do not see",
				"write it directly in the function, not through another name")
			fs.elemsKept(b, start, now, fs.c.callHits(fs.sig, i, nil), fs.sig.Decl.Pos, "the function changes '%s', which its callers do not see",
				"write it directly in the function, not through another name")
		}
		// A part with a post-state tells the caller its new value itself.
		switch t := now.(type) {
		case TyArr:
			if p.Post != nil {
				continue
			}
		case TyRec:
			idx := append([]static.Term(nil), t.Idx...)
			s, ok := start.(TyRec)
			for j, v := range p.PostIdx {
				if ok && v != nil {
					idx[j] = s.Idx[j]
				}
			}
			now = TyRec{t.Name, idx, t.Copy}
		case TyTup:
			s, ok := start.(TyTup)
			if ok && p.PostIdx != nil {
				old := map[int]static.Term{}
				for j, l := range fs.c.tupLeaves(s, "") {
					if p.PostIdx[j] != nil {
						old[j] = l.term
					}
				}
				now = fs.c.setLeaves(t, old)
			}
		}
		fs.stillKept(b, start, start, now, fs.sig.Decl.Pos, "the function changes '%s', which its callers do not see",
			"write it directly in the function, not through another name")
	}
}
