package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Termination across mutual recursion. Before bodies are checked, the
// call graph of the declarations is built from their syntax and split
// into strongly connected components ("recursive groups"). A generic
// function is one node: its instances, created later while bodies are
// checked in parallel, share the template's declaration index
// (Sig.Index) and so its group. The groups are read-only afterwards.
//
// At a call from f to g in the same group, when the group has
// 'decreases' clauses, the checker proves dec_f >= 0 and dec_g(args) <
// dec_f. Any endless chain of calls would eventually stay inside one
// group (the groups form a finite DAG), and there the measures would be
// an endless strictly decreasing sequence of non-negative integers.

// recGroup is a strongly connected component of the call graph.
type recGroup struct {
	members   []*syntax.FnDecl // in declaration order
	recursive bool             // more than one member, or one that calls itself
}

// buildGroups computes the recursive groups of prog.Decls (before any
// instance is added) and returns the errors about missing 'decreases'.
// A 'spawn' is not a call here: the spawned task runs on its own, and
// the caller does not wait for it.
func (c *checker) buildGroups(prog *syntax.Program) []*diag.Error {
	index := map[string]int{}
	var nodes []string
	for i, d := range prog.Decls {
		if d.Kind == syntax.KSpec || d.Body == nil {
			continue
		}
		index[d.Name] = i
		nodes = append(nodes, d.Name)
	}
	edges := map[string][]string{}
	self := map[string]bool{}
	for _, n := range nodes {
		d := prog.Decls[index[n]]
		seen := map[string]bool{}
		spawned := map[*syntax.CallE]bool{}
		walkExpr(d.Body, func(x syntax.Expr) {
			switch x := x.(type) {
			case *syntax.BlockE:
				for _, s := range x.Stmts {
					if sp, ok := s.(*syntax.SpawnS); ok {
						spawned[sp.Call] = true
					}
				}
			case *syntax.MatchE:
				// A '?' on a result may call any conversion (convert.go).
				if x.Try != nil && x.Try.Kind == "result" {
					for _, t := range c.convertNames() {
						if _, ok := index[t]; ok && !seen[t] {
							seen[t] = true
							edges[n] = append(edges[n], t)
							if t == n {
								self[n] = true
							}
						}
					}
				}
			case *syntax.CallE:
				if spawned[x] || x.Spawn {
					return
				}
				// A trait method's call may reach any of its impls; a
				// shared method name, any of its candidates (overload.go).
				for _, t := range c.callTargetsOf(x) {
					if _, ok := index[t]; !ok || seen[t] {
						continue
					}
					seen[t] = true
					edges[n] = append(edges[n], t)
					if t == n {
						self[n] = true
					}
				}
			}
		})
	}
	c.groups, c.callNodes, c.callEdges = map[int]*recGroup{}, nodes, edges
	var errs []*diag.Error
	for _, comp := range sccs(nodes, edges) {
		g := &recGroup{recursive: len(comp) > 1 || self[comp[0]]}
		for _, n := range comp {
			g.members = append(g.members, prog.Decls[index[n]])
			c.groups[index[n]] = g
		}
		if len(comp) > 1 {
			errs = append(errs, g.missingDecreases()...)
			errs = append(errs, g.mismatchedMeasures()...)
		}
	}
	return errs
}

// missingDecreases reports the members of a group of mutually recursive
// declarations that lack 'decreases' when another member has one, and
// mutually recursive lemmas without any. (A group of functions without
// any 'decreases' is allowed: its functions may not terminate.)
func (g *recGroup) missingDecreases() []*diag.Error {
	var with, without []*syntax.FnDecl
	for _, d := range g.members {
		if len(d.Decreases) > 0 {
			with = append(with, d)
		} else {
			without = append(without, d)
		}
	}
	var errs []*diag.Error
	for _, d := range without {
		others := g.others(d)
		switch {
		case len(with) > 0:
			errs = append(errs, diag.Errorf(d.Pos, "'%s' needs a 'decreases' clause: it is mutually recursive with %s, and '%s' has one", d.Name, others, with[0].Name).
				Note("the measures are compared at every call between them, so every function in the cycle needs one (or none, and then they may not terminate)"))
		case d.Kind == syntax.KLemma:
			errs = append(errs, diag.Errorf(d.Pos, "mutually recursive lemma '%s' needs a 'decreases' clause to show it terminates", d.Name).
				Note("it calls itself through %s; a circular proof proves nothing", others).
				Note("give every lemma in the cycle a measure that shrinks at each call between them"))
		}
	}
	return errs
}

// mismatchedMeasures reports members of a mutually recursive group whose
// 'decreases' tuple has a different length from the first member's that
// has one: tuples of different lengths cannot be compared at a call.
func (g *recGroup) mismatchedMeasures() []*diag.Error {
	var first *syntax.FnDecl
	var errs []*diag.Error
	for _, d := range g.members {
		if len(d.Decreases) == 0 {
			continue
		}
		if first == nil {
			first = d
		} else if len(d.Decreases) != len(first.Decreases) {
			errs = append(errs, diag.Errorf(d.Pos, "'%s' has a 'decreases' tuple of %d, but '%s', mutually recursive with it, has %d", d.Name, len(d.Decreases), first.Name, len(first.Decreases)).
				Note("the measures are compared at every call between them, so every function in the cycle needs the same number of components (pad with 0 if one needs fewer)"))
		}
	}
	return errs
}

// others names the members of g other than d, for messages.
func (g *recGroup) others(d *syntax.FnDecl) string {
	var names []string
	for _, m := range hideDerived(g.members) {
		if m != d {
			names = append(names, "'"+m.Name+"'")
		}
	}
	return strings.Join(names, ", ")
}

// sameGroup reports whether a call from caller to callee stays inside a
// recursive group.
func (c *checker) sameGroup(caller, callee *Sig) bool {
	g := c.groups[caller.Index]
	return g != nil && g.recursive && g == c.groups[callee.Index]
}

// lexDecreases is the lexicographic descent from cur to next: some
// component i is smaller (and, when nonneg, >= 0 before) while the
// components before it are equal. For one component it is
// 'cur >= 0 && next < cur'.
func lexDecreases(cur, next []static.Term, nonneg bool) static.Term {
	var alts []static.Term
	for i := range cur {
		conj := []static.Term{static.Bin("<", next[i], cur[i])}
		if nonneg {
			conj = append(conj, static.Bin(">=", cur[i], static.Int(0)))
		}
		for j := 0; j < i; j++ {
			conj = append(conj, static.Eq(next[j], cur[j]))
		}
		alts = append(alts, static.And(conj...))
	}
	return static.Or(alts...)
}

// tupleText prints a measure: one component as is, several as a tuple.
func tupleText(parts []string) string {
	if len(parts) == 1 {
		return parts[0]
	}
	return "(" + strings.Join(parts, ", ") + ")"
}

func termsText(ts []static.Term) string {
	parts := make([]string, len(ts))
	for i, t := range ts {
		parts[i] = t.String()
	}
	return tupleText(parts)
}

func measureShown(src string, tuple bool) string {
	if tuple {
		return fmt.Sprintf("the measure %s is lexicographically smaller at its end than at its start (the first component that changes must shrink and be >= 0)", src)
	}
	return fmt.Sprintf("%s >= 0 at the start of the iteration, and %s smaller at its end than at its start", src, src)
}

func lexHint(tuple bool) string {
	if tuple {
		return " (compared lexicographically: the first component that changes must shrink and be >= 0 before)"
	}
	return ""
}

// terminates proves, at a call that stays inside a recursive group, that
// the callee's measure (with the call's static arguments m) is smaller
// than the caller's, and that the caller's is >= 0. Measures are tuples
// compared lexicographically. Groups without measures may not terminate;
// a group where only some members have one, or where lengths differ, was
// reported by buildGroups.
func (fs *fstate) terminates(e *syntax.CallE, callee *Sig, m map[string]static.Term) {
	if len(fs.sig.Dec) == 0 || len(callee.Dec) == 0 || !fs.c.sameGroup(fs.sig, callee) || len(fs.sig.Dec) != len(callee.Dec) {
		return
	}
	next := make([]static.Term, len(callee.Dec))
	for i, t := range callee.Dec {
		next[i] = static.Subst(t, m)
	}
	cur := fs.sig.Dec
	curS, nextS := termsText(cur), termsText(next)
	tuple := len(cur) > 1
	// The measure appears twice, on entry and for the call, often with
	// the same text ('n' and 'n'), so the two are named apart.
	what := "be >= 0 and shrink"
	if tuple {
		what = "shrink lexicographically (the first component that changes must shrink and be >= 0)"
	}
	note := fmt.Sprintf("at each recursive call the 'decreases' measure must %s: its value for the call, %s, must be less than its value on entry, %s", what, nextS, curS)
	if callee.Decl.Name != fs.fnName() {
		note = fmt.Sprintf("'%s' and '%s' are mutually recursive: at each call between them the caller's 'decreases' measure must %s and the callee's smaller: '%s' measures %s for this call, which must be less than '%s''s %s on entry",
			fs.fnName(), callee.Decl.Name, what, callee.Decl.Name, nextS, fs.fnName(), curS)
	}
	shown := fmt.Sprintf("%s >= 0 on entry, and %s for this call < %s on entry", curS, nextS, curS)
	if tuple {
		shown = fmt.Sprintf("the measure %s for this call is lexicographically less than %s on entry", nextS, curS)
	}
	fs.proveWhy(lexDecreases(cur, next, true), e.Pos,
		"cannot show this recursive call terminates",
		&failure{shown: shown, explain: func(model map[string]string) []string {
			return whyNoDescent(cur, next, curS, nextS, model)
		}}, note)
}
