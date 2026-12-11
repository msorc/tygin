package check

import (
	"fmt"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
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
			case *syntax.CallE:
				if _, ok := index[x.Name]; !ok || spawned[x] || seen[x.Name] {
					return
				}
				seen[x.Name] = true
				edges[n] = append(edges[n], x.Name)
				if x.Name == n {
					self[n] = true
				}
			}
		})
	}
	c.groups = map[int]*recGroup{}
	var errs []*diag.Error
	for _, comp := range sccs(nodes, edges) {
		g := &recGroup{recursive: len(comp) > 1 || self[comp[0]]}
		for _, n := range comp {
			g.members = append(g.members, prog.Decls[index[n]])
			c.groups[index[n]] = g
		}
		if len(comp) > 1 {
			errs = append(errs, g.missingDecreases()...)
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
		if d.Decreases != nil {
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

// others names the members of g other than d, for messages.
func (g *recGroup) others(d *syntax.FnDecl) string {
	var names []string
	for _, m := range g.members {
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

// terminates proves, at a call that stays inside a recursive group, that
// the callee's measure (with the call's static arguments m) is smaller
// than the caller's, and that the caller's is >= 0. Groups without
// measures may not terminate; a group where only some members have
// one was reported by buildGroups.
func (fs *fstate) terminates(e *syntax.CallE, callee *Sig, m map[string]static.Term) {
	if fs.sig.Dec == nil || callee.Dec == nil || !fs.c.sameGroup(fs.sig, callee) {
		return
	}
	next := static.Subst(callee.Dec, m)
	cur := fs.sig.Dec
	// The measure appears twice, on entry and for the call, often with
	// the same text ('n' and 'n'), so the two are named apart.
	note := fmt.Sprintf("at each recursive call the 'decreases' measure must be >= 0 and shrink: its value for the call, %s, must be less than its value on entry, %s", next, cur)
	if callee.Decl.Name != fs.sig.Decl.Name {
		note = fmt.Sprintf("'%s' and '%s' are mutually recursive: at each call between them the caller's 'decreases' measure must be >= 0 and the callee's smaller: '%s' measures %s for this call, which must be less than '%s''s %s on entry",
			fs.sig.Decl.Name, callee.Decl.Name, callee.Decl.Name, next, fs.sig.Decl.Name, cur)
	}
	fs.strictly(func() { // proved in trusted fns too
		fs.proveWhy(static.And(static.Bin(">=", cur, static.Int(0)), static.Bin("<", next, cur)), e.Pos,
			"cannot show this recursive call terminates",
			&failure{shown: fmt.Sprintf("%s >= 0 on entry, and %s for this call < %s on entry", cur, next, cur), explain: func(model map[string]string) []string {
				return whyNoDescent(cur, next, cur.String(), next.String(), model)
			}}, note)
	})
}
