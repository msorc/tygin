package check

import (
	"fmt"
	"slices"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// The audit ('tygin audit', docs/tooling.md): what a verified program
// relies on beyond proofs. It runs after every body is checked, on the
// marks the checker left in the AST and the signatures, so it adds
// nothing to an ordinary check. Entries point into the source: those of
// the instances of a generic, of the copies of a trait's default method
// and of the copies of a deferred expression are one entry.

// The kinds of audit entries this package finds (the command adds
// "overflow", which is about files).
const (
	AuditRuntime = "runtime" // a runtime check in a checked or trusted fn
	AuditAbort   = "abort"   // a call of abort: the program stops there
	AuditTrusted = "trusted" // a trusted fn, or an 'assume' in one
	AuditAxiom   = "axiom"   // an axiom that is used
	AuditExtern  = "extern"  // an extern fn's contract
	AuditPartial = "partial" // a fn with 'ensures' not proved to terminate
	AuditDropped = "dropped" // a contract clause dropped in an instance
	AuditTodo    = "todo"    // a call of todo: code that is not written yet
)

// AuditEntry is one thing a program relies on.
type AuditEntry struct {
	Kind string
	Pos  diag.Pos
	Decl diag.Pos // the function (or, for an invariant, the type) it is in
	// Detail says what is relied on, without line numbers. It is "" when
	// that is the declaration itself (a trusted fn, axiom or extern fn).
	Detail string
	// Note explains the entry, but two entries that differ only in it
	// are the same.
	Note string
}

// CheckAudit is CheckWarn that also audits a program without errors.
// std tells the standard library's files (by diag.Pos.File): of those,
// only what the other files reach is reported.
func CheckAudit(prog *syntax.Program, solver *static.Solver, std func(file string) bool) (errs, warns []*diag.Error, entries []AuditEntry) {
	info := &Info{at: map[diag.Pos][]*Entry{}}
	info.audit = func(c *checker, declared []*syntax.FnDecl) {
		a := newAuditor(c, std)
		a.run(declared)
		entries = a.out
	}
	errs, warns = diag.Split(checkProgram(prog, solver, info, Options{}))
	return errs, warns, entries
}

type auditor struct {
	c   *checker
	std func(string) bool
	// fns are all declarations by name and C name: the program's
	// (templates too) and the instances.
	fns     map[string]*syntax.FnDecl
	reached map[*syntax.FnDecl]bool
	// compiled are the places of the functions with code of their own: a
	// generic whose only instance is its check at archetypes is not here.
	compiled map[diag.Pos]bool
	// clauses are the contract conjuncts as the source writes them.
	clauses map[diag.Pos]string
	seen    map[AuditEntry]bool // without their notes
	out     []AuditEntry
}

func newAuditor(c *checker, std func(string) bool) *auditor {
	return &auditor{c: c, std: std, fns: map[string]*syntax.FnDecl{}, reached: map[*syntax.FnDecl]bool{}, compiled: map[diag.Pos]bool{},
		clauses: map[diag.Pos]string{}, seen: map[AuditEntry]bool{}}
}

func (a *auditor) add(e AuditEntry) {
	k := e
	k.Note = ""
	if !a.seen[k] {
		a.seen[k] = true
		a.out = append(a.out, e)
	}
}

func (a *auditor) run(declared []*syntax.FnDecl) {
	// Declarations first, then instances by name: the first entry at a
	// place is the one kept, so the source's own text wins and the order
	// in which parallel checking made the instances does not show.
	decls := slices.Clone(declared)
	known := map[*syntax.FnDecl]bool{}
	for _, d := range declared {
		known[d] = true
	}
	var sigs []*Sig
	for _, s := range a.c.sigs {
		sigs = append(sigs, s)
	}
	sort.Slice(sigs, func(i, j int) bool { return sigs[i].Decl.Name < sigs[j].Decl.Name })
	for _, s := range sigs {
		if !known[s.Decl] {
			known[s.Decl] = true
			decls = append(decls, s.Decl)
		}
		if !s.Arch {
			a.compiled[s.Decl.Pos] = true
		}
	}
	for _, d := range decls {
		a.fns[d.Name] = d
		if d.CName != "" {
			a.fns[d.CName] = d
		}
		a.noteClauses(d.Requires, d.Ensures)
	}
	for _, d := range decls {
		if !a.std(d.Pos.File) && d.Kind != syntax.KAxiom { // an axiom nothing calls adds no fact
			a.reach(d)
		}
	}
	for _, d := range decls {
		if a.reached[d] {
			a.declared(d)
		}
	}
	for _, s := range sigs {
		if a.reached[s.Decl] && (!s.Arch || !a.compiled[s.Decl.Pos]) {
			a.runtime(s.Decl)
		}
	}
	a.partial(sigs)
	a.dropped(sigs)
}

// noteClauses records how the source writes each conjunct of a contract.
func (a *auditor) noteClauses(clauses ...[]syntax.Expr) {
	for _, es := range clauses {
		for _, e := range es {
			for _, x := range conjuncts(e) {
				if p := x.Info().Pos; a.clauses[p] == "" {
					a.clauses[p] = srcText(x)
				}
			}
		}
	}
}

// targets are the declarations the call e may run. A call the checker
// resolved has one; in a template, which is never checked itself, a
// trait method may be that of any impl.
func (a *auditor) targets(e *syntax.CallE) []*syntax.FnDecl {
	names := []string{e.CName}
	if e.CName == "" {
		if names = []string{e.Name}; a.fns[e.Name] == nil || a.fns[e.Name].Body == nil {
			names = append(names, a.c.callTargetsOf(e)...)
		}
	}
	if e.DynPack != nil {
		names = append(names, e.DynPack.Fns...)
	}
	var out []*syntax.FnDecl
	for _, n := range names {
		if d := a.fns[n]; d != nil && n != "" {
			out = append(out, d)
		}
	}
	return out
}

// reach marks d and everything its body calls or names, in proofs too.
func (a *auditor) reach(d *syntax.FnDecl) {
	if d == nil || a.reached[d] {
		return
	}
	a.reached[d] = true
	walkCalls(d.Body, func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.CallE:
			for _, t := range a.targets(x) {
				a.reach(t)
			}
		case *syntax.VarE:
			if x.Fn != "" {
				a.reach(a.fns[x.Fn])
			}
		}
	})
}

// walkCalls is walkExpr that also visits the calls declared operators
// stand for (operators.go).
func walkCalls(e syntax.Expr, f func(syntax.Expr)) {
	walkExpr(e, func(x syntax.Expr) {
		f(x)
		switch x := x.(type) {
		case *syntax.BinE:
			if x.Call != nil {
				f(x.Call)
			}
		case *syntax.UnE:
			if x.Call != nil {
				f(x.Call)
			}
		}
	})
}

// declared adds what d states without proof: itself, if it is a
// trusted fn, an extern fn or an axiom, and its 'assume's; and the
// 'abort's and 'todo's in it.
func (a *auditor) declared(d *syntax.FnDecl) {
	switch {
	case d.Trusted:
		a.add(AuditEntry{Kind: AuditTrusted, Pos: d.Pos, Decl: d.Pos})
	case d.Extern:
		a.add(AuditEntry{Kind: AuditExtern, Pos: d.Pos, Decl: d.Pos})
	case d.Kind == syntax.KAxiom:
		a.add(AuditEntry{Kind: AuditAxiom, Pos: d.Pos, Decl: d.Pos})
	}
	walkStmts(d.Body, func(s syntax.Stmt) {
		if s, ok := s.(*syntax.AssertS); ok && s.Assume {
			if a.clauses[s.Pos] == "" {
				a.clauses[s.Pos] = "assume " + srcText(s.Cond)
			}
			a.add(AuditEntry{Kind: AuditTrusted, Pos: s.Pos, Decl: d.Pos, Detail: a.clauses[s.Pos]})
		}
	})
	walkExpr(d.Body, func(x syntax.Expr) {
		if c, ok := todoCall(x); ok {
			a.add(AuditEntry{Kind: AuditTodo, Pos: c.Pos, Decl: d.Pos, Detail: auditText(c)})
		}
		if c, ok := x.(*syntax.CallE); ok && c.Name == "abort" && c.Indirect == nil && c.Field == nil && len(c.Args) == 1 && !afterTry(c) {
			a.add(AuditEntry{Kind: AuditAbort, Pos: c.Pos, Decl: d.Pos, Detail: auditText(c)})
		}
	})
}

// walkStmts calls f for every statement in e.
func walkStmts(e syntax.Expr, f func(syntax.Stmt)) {
	walkExpr(e, func(x syntax.Expr) {
		if b, ok := x.(*syntax.BlockE); ok {
			for _, s := range b.Stmts {
				f(s)
			}
		}
	})
}

// runtime adds the runtime checks in d's body, each where its failure
// is reported (cgen/gradual.go).
func (a *auditor) runtime(d *syntax.FnDecl) {
	if !d.Checked && !d.Trusted {
		return
	}
	add := func(pos diag.Pos, detail string) {
		a.add(AuditEntry{Kind: AuditRuntime, Pos: pos, Decl: d.Pos, Detail: detail})
	}
	walkCalls(d.Body, func(x syntax.Expr) {
		if n := x.Info(); n.RTFit != "" {
			add(n.Pos, fmt.Sprintf("range of %s as %s", auditText(x), n.RTFit))
		}
		switch x := x.(type) {
		case *syntax.BinE:
			if x.RTCheck {
				add(x.R.Info().Pos, "divisor "+auditText(x.R))
			}
			if x.RTShift {
				add(x.R.Info().Pos, "shift amount "+auditText(x.R))
			}
			if x.RTOverflow {
				add(x.Pos, "overflow of "+auditText(x))
			}
		case *syntax.UnE:
			if x.RTOverflow {
				add(x.Pos, "overflow of "+auditText(x))
			}
		case *syntax.IndexE:
			if x.RTCheck {
				add(x.Idx.Info().Pos, "bounds of "+auditText(x))
			}
		case *syntax.SliceE:
			if x.RTCheck {
				add(x.Pos, "bounds of "+auditText(x))
			}
		case *syntax.MatchE:
			if x.RTCheck {
				add(x.Pos, "missing arms of match "+auditText(x.Scrut))
			}
		case *syntax.CallE:
			if x.RTCheck {
				add(x.Args[1].Info().Pos, "bounds of "+auditText(x))
			}
			if x.RTConv {
				add(x.Pos, "range of "+auditText(x))
			}
			for _, rc := range x.ReqChecks { // none is Proved: an audit is not a hardened build
				msg := strings.Replace(rc.Msg, " does not hold:", ":", 1)
				add(rc.Pos, strings.ReplaceAll(msg, "'"+x.Name+"'", "'"+bareMethod(x.Name)+"'"))
			}
		}
	})
	walkStmts(d.Body, func(s syntax.Stmt) {
		if s, ok := s.(*syntax.AssignIdxS); ok && s.RTCheck {
			add(s.Idx.Info().Pos, fmt.Sprintf("bounds of %s[%s]", auditText(s.Arr), auditText(s.Idx)))
		}
	})
}

// auditText is x as the source writes it, without the type arguments of
// its calls, which differ between the instances of a generic.
func auditText(x syntax.Expr) string {
	x = syntax.CloneExpr(x)
	walkExpr(x, func(y syntax.Expr) {
		if c, ok := y.(*syntax.CallE); ok {
			c.StaticArgs = slices.DeleteFunc(c.StaticArgs, func(sa syntax.StaticArg) bool { return sa.Ty != nil })
		}
	})
	return srcText(x)
}

// partial adds the functions with 'ensures' that are not proved to
// terminate: such a contract holds only if the function returns. What
// stops a proof is a 'while' without 'decreases', recursion without it, a
// call through a function value or a trait object (which may be any
// function), and a call of a function that is not proved to terminate
// itself. C code, a wait (recv, an input) and the tasks a function starts
// without a handle to join are not looked at.
func (a *auditor) partial(sigs []*Sig) {
	var nodes []string
	calls := map[*syntax.FnDecl][]*syntax.FnDecl{}
	edges := map[string][]string{}
	why := map[*syntax.FnDecl]string{}
	for _, s := range sigs {
		d := s.Decl
		if d.Kind != syntax.KFn || d.Body == nil {
			continue
		}
		nodes = append(nodes, d.Name)
		spawned := map[*syntax.CallE]bool{}
		direct := func(r string) {
			if why[d] == "" {
				why[d] = r
			}
		}
		walkStmts(d.Body, func(s syntax.Stmt) {
			switch s := s.(type) {
			case *syntax.SpawnS:
				spawned[s.Call] = true
			case *syntax.WhileS:
				if len(s.Decreases) == 0 {
					direct(fmt.Sprintf("the loop on line %d has no 'decreases'", s.Pos.Line))
				}
			}
		})
		walkCalls(d.Body, func(x syntax.Expr) {
			e, ok := x.(*syntax.CallE)
			if !ok || e.Erased || e.FnValue || spawned[e] {
				return
			}
			switch {
			case e.Indirect != nil || e.Field != nil:
				direct(fmt.Sprintf("line %d calls a function value", e.Pos.Line))
				return
			case e.Dyn != nil:
				direct(fmt.Sprintf("line %d calls a method of a trait object", e.Pos.Line))
				return
			}
			name := e.CName
			if name == "" {
				name = e.Name
			}
			if t := a.fns[name]; t != nil && t.Kind == syntax.KFn && t.Body != nil {
				calls[d] = append(calls[d], t)
				edges[d.Name] = append(edges[d.Name], t.Name)
			}
		})
	}
	for _, comp := range sccs(nodes, edges) {
		if len(comp) == 1 && !slices.Contains(edges[comp[0]], comp[0]) {
			continue
		}
		for _, n := range comp {
			if d := a.fns[n]; len(d.Decreases) == 0 && why[d] == "" {
				why[d] = "it is recursive without 'decreases'"
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, s := range sigs {
			d := s.Decl
			if why[d] != "" {
				continue
			}
			for _, t := range calls[d] {
				if why[t] != "" {
					why[d] = fmt.Sprintf("it calls '%s', which may not return", archDisplay(t.Name))
					changed = true
					break
				}
			}
		}
	}
	for _, s := range sigs {
		d := s.Decl
		if why[d] == "" || len(d.Ensures) == 0 || !a.reached[d] || s.Arch && a.compiled[d.Pos] {
			continue
		}
		a.add(AuditEntry{Kind: AuditPartial, Pos: d.Pos, Decl: d.Pos, Detail: "not proved to terminate", Note: why[d]})
	}
}

// dropped adds the contract conjuncts that instances of generics dropped
// because they speak of contents not tracked there (opaque.go), with the
// instances in the note.
func (a *auditor) dropped(sigs []*Sig) {
	type drop struct {
		AuditEntry
		in []string
	}
	var order []diag.Pos
	at := map[diag.Pos]*drop{}
	note := func(decl diag.Pos, instance, clause string, es []syntax.Expr) {
		for _, e := range es {
			p := e.Info().Pos
			if at[p] == nil {
				text := a.clauses[p]
				if text == "" {
					text = srcText(e)
				}
				at[p] = &drop{AuditEntry: AuditEntry{Kind: AuditDropped, Pos: p, Decl: decl, Detail: clause + " " + text}}
				order = append(order, p)
			}
			if !slices.Contains(at[p].in, instance) {
				at[p].in = append(at[p].in, instance)
			}
		}
	}
	for _, s := range sigs {
		if !s.Arch && a.reached[s.Decl] {
			note(s.Decl.Pos, s.Decl.Name, "requires", s.ReqDropped)
			note(s.Decl.Pos, s.Decl.Name, "ensures", s.Dropped)
		}
	}
	for _, td := range a.c.genRecs {
		a.noteClauses(td.Requires)
	}
	for _, k := range a.c.recs.keys() {
		if def := a.c.recs.at(k); def.Generic != "" && !isArch(k) {
			note(def.Decl.Pos, k, "requires", def.InvDropped)
		}
	}
	for _, p := range order {
		e := at[p].AuditEntry
		e.Note = "in " + strings.Join(at[p].in, ", ")
		a.add(e)
	}
}
