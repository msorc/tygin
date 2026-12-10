package check

import (
	"fmt"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Mutable locals are checked in SSA style: a 'var' binding's type is
// the type of its current value, so an assignment just gives it a new
// index. Joins (if, match) merge the values per path, and a loop forgets
// ("havocs") every var it assigns, keeping only its invariant.

func varElem(t Ty) bool {
	switch t.(type) {
	case TyInt, TyBool, TyStr, TyEnum:
		return true
	}
	return false
}

func (fs *fstate) varStmt(s *syntax.VarS) {
	mark := len(fs.vars)
	t := fs.inferWant(s.Val, fs.annotWant(&s.Ty))
	if !varElem(t) {
		errf(s.Val.Info().Pos, "a 'var' holds an int, bool, str or enum, not %s; arrays and records are linear and are passed along instead", shape(t))
	}
	nat := false
	if s.Ty != nil {
		fs.checkAnnot(&syntax.LetS{Pos: s.Pos, Name: s.Name, Ty: s.Ty, Val: s.Val}, t)
		_, nat = s.Ty.(*syntax.TNat)
	}
	fs.letBind(s.Name, t, s.Pos, mark)
	b := fs.scope.b
	b.mutable, b.nat = true, nat
}

func (fs *fstate) assign(s *syntax.AssignS) {
	b := fs.lookupBinding(s.Name)
	if b == nil {
		errf(s.Pos, "unknown variable '%s'", s.Name)
	}
	if !b.mutable {
		throw(diag.Errorf(s.Pos, "'%s' cannot be assigned: it was bound with 'let'", s.Name).
			Note("declare it with 'var %s = ...' to make it mutable", s.Name))
	}
	mark := len(fs.vars)
	t := fs.inferWant(s.Val, wantOf(b.ty))
	if shape(t) != shape(b.ty) {
		errf(s.Val.Info().Pos, "cannot assign %s to '%s', which holds %s", shape(t), s.Name, shape(b.ty))
	}
	if b.nat {
		fs.prove(static.Bin(">=", t.(TyInt).Idx, static.Int(0)), s.Val.Info().Pos,
			fmt.Sprintf("'%s' is declared nat but may become negative", s.Name))
	}
	b.ty = fs.named(s.Name, t, mark)
	fs.assigns++
}

// mutables lists the vars in scope, innermost first.
func (fs *fstate) mutables() []*binding {
	var out []*binding
	seen := map[string]bool{}
	for s := fs.scope; s != nil; s = s.up {
		if seen[s.name] {
			continue // shadowed
		}
		seen[s.name] = true
		if a, isArr := s.b.ty.(TyArr); s.b.mutable || (isArr && a.Data != nil) {
			out = append(out, s.b) // arrays: their contents change by writes
		}
	}
	return out
}

// assignedIn collects the names assigned anywhere inside e: vars, and
// arrays written to directly or by a call that may write them.
func (c *checker) assignedIn(e syntax.Expr, out map[string]bool) {
	walkExpr(e, func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.BlockE:
			for _, s := range x.Stmts {
				switch s := s.(type) {
				case *syntax.AssignS:
					out[s.Name] = true
				case *syntax.AssignIdxS:
					if v, ok := s.Arr.(*syntax.VarE); ok {
						out[v.Name] = true
					}
				}
			}
		case *syntax.CallE:
			w := c.writeSets[baseName(x.Name)]
			for j, a := range x.Args {
				if v, ok := a.(*syntax.VarE); ok && j < len(w) && w[j] {
					out[v.Name] = true
				}
			}
		}
	})
}

// baseName is the name of the generic function an instance comes from.
func baseName(n string) string {
	if i := strings.IndexByte(n, '['); i >= 0 {
		return n[:i]
	}
	return n
}

// writes reports whether d may write to the array it borrows as
// parameter i.
func (c *checker) writes(d *syntax.FnDecl, i int) bool {
	w := c.writeSets[baseName(d.Name)]
	return i < len(w) && w[i]
}

// computeWrites finds, for every function, which borrowed array
// parameters it may write: directly (a[i] = v) or by passing them to a
// function that may write them. It iterates to a fixed point, so
// recursion is handled.
func computeWrites(decls []*syntax.FnDecl) map[string][]bool {
	out := map[string][]bool{}
	for _, d := range decls {
		out[d.Name] = make([]bool, len(d.Params))
	}
	borrowedArr := func(p syntax.Param) bool {
		r, ok := p.Ty.(*syntax.TRef)
		if !ok {
			return false
		}
		_, ok = r.Inner.(*syntax.TArr)
		return ok
	}
	for changed := true; changed; {
		changed = false
		for _, d := range decls {
			if d.Body == nil {
				continue
			}
			index := map[string]int{}
			for i, p := range d.Params {
				if borrowedArr(p) {
					index[p.Name] = i
				}
			}
			mark := func(name string) {
				if i, ok := index[name]; ok && !out[d.Name][i] {
					out[d.Name][i] = true
					changed = true
				}
			}
			walkExpr(d.Body, func(x syntax.Expr) {
				switch x := x.(type) {
				case *syntax.BlockE:
					for _, s := range x.Stmts {
						if a, ok := s.(*syntax.AssignIdxS); ok {
							if v, ok := a.Arr.(*syntax.VarE); ok {
								mark(v.Name)
							}
						}
					}
				case *syntax.CallE:
					w := out[x.Name]
					for j, a := range x.Args {
						if v, ok := a.(*syntax.VarE); ok && j < len(w) && w[j] {
							mark(v.Name)
						}
					}
				}
			})
		}
	}
	return out
}

// havoc replaces a var's value by an arbitrary one of the same type
// (for an array: its contents).
func (fs *fstate) havoc(b *binding) {
	if a, ok := b.ty.(TyArr); ok {
		if a.Data != nil {
			a.Data = fs.fresh(b.name, a.Data.Sort())
			b.ty = a
		}
		return
	}
	el, _ := elemOfRT(rtOf(b.ty))
	b.ty = fs.elemValue(el, b.name)
	if b.nat {
		fs.assume(static.Bin(">=", b.ty.(TyInt).Idx, static.Int(0)))
	}
}

func (fs *fstate) while(s *syntax.WhileS) {
	if fs.ghost && s.Decreases == nil {
		errf(s.Pos, "a loop in a lemma needs a 'decreases' clause to show it terminates")
	}
	conv := func(e syntax.Expr) static.Term {
		fs.pure(e)
		t := conv(e, fs.look, nil)
		wantSort(e, t, static.SBool)
		return t
	}
	// 1. The invariant holds on entry.
	for _, inv := range s.Invs {
		fs.prove(conv(inv), inv.Info().Pos, "the loop invariant may not hold when the loop starts")
	}
	// 2. Forget what the loop may change, keeping the invariant.
	names := map[string]bool{}
	fs.c.assignedIn(s.Body, names)
	for _, b := range fs.mutables() {
		if names[b.name] {
			fs.havoc(b)
		}
	}
	for _, inv := range s.Invs {
		fs.assume(conv(inv))
	}
	start := copyConsumed(fs.consumed)
	assigns := fs.assigns
	c := fs.wantBool(s.Cond, fs.infer(s.Cond))
	if len(fs.consumed) != len(start) {
		errf(s.Cond.Info().Pos, "a loop condition runs many times, so it cannot use up a linear value")
	}
	if fs.assigns != assigns {
		errf(s.Cond.Info().Pos, "a loop condition cannot assign to a 'var'")
	}
	// 3. One arbitrary iteration preserves the invariant and makes progress.
	mark := len(fs.hyps)
	muts := fs.mutables()
	saved := make([]Ty, len(muts))
	for k, b := range muts {
		saved[k] = b.ty
	}
	fs.assume(c)
	var before static.Term
	if s.Decreases != nil {
		before = conv0(s.Decreases, fs)
	}
	bt := fs.infer(s.Body)
	if _, ok := bt.(TyUnit); !ok {
		errf(s.Body.Pos, "a loop body must produce unit, but this one produces %s", shape(bt))
	}
	for b, at := range fs.consumed {
		if _, old := start[b]; !old && fs.inScope(b) {
			throw(diag.Errorf(at, "'%s' is used up inside the loop, which may run many times", b.name).
				Note("a loop body may only use up linear values it creates itself"))
		}
	}
	for _, inv := range s.Invs {
		fs.prove(conv(inv), inv.Info().Pos, "the loop invariant may not be preserved by the loop body",
			"it must hold again at the end of every iteration")
	}
	if s.Decreases != nil {
		after := conv0(s.Decreases, fs)
		fs.prove(static.And(static.Bin(">=", before, static.Int(0)), static.Bin("<", after, before)), s.Decreases.Info().Pos,
			"cannot show this loop terminates",
			fmt.Sprintf("each iteration must keep the 'decreases' measure >= 0 and shrink it: %s < %s", after, before))
	}
	// 4. After the loop: the invariant and the negated condition.
	fs.hyps = fs.hyps[:mark]
	fs.consumed = start
	for k, b := range muts {
		b.ty = saved[k]
	}
	fs.assume(static.Not(c))
}

func conv0(e syntax.Expr, fs *fstate) static.Term {
	fs.pure(e)
	t := conv(e, fs.look, nil)
	wantSort(e, t, static.SInt)
	return t
}
