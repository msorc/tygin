package check

import (
	"fmt"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

func (fs *fstate) arity(e *syntax.CallE, n int) {
	if len(e.Args) != n {
		errf(e.Pos, "'%s' takes %d argument(s), got %d", e.Name, n, len(e.Args))
	}
	if len(e.StaticArgs) > 0 {
		errf(e.Pos, "built-in '%s' takes no static arguments", e.Name)
	}
}

func (fs *fstate) noGhost(e *syntax.CallE) {
	if fs.ghost {
		errf(e.Pos, "lemmas cannot call runtime function '%s'", e.Name)
	}
}

func (fs *fstate) builtin(e *syntax.CallE) Ty {
	switch e.Name {
	case "len":
		fs.arity(e, 1)
		a := fs.borrow(e.Args[0])
		return TyInt{a.Len}
	case "arr_new":
		fs.noGhost(e)
		fs.arity(e, 2)
		n := fs.wantInt(e.Args[0], fs.infer(e.Args[0]))
		fs.prove(static.Bin(">=", n, static.Int(0)), e.Args[0].Info().Pos, "array length may be negative")
		vt := fs.infer(e.Args[1])
		k := rtOf(vt).Kind
		if k != syntax.RInt && k != syntax.RBool {
			errf(e.Args[1].Info().Pos, "array elements must be int or bool, found %s", shape(vt))
		}
		return TyArr{k, n}
	case "free":
		fs.noGhost(e)
		fs.arity(e, 1)
		t := fs.infer(e.Args[0])
		if _, ok := t.(TyArr); !ok {
			errf(e.Args[0].Info().Pos, "free expects an array, found %s", shape(t))
		}
		return TyUnit{}
	case "print", "println":
		fs.noGhost(e)
		if e.Name == "println" && len(e.Args) == 0 {
			return TyUnit{}
		}
		fs.arity(e, 1)
		t := fs.infer(e.Args[0])
		switch t.(type) {
		case TyInt, TyBool, TyStr:
		default:
			errf(e.Args[0].Info().Pos, "%s prints int, bool or str, not %s", e.Name, shape(t))
		}
		return TyUnit{}
	case "read_int":
		fs.noGhost(e)
		fs.arity(e, 0)
		return TyInt{fs.fresh("input", static.SInt)}
	}
	errf(e.Pos, "unknown built-in %s", e.Name)
	return nil
}

func (fs *fstate) call(e *syntax.CallE) Ty {
	if builtins[e.Name] {
		return fs.builtin(e)
	}
	callee, ok := fs.c.sigs[e.Name]
	if !ok {
		errf(e.Pos, "unknown function '%s'", e.Name)
	}
	cd := callee.Decl
	erased := cd.Kind != syntax.KFn
	e.Erased = erased
	if fs.ghost {
		if !erased {
			errf(e.Pos, "lemmas cannot call runtime function '%s'", e.Name)
		}
		if cd.Kind == syntax.KLemma && callee.Index > fs.sig.Index {
			throw(diag.Errorf(e.Pos, "lemma '%s' is declared later; lemmas may only use earlier lemmas (or themselves)", e.Name).
				Note("this rules out circular proofs"))
		}
	}
	if erased {
		for _, a := range e.Args {
			fs.pure(a)
		}
	}
	if len(e.Args) != len(callee.Params) {
		errf(e.Pos, "'%s' takes %d argument(s), got %d", e.Name, len(callee.Params), len(e.Args))
	}

	m := map[string]static.Term{}
	universal := map[string]*static.Var{}
	for _, v := range callee.Statics {
		universal[v.ID] = v
	}
	for _, sa := range e.StaticArgs {
		v, ok := callee.Names[sa.Name]
		if !ok {
			errf(sa.Pos, "'%s' has no static parameter named '%s'", e.Name, sa.Name)
		}
		t := conv(sa.Val, fs.look, nil)
		if t.Sort() != v.S {
			errf(sa.Pos, "static argument '%s' should be %s", sa.Name, v.S)
		}
		m[v.ID] = t
	}
	type pending struct {
		want, have static.Term
		pos        diag.Pos
		param      string
	}
	var eqs []pending
	borrowed := map[*binding]bool{}
	before := copyConsumed(fs.consumed)
	unify := func(want, have static.Term, pos diag.Pos, param string) {
		if v, ok := want.(*static.Var); ok && universal[v.ID] != nil {
			if _, done := m[v.ID]; !done {
				m[v.ID] = have
				return
			}
		}
		eqs = append(eqs, pending{want, have, pos, param})
	}
	for i, p := range callee.Params {
		arg := e.Args[i]
		pos := arg.Info().Pos
		var got Ty
		if p.Borrow {
			got = fs.borrowAny(arg)
			if v, ok := arg.(*syntax.VarE); ok {
				borrowed[fs.lookupBinding(v.Name)] = true
			}
		} else {
			got = fs.infer(arg)
		}
		switch want := p.Ty.(type) {
		case TyInt:
			g, ok := got.(TyInt)
			if !ok {
				errf(pos, "argument '%s' of '%s' should be int, found %s", p.Name, e.Name, shape(got))
			}
			unify(want.Idx, g.Idx, pos, p.Name)
		case TyBool:
			g, ok := got.(TyBool)
			if !ok {
				errf(pos, "argument '%s' of '%s' should be bool, found %s", p.Name, e.Name, shape(got))
			}
			unify(want.Idx, g.Idx, pos, p.Name)
		case TyArr:
			g, ok := got.(TyArr)
			if !ok || g.Elem != want.Elem {
				errf(pos, "argument '%s' of '%s' should be %s, found %s", p.Name, e.Name, shape(want), shape(got))
			}
			unify(want.Len, g.Len, pos, p.Name)
		case TyRec:
			g, ok := got.(TyRec)
			if !ok || g.Name != want.Name {
				errf(pos, "argument '%s' of '%s' should be %s, found %s", p.Name, e.Name, want.Name, shape(got))
			}
			for k := range want.Idx {
				unify(want.Idx[k], g.Idx[k], pos, p.Name)
			}
		case TyUnit:
			if _, ok := got.(TyUnit); !ok {
				errf(pos, "argument '%s' should be unit, found %s", p.Name, shape(got))
			}
		case TyStr:
			if _, ok := got.(TyStr); !ok {
				errf(pos, "argument '%s' should be str, found %s", p.Name, shape(got))
			}
		}
	}
	for b, at := range fs.consumed {
		if _, old := before[b]; !old && borrowed[b] {
			throw(diag.Errorf(at, "'%s' is both moved and borrowed in this call", b.name).
				Note("the callee could free it while still reading the borrowed copy"))
		}
	}
	var missing []string
	for _, v := range callee.Statics {
		if _, ok := m[v.ID]; !ok {
			missing = append(missing, v.Display)
		}
	}
	if len(missing) > 0 {
		hint := make([]string, len(missing))
		for i, n := range missing {
			hint[i] = n + " = ..."
		}
		throw(diag.Errorf(e.Pos, "cannot infer static parameter(s) %s of '%s'", strings.Join(missing, ", "), e.Name).
			Note("pass them explicitly: %s[%s](...)", e.Name, strings.Join(hint, ", ")))
	}
	for _, q := range eqs {
		fs.prove(static.Eq(static.Subst(q.want, m), q.have), q.pos,
			fmt.Sprintf("argument '%s' of '%s' has the wrong index", q.param, e.Name),
			fmt.Sprintf("expected index %s, got %s", static.Subst(q.want, m), q.have))
	}
	for i, h := range callee.Hyps {
		_ = i
		note := fmt.Sprintf("'%s' (line %d) requires %s", e.Name, cd.Pos.Line, h)
		fs.prove(static.Subst(h, m), e.Pos, fmt.Sprintf("precondition of '%s' may not hold", e.Name), note)
	}
	// Termination of direct recursion.
	if callee == fs.sig && fs.sig.Dec != nil {
		next := static.Subst(fs.sig.Dec, m)
		cur := fs.sig.Dec
		fs.prove(static.And(static.Bin(">=", cur, static.Int(0)), static.Bin("<", next, cur)), e.Pos,
			"cannot show this recursive call terminates",
			fmt.Sprintf("at each recursive call the 'decreases' measure must be >= 0 and shrink: %s < %s", next, cur))
	}
	for _, v := range callee.RetVars {
		disp := v.Display
		if disp == "result" {
			disp = e.Name + "(...)"
		}
		m[v.ID] = fs.fresh(disp, v.S)
	}
	for _, en := range callee.Ens {
		fs.assume(static.Subst(en, m))
	}
	return substTy(callee.RetTy, m)
}
