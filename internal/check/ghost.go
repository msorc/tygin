package check

import (
	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// ghostLet checks 'ghost let x = e;'. The value is erased (checked as
// in an assert: no calls of runtime functions, no writes) and x names
// it as it is here: an int, a bool, or array contents (an array
// variable, old(a), an update, a field array, a spec fn). Later writes
// rebind the array, never x, so x is a snapshot. x is usable only in
// erased code (ghostAtRuntime).
func (fs *fstate) ghostLet(s *syntax.LetS) {
	mark := len(fs.vars)
	fs.pure(s.Val) // no runtime calls: the value is never computed
	fs.erased++
	defer func() { fs.erased-- }()
	if v, ok := s.Val.(*syntax.VarE); ok {
		if b := fs.lookupBinding(v.Name); b != nil && !b.ghost {
			a, isArr := b.ty.(TyArr)
			if isArr && a.Data == nil || !isArr && !ghostable(b.ty) {
				err := diag.Errorf(v.Pos, "a ghost cannot hold '%s' (%s)", v.Name, shape(b.ty)).
					Note("a ghost names an int, a bool or the contents of an int, bool or simple-enum array (str, float, record and payload-enum arrays have no tracked contents)")
				if isArr {
					err.Note("name its length instead: 'ghost let k = len(%s);'", v.Name)
				} else {
					err.Note("name one of its indices instead (they are ints and bools)")
				}
				throw(err)
			}
		}
	}
	var t Ty
	if fs.contents(s.Val, true) {
		if v, ok := s.Val.(*syntax.VarE); ok && fs.lookupBinding(v.Name) != nil {
			fs.use(v) // still alive; nothing is moved or borrowed
		}
		t = TyData{conv(s.Val, fs.look, nil)}
	} else {
		t = fs.infer(s.Val)
	}
	if _, poisoned := t.(TyErr); !poisoned && !ghostable(t) {
		throw(diag.Errorf(s.Val.Info().Pos, "a ghost cannot hold %s", shape(t)).
			Note("a ghost names an int, a bool or the contents of an int, bool or simple-enum array"))
	}
	if s.Ty != nil {
		_, isData := t.(TyData)
		switch s.Ty.(type) {
		case *syntax.TInt, *syntax.TNat, *syntax.TBool:
		default:
			isData = true
		}
		if isData {
			errf(s.Ty.TPos(), "a ghost's annotation can be 'int', 'nat' or 'bool' (contents take none)")
		}
		fs.checkAnnot(s, t)
	}
	if d, ok := t.(TyData); ok {
		// A variable of its own, so messages and counterexamples say 's'
		// (not the array's name, which later means its new contents).
		v := fs.fresh(s.Name, d.Idx.Sort())
		fs.assume(static.Eq(v, d.Idx))
		t = TyData{v}
	}
	if prev := fs.lookupOwn(s.Name); prev != nil && fs.mustUse(prev) {
		fs.report(diag.Errorf(s.Pos, "this 'ghost let' shadows '%s' while it is still live", s.Name).
			Note("the previous '%s' (%s) would leak; use it up first or pick another name", s.Name, shape(prev.ty)))
		fs.setLenient(prev)
	}
	nt := fs.named(s.Name, t, mark)
	b := fs.bind(s.Name, nt, false, s.Pos)
	b.ghost = true
	fs.recordGhost(s.Name, t, nt, s.Pos)
}

// ghostable: the types a ghost may name.
func ghostable(t Ty) bool {
	switch t.(type) {
	case TyInt, TyBool, TyData:
		return true
	}
	return false
}

// ghostAtRuntime is the error for a ghost met in runtime code.
func ghostAtRuntime(pos diag.Pos, name string) *diag.Error {
	return diag.Errorf(pos, "'%s' is a ghost: it exists only in proofs", name).
		Note("use it in an assert, a loop invariant, 'decreases' or a lemma argument; for a runtime value, use 'let %s = ...'", name)
}

// ghostIn finds a ghost named in e (nil if none).
func (fs *fstate) ghostIn(e syntax.Expr) *syntax.VarE {
	var found *syntax.VarE
	walkExpr(e, func(x syntax.Expr) {
		if v, ok := x.(*syntax.VarE); ok && found == nil {
			if b := fs.lookupBinding(v.Name); b != nil && b.ghost {
				found = v
			}
		}
	})
	return found
}

// recordUses notes the locals named in a static-only expression (such
// as a ghost's contents in 's[0] == old(a)[0]'), which conv reads
// without fs.use.
func (fs *fstate) recordUses(e syntax.Expr) {
	if fs.c.info == nil {
		return
	}
	walkExpr(e, func(x syntax.Expr) {
		if v, ok := x.(*syntax.VarE); ok {
			if b := fs.lookupBinding(v.Name); b != nil {
				fs.recordUse(v, b)
			}
		}
	})
}

// recordGhost notes a 'ghost let' for tools.
func (fs *fstate) recordGhost(name string, shown, bound Ty, pos diag.Pos) {
	if fs.c.info == nil {
		return
	}
	fs.c.info.add(&Entry{Pos: pos, Name: name, Type: tyString(shown), Facts: fs.factsAbout("", shown, bound),
		Decl: fs.fnName(), Binding: true, Ghost: true})
}
