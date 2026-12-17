package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// ghostLet checks 'ghost let x = e;'. The value is erased (checked as
// in an assert: no calls of runtime functions, no writes) and x names
// it as it is here: an int, a bool, or array contents (an array
// variable, old(a), an update, a slice a[i..j], a field array, a spec
// fn). Later writes rebind the array, never x, so x is a snapshot. x is
// usable only in erased code (ghostAtRuntime).
func (fs *fstate) ghostLet(s *syntax.LetS) {
	mark := len(fs.vars)
	t := fs.ghostValue(s.Val)
	if s.Ty != nil {
		fs.ghostAnnot(s, t)
	}
	fs.ghostShadow(s.Name, s.Pos, "ghost let")
	nt := fs.named(s.Name, t, mark)
	b := fs.bind(s.Name, nt, false, s.Pos)
	b.ghost = true
	fs.recordGhost(s.Name, t, nt, s.Pos)
}

// ghostVar checks 'ghost var x = e;': a ghost that 'ghost x = e;'
// changes. Like a 'var', its binding's type is its current value, so
// branches join it and loops havoc it (keeping their invariants).
func (fs *fstate) ghostVar(s *syntax.VarS) {
	mark := len(fs.vars)
	t := fs.ghostValue(s.Val)
	var nat *syntax.TNat
	if s.Ty != nil {
		fs.ghostAnnot(&syntax.LetS{Pos: s.Pos, Name: s.Name, Ty: s.Ty, Val: s.Val}, t)
		nat, _ = s.Ty.(*syntax.TNat)
	}
	fs.ghostShadow(s.Name, s.Pos, "ghost var")
	nt := fs.named(s.Name, t, mark)
	b := fs.bind(s.Name, nt, false, s.Pos)
	b.ghost, b.mutable, b.nat = true, true, nat
	fs.recordGhost(s.Name, t, nt, s.Pos)
}

// ghostAssign checks 'ghost x = e;' for a ghost var x. The value is
// erased like a ghost's initial value; the statement has no code.
func (fs *fstate) ghostAssign(s *syntax.AssignS) {
	b := fs.lookupBinding(s.Name)
	if b == nil {
		errf(s.Pos, "unknown variable '%s'", s.Name)
	}
	if b.captured {
		throw(diag.Errorf(s.Pos, "'%s' cannot be assigned in the closure: the closure has its own copy of it", s.Name).
			Note("change the ghost outside the closure"))
	}
	if !b.ghost {
		what := "a runtime value"
		if b.mutable {
			what = "a runtime 'var'"
		}
		throw(diag.Errorf(s.Pos, "'ghost %s = ...' assigns only a ghost var, and '%s' is %s", s.Name, s.Name, what).
			Note("assign a 'var' with '%s = ...;'; declare a ghost to change with 'ghost var %s = ...;'", s.Name, s.Name))
	}
	if !b.mutable {
		throw(diag.Errorf(s.Pos, "'%s' cannot be assigned: it is a 'ghost let', a name for one value", s.Name).
			Note("declare it with 'ghost var %s = ...;' to change it with 'ghost %s = ...;'", s.Name, s.Name))
	}
	fs.parAssign(b, s.Pos) // parallel.go
	mark := len(fs.vars)
	t := fs.ghostValue(s.Val)
	_, oldPoison := b.ty.(TyErr)
	_, newPoison := t.(TyErr)
	if oldPoison || newPoison {
		b.ty = TyErr{}
		fs.assigns++
		return
	}
	if shape(t) != shape(b.ty) || ghostSort(t) != ghostSort(b.ty) {
		errf(s.Val.Info().Pos, "cannot assign %s to the ghost '%s', which holds %s", ghostShape(t), s.Name, ghostShape(b.ty))
	}
	if b.nat != nil {
		fs.prove(natRange(b.nat, t.(TyInt).Idx), s.Val.Info().Pos,
			fmt.Sprintf("the ghost '%s' is declared %s but the new value may not fit", s.Name, natName(b.nat)))
	}
	b.ty = fs.named(s.Name, t, mark)
	fs.assigns++
}

// natName is the type a TNat was written as.
func natName(n *syntax.TNat) string {
	if n.Fixed != "" {
		return n.Fixed
	}
	return "nat"
}

// ghostValue checks the erased value of a ghost: an int, a bool or
// array contents.
func (fs *fstate) ghostValue(val syntax.Expr) Ty {
	fs.pure(val) // no runtime calls: the value is never computed
	fs.erased++
	defer func() { fs.erased-- }()
	if v, ok := val.(*syntax.VarE); ok {
		if b := fs.lookupBinding(v.Name); b != nil && !b.ghost {
			a, isArr := b.ty.(TyArr)
			if isArr && a.Data == nil || !isArr && !ghostable(b.ty) {
				err := diag.Errorf(v.Pos, "a ghost cannot hold '%s' (%s)", v.Name, shape(b.ty)).
					Note("a ghost names an int, a bool or the contents of an int, bool, float or simple-enum array (str, record and payload-enum arrays have no tracked contents)")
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
	if fs.contents(val, true) {
		if v, ok := val.(*syntax.VarE); ok && fs.lookupBinding(v.Name) != nil {
			fs.use(v) // still alive; nothing is moved or borrowed
		}
		fs.recordUses(val)
		fs.sliceBounds(val)
		fs.fieldsVisibleIn(val)
		t = TyData{Idx: conv(val, fs.look, nil), Len: lenOf(val, fs.look, nil)}
	} else {
		t = fs.infer(val)
	}
	if _, poisoned := t.(TyErr); !poisoned && !ghostable(t) {
		throw(diag.Errorf(val.Info().Pos, "a ghost cannot hold %s", shape(t)).
			Note("a ghost names an int, a bool or the contents of an int, bool, float or simple-enum array"))
	}
	return t
}

// ghostAnnot checks a ghost's annotation: 'int', 'nat' or 'bool'.
func (fs *fstate) ghostAnnot(s *syntax.LetS, t Ty) {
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

// ghostShadow reports a ghost that hides a live linear value.
func (fs *fstate) ghostShadow(name string, pos diag.Pos, what string) {
	if prev := fs.lookupOwn(name); prev != nil && fs.mustUse(prev) {
		fs.report(diag.Errorf(pos, "this '%s' shadows '%s' while it is still live", what, name).
			Note("the previous '%s' (%s) would leak; use it up first or pick another name", name, shape(prev.ty)))
		fs.setLenient(prev)
	}
}

// ghostSort tells int contents from bool contents (shape says only
// "contents").
func ghostSort(t Ty) static.Sort {
	if d, ok := t.(TyData); ok {
		return d.Idx.Sort()
	}
	return static.SInt
}

// ghostShape names what a ghost holds, for messages.
func ghostShape(t Ty) string {
	if d, ok := t.(TyData); ok {
		return "the contents of an " + d.Idx.Sort().String() + " array"
	}
	return shape(t)
}

// ghostable: the types a ghost may name.
func ghostable(t Ty) bool {
	switch t.(type) {
	case TyInt, TyBool, TyData, TyFloat, TyU64, TyI128:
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
	fs.c.info.add(&Entry{Pos: pos, Name: name, Type: fs.c.typeText(shown), Facts: fs.factsAbout("", shown, bound),
		Decl: fs.fnName(), Binding: true, Ghost: true})
}
