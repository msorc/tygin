package check

import (
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/syntax"
)

// Borrowed locals: 'let t = &place;' names a place (a variable, a field, an
// element, a part a[i..j]) that holds a linear value, for reading, until
// the end of t's block. The value stays where it is and keeps its owner:
// t is never freed, moved, stored, captured or given back, like a '&'
// parameter that is read-only.
//
// The one rule that makes it sound: while t is in scope, the variable the
// place starts from (binding.of) cannot be written, moved, freed or given
// a new value, not even at another element or field. So the value t stands
// for does not change, which is why
//
//   - t keeps the static value it had where it was bound: two reads of
//     t.qty are one number, while two reads of v[0].qty, whose elements are
//     not tracked, are not;
//   - C may copy the struct of what t names (cgen: an ordinary 'let').
//     Nothing it points at is freed, moved or reallocated meanwhile.
//
// Who writes or uses up a variable asks notBorrowed first. What a name
// borrowed by a 'match' arm or a loop points at is protected by those; a
// borrowed local of such a name lives inside the arm or the body.
//
// The copies of a 'defer' run at the end of the block, after the block's
// last statement and before t's scope ends. They may free what t borrows if
// they do not name t themselves (endBorrow, defer.go): t then counts as used
// up, for the deferred code that runs after.

// borrowLet checks 'let t = &place;'.
func (fs *fstate) borrowLet(s *syntax.LetS) {
	src := format.ExprString(s.Val)
	if fs.ghost || fs.erased > 0 {
		throw(diag.Errorf(s.Pos, "proofs and other erased code cannot borrow: there is nothing at run time to name").
			Note("name the value with 'ghost let %s = %s;'", s.Name, src))
	}
	v := rootVar(s.Val)
	if v == nil {
		throw(diag.Errorf(s.Val.Info().Pos, "'let %s = &...;' borrows a place: a variable, a field, an element or a part a[i..j] of one, not a value built on the spot", s.Name).
			Note("a value needs an owner: bind it with 'let' first, then borrow it"))
	}
	root := fs.lookupBinding(v.Name)
	if root != nil && root.ghost {
		throw(ghostAtRuntime(v.Pos, v.Name))
	}
	how := lendView
	if inInstanceOf(fs.sig.Decl) {
		how |= lendCopy // a T that is an int here
	}
	t := fs.borrowIn(s.Val, how)
	if hasErr(t) {
		fs.bind(s.Name, TyErr{}, false, s.Pos)
		return
	}
	if !isLinear(t) {
		if how&lendCopy != 0 {
			s.Borrow = false
			fs.letBind(s.Name, t, s.Pos, len(fs.vars))
			return
		}
		throw(diag.Errorf(s.Val.Info().Pos, "'%s' is %s, which is copied rather than borrowed", src, shape(t)).
			Note("write 'let %s = %s;'", s.Name, src))
	}
	switch t.(type) {
	case TyArr, TyRec, TyEnum, TyTup, TyFile, TyHandle:
	default:
		throw(diag.Errorf(s.Val.Info().Pos, "'%s' is %s, which a local cannot borrow", src, shape(t)).
			Note("use '%s' itself, or pass it to a function with a '&' parameter", src))
	}
	if prev := fs.lookupOwn(s.Name); prev != nil && fs.mustUse(prev) {
		fs.report(diag.Errorf(s.Pos, "this 'let' shadows '%s' while it is still live", s.Name).
			Note("the previous '%s' (%s) would leak; use it up first or pick another name", s.Name, shape(prev.ty)))
		fs.setLenient(prev)
	}
	b := fs.bind(s.Name, t, true, s.Pos)
	b.view = true
	if root != nil && root.of != nil {
		root = root.of
	}
	b.of, b.ofText = root, src
	fs.recordParam(b) // hover: '&' and the type, as of a parameter
}

// notBorrowed reports a write into the variable b, or its end, while a
// local borrows from it (how: what would happen to b). Deferred code may
// end the borrow instead.
func (fs *fstate) notBorrowed(b *binding, pos diag.Pos, how string) {
	if b == nil {
		return
	}
	for s := fs.scope; s != nil; s = s.up {
		t := s.b
		if t == nil || t.of != b {
			continue
		}
		if _, gone := fs.consumed[t]; gone {
			continue
		}
		if fs.endBorrow(t, pos) { // defer.go
			continue
		}
		fs.report(diag.Errorf(pos, "'%s' cannot be %s here: '%s' borrows '%s' (line %d) until the end of its block", b.name, how, t.name, t.ofText, t.pos.Line).
			Note("what '%s' names must stay as it is while '%s' can be used: put the 'let' and the uses of '%s' in a block of their own, '{ let %s = &%s; ... }', or do this before it", t.name, t.name, t.name, t.name, t.ofText))
		fs.consumed[t] = pos // said once
		fs.setLenient(t)
	}
}

// writesPlace is notBorrowed for a write into the place e.
func (fs *fstate) writesPlace(e syntax.Expr, pos diag.Pos) {
	if v := rootVar(e); v != nil {
		fs.notBorrowed(fs.lookupBinding(v.Name), pos, "written")
	}
}
