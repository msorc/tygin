package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Views: a[i..j] lent to a '&' parameter (bump(a[2..4]), text_find(t[c..n],
// ",")) is a borrow of the elements i..j-1 in place, where 'a' is any place
// that holds an array or a text: a variable, a field, an element, a row, or
// another view. Nothing is copied: C gets the struct {j - i, a.data + i}.
//
// The callee sees an ordinary array of length j - i, whose contents are the
// static slice a[i..j] (static.Seg): the same term that a contract over the
// range names, so 'requires sorted(p, n)' is about a[i..j] with no more to
// prove. That is sound because
//
//   - 0 <= i <= j <= len(a) is proved (tested at run time in a checked fn),
//     so every element the callee may reach is one of a's;
//   - a view is a borrow of 'a': it lives for the call only (or, in 'let t
//     = &a[i..j];', for a block that may not write 'a'), so the buffer
//     cannot be freed, moved or grown under it. placePath and rootVar see
//     through it, so whatever looks for writes into 'a' finds them;
//   - a callee that writes leaves new contents a' with a' equal to 'a'
//     outside i..j-1 (writtenArgs): it has no way to reach another element.
//     What its 'ensures' says of the parameter is said of a'[i..j];
//   - two views of one array, one of them written, must be proved apart
//     (noOverlap). The range is all that has to differ, also for rows
//     picked by unknown indices: the same cell would need the same row and
//     the same column;
//   - the bounds may not change 'a' themselves: the array is looked at
//     before they run.

// viewRange is what a view covers: lo..hi-1 of the array at base, which is
// not a view itself.
type viewRange struct {
	base   syntax.Expr
	lo, hi static.Term
}

// viewBase is the array that the place e, perhaps a view, is a part of.
func viewBase(e syntax.Expr) syntax.Expr {
	for {
		se, ok := e.(*syntax.SliceE)
		if !ok {
			return e
		}
		e = se.Arr
	}
}

// viewPlace reports whether e is a[i..j] where it may be a view: in code
// that runs, of an array that exists there.
func (fs *fstate) viewPlace(e syntax.Expr) (*syntax.SliceE, bool) {
	se, ok := e.(*syntax.SliceE)
	return se, ok && !fs.ghost && fs.erased == 0 && fs.ghostIn(e) == nil
}

// view borrows a[i..j].
func (fs *fstate) view(e *syntax.SliceE) Ty {
	_, nested := e.Arr.(*syntax.SliceE)
	own := fs.parPlace(e.Arr) // parallel.go
	t := fs.borrowIn(e.Arr, lendView)
	if hasErr(t) {
		fs.infer(e.Lo)
		fs.infer(e.Hi)
		return TyErr{}
	}
	a, ok := t.(TyArr)
	if !ok {
		throw(diag.Errorf(e.Pos, "'%s' is %s, not an array or a text, so it has no part '%s'", describe(e.Arr), shape(t), format.ExprString(e)))
	}
	var root *binding
	if v := rootVar(e.Arr); v != nil {
		root = fs.lookupBinding(v.Name)
	}
	wrote := len(fs.wrote)
	_, gone := fs.consumed[root]
	lo := fs.wantIndex(e.Lo, fs.infer(e.Lo))
	hi := fs.wantIndex(e.Hi, fs.infer(e.Hi))
	if root != nil {
		_, now := fs.consumed[root]
		changed := now && !gone
		for _, w := range fs.wrote[wrote:] {
			changed = changed || w == root
		}
		if changed || fs.mayChange(e.Lo, root.name) || fs.mayChange(e.Hi, root.name) {
			throw(diag.Errorf(e.Pos, "the bounds of '%s' change '%s' itself", format.ExprString(e), root.name).
				Note("compute them with 'let' before the call"))
		}
	}
	goal := static.And(static.Bin("<=", static.Int(0), lo), static.Bin("<=", lo, hi), static.Bin("<=", hi, a.Len))
	fs.proveGuard(goal, e.Pos, fmt.Sprintf("'%s' may not be a range of '%s'", format.ExprString(e), describe(e.Arr)), &e.RTCheck, &e.RTProved,
		fmt.Sprintf("a view a[i..j] needs 0 <= i <= j <= len(a); '%s' has length %s", format.ExprString(e.Arr), fs.shownIn(goal, a.Len)))
	if !nested { // the part a nested view is cut from was checked
		fs.rangeInRegion(own, lo, hi, e.Pos)
	}
	r := viewRange{e.Arr, lo, hi}
	if nested {
		if in, ok := fs.viewAt[e.Arr.(*syntax.SliceE)]; ok {
			r = viewRange{in.base, static.Bin("+", in.lo, lo), static.Bin("+", in.lo, hi)}
		}
	}
	if fs.viewAt == nil {
		fs.viewAt = map[*syntax.SliceE]viewRange{}
	}
	fs.viewAt[e] = r
	v := TyArr{Elem: a.Elem, Len: static.Bin("-", hi, lo)}
	if a.Data != nil {
		v.Data = static.Seg(a.Data, lo, hi)
	}
	e.RT = rtOf(v)
	return v
}

// mayChange reports whether running e may assign or write the variable
// name.
func (fs *fstate) mayChange(e syntax.Expr, name string) bool {
	set := map[string]bool{}
	fs.c.assignedIn(e, set)
	fs.c.rowWritesIn(e, set)
	fs.fnValueWritesIn(e, set, set)
	return set[name]
}

// rangeInRegion proves that lo..hi-1 of an owned array is inside one of the
// iteration's own parts, or empty (inRegion for a view).
func (fs *fstate) rangeInRegion(parts []*ownedPart, lo, hi static.Term, pos diag.Pos) {
	if len(parts) == 0 {
		return
	}
	in := []static.Term{static.Eq(lo, hi)}
	for _, p := range parts {
		in = append(in, static.And(static.Bin("<=", p.lo, lo), static.Bin("<=", hi, p.end())))
	}
	fs.prove(static.Or(in...), pos, fmt.Sprintf("this part of '%s' may reach elements of another iteration", describe(parts[0].arr)),
		fmt.Sprintf("this loop says %s, and an iteration may neither read nor write outside of that", ownsText(parts)),
		"a view must lie inside one part that the iteration owns")
}

// misplacedView is the error for a[i..j] in code that runs where it is
// neither an argument for a '&' parameter nor a borrowed local.
func misplacedView(e *syntax.SliceE) *diag.Error {
	src := format.ExprString(e)
	return diag.Errorf(e.Pos, "'%s' borrows a part of '%s', so it can only be lent: here it would have to be an array of its own", src, format.ExprString(e.Arr)).
		Note("pass it where a '&' parameter borrows an array or a text, or name it for the rest of the block: 'let part = &%s;'", src).
		Note("for an owned copy, write 'slice(%s, %s, %s)'", format.ExprString(e.Arr), format.ExprString(e.Lo), format.ExprString(e.Hi))
}

// viewsApart proves that two views of one array, x and y, share no cell, where
// fn may write one of them. It reports whether that question is the right
// one: they are views, and what is written through both ends up in one
// place that is tracked as a whole.
func (fs *fstate) viewsApart(x, y argPlace, fn string) bool {
	vx, ok1 := fs.viewOf(x.arg)
	vy, ok2 := fs.viewOf(y.arg)
	if !ok1 || !ok2 || len(x.parts) != len(y.parts) || x.write && y.write && !trackedWhole(vx.base) {
		return false
	}
	goal := static.Or(static.Bin("<=", vx.hi, vy.lo), static.Bin("<=", vy.hi, vx.lo),
		static.Eq(vx.lo, vx.hi), static.Eq(vy.lo, vy.hi))
	w := x
	if !w.write {
		w = y
	}
	sx, sy := format.ExprString(x.arg), format.ExprString(y.arg)
	notes := []string{"through the other parameter it would see stale contents: prove that one range ends where the other starts, or before ('requires'), or pass the two in separate calls"}
	if a, b := format.ExprString(vx.base), format.ExprString(vy.base); a != b {
		notes = append(notes, fmt.Sprintf("'%s' and '%s' count as one array here: only the ranges are compared, not the indices", a, b))
	}
	fs.prove(goal, y.arg.Info().Pos, fmt.Sprintf("two views may overlap: '%s' and '%s', and '%s' may write '%s'", sx, sy, fn, format.ExprString(w.arg)), notes...)
	return true
}

func (fs *fstate) viewOf(e syntax.Expr) (viewRange, bool) {
	se, ok := e.(*syntax.SliceE)
	if !ok {
		return viewRange{}, false
	}
	r, ok := fs.viewAt[se]
	return r, ok
}

// trackedWhole reports whether writes through two arguments into the array
// at base compose: its contents are read again from a variable (or a slot
// of one) for each of them. An array inside a record that is itself an
// element is written through a stand-in for the record per argument
// (elemStandIn), so the record's invariant would be proved twice, each time
// with one of the writes only.
func trackedWhole(base syntax.Expr) bool {
	if ie, ok := base.(*syntax.IndexE); ok {
		base = ie.Arr
	}
	return placeExpr(base)
}

// outside is the frame of a write through the view r: now is as before
// wherever the callee could not reach. It is said of the n elements of the
// array only: about all the other indices too, Z3 finds no model, so each
// failing proof after it would run to its time limit. (n is nil where the
// length has no term.)
func (fs *fstate) outside(r viewRange, now, before, n static.Term) {
	if z, ok := r.lo.(static.IntC); ok && z.V == 0 && n != nil && r.hi.SMT() == n.SMT() {
		return // all of it
	}
	fs.assumeSame(now, before, func(k static.Term) static.Term {
		out := static.Or(static.Bin("<", k, r.lo), static.Bin("<=", r.hi, k))
		if n == nil {
			return out
		}
		return static.And(static.Bin("<=", static.Int(0), k), static.Bin("<", k, n), out)
	})
}
