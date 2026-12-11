package check

import (
	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// 'for x in a' and 'for i, x in a' walk an array. Before anything is
// checked, desugarFors rewrites them into the counted loop
//
//	for i in 0..len(a) [rev] [step k] invariant I { let x = a[i]; body }
//
// where i is the user's index or a hidden one named 'index of x' (no
// program can write that name). So x is an immutable copy of the element
// read at the start of each iteration: for int and bool arrays the read
// gives the fact x == a[i] from the contents, and writes into a in the
// body are sound (x was read before them). len(a) is evaluated once;
// forIn (at check time) makes sure the body never gives a a new array,
// so it is still the length of a in every iteration.

// desugarFors rewrites the array loops of d (see above). It runs once
// per declaration, before '?' is desugared; a loop already rewritten has
// Lo set.
func desugarFors(d *syntax.FnDecl) {
	walkExpr(d.Body, func(x syntax.Expr) {
		b, ok := x.(*syntax.BlockE)
		if !ok {
			return
		}
		for _, s := range b.Stmts {
			f, ok := s.(*syntax.ForS)
			if !ok || f.Iter == nil || f.Lo != nil {
				continue
			}
			pos := f.Iter.Info().Pos
			if f.Var == "" {
				f.Var, f.VarPos = "index of "+f.Elem, f.ElemPos
			}
			f.Lo = &syntax.IntE{Node: syntax.Node{Pos: pos}, Val: 0}
			f.Hi = &syntax.CallE{Node: syntax.Node{Pos: pos}, Name: "len", Args: []syntax.Expr{syntax.CloneExpr(f.Iter)}}
			read := &syntax.IndexE{Node: syntax.Node{Pos: f.ElemPos}, Arr: syntax.CloneExpr(f.Iter),
				Idx: &syntax.VarE{Node: syntax.Node{Pos: f.ElemPos}, Name: f.Var}}
			let := &syntax.LetS{Pos: f.ElemPos, Name: f.Elem, Val: read}
			f.Body.Stmts = append([]syntax.Stmt{let}, f.Body.Stmts...)
		}
	})
}

// forIn checks the array of 'for x in a' before the loop: it must be a
// place (a variable or a field path), an array whose elements can be
// copied, and the body may not give it a new array.
func (fs *fstate) forIn(s *syntax.ForS) {
	what := "for " + s.Elem + " in ..."
	if root := rootVar(s.Iter); root == nil || !placeExpr(s.Iter) {
		throw(diag.Errorf(s.Iter.Info().Pos, "'%s' walks an array named by a variable or a field, not a computed value", what).
			Note("bind the array first and free it after the loop: 'let a = ...; for %s in a { ... } free(a);'", s.Elem))
	}
	var t Ty
	if v, ok := s.Iter.(*syntax.VarE); ok {
		if b := fs.lookupBinding(v.Name); b != nil {
			if _, arr := b.ty.(TyArr); !arr {
				t = b.ty // not an array: say so below
			}
		}
	}
	if t == nil {
		t = fs.borrowAny(syntax.CloneExpr(s.Iter))
	}
	a, ok := t.(TyArr)
	if !ok {
		if _, poisoned := t.(TyErr); poisoned {
			return
		}
		throw(diag.Errorf(s.Iter.Info().Pos, "'%s' walks an array or a text, but this is %s", what, shape(t)).
			Note("for a range of numbers write 'for i in lo..hi'; for a list, use a 'var' and 'match' (see docs/language/loops.md)"))
	}
	if a.Elem.Kind == syntax.REnum && fs.c.linElem(a.Elem) {
		throw(diag.Errorf(s.Iter.Info().Pos, "'%s' cannot copy the elements of this array: they are linear (%s)", what, a.Elem.Name).
			Note("walk the indices and borrow each element in place: 'for i in 0..len(a) { match a[i] { ... } }'"))
	}
	re := map[string]bool{}
	reassignedIn(s.Body, re)
	if root := rootVar(s.Iter); re[root.Name] {
		throw(diag.Errorf(s.Iter.Info().Pos, "'%s' cannot be given a new array inside a loop over it", root.Name).
			Note("the loop reads len(%s) once; walk the indices with a 'while' loop instead", root.Name))
	}
}

// placeExpr reports whether e is a variable or a field path of one.
func placeExpr(e syntax.Expr) bool {
	for {
		switch x := e.(type) {
		case *syntax.VarE:
			return true
		case *syntax.FieldE:
			e = x.X
		default:
			return false
		}
	}
}

// forBounds is the counter of a 'for' loop, from its range: where it
// starts, the fact that holds at every loop head, the condition of
// another iteration, the next value and what a note calls the step.
type forBounds struct {
	start           static.Term
	head            func(iv static.Term) static.Term
	cond            func(iv static.Term) static.Term
	next            func(iv static.Term) static.Term
	startNote, step string
	exact           func(iv static.Term) static.Term // the counter after a normal exit, when known exactly (nil: !cond)
}

// rangeBounds builds the counter's facts for lo..hi, with rev and a step
// k > 0 (k1: its value when it is a literal, else 0):
//
//	forward:  i = lo, lo + k, ... while i < hi;
//	          head: lo <= i && (i == lo || i < hi + k)
//	reverse:  i = hi - 1, hi - 1 - k, ... while i >= lo;
//	          head: i <= hi - 1 && (i == hi - 1 || i > lo - 1 - k)
//
// plus, for a literal k > 1, that i is a multiple of k away from where
// it started. For k == 1 forward this is lo <= i <= max(lo, hi), and a
// normal exit leaves i == max(lo, hi).
func rangeBounds(name string, lo, hi, k static.Term, k1 int64, rev bool) forBounds {
	one := static.Int(1)
	if !rev && k1 == 1 {
		top := static.Ite(static.Bin("<=", lo, hi), hi, lo)
		return forBounds{
			start: lo,
			head: func(iv static.Term) static.Term {
				return static.And(static.Bin("<=", lo, iv), static.Bin("<=", iv, top))
			},
			cond:      func(iv static.Term) static.Term { return static.Bin("<", iv, hi) },
			next:      func(iv static.Term) static.Term { return static.Bin("+", iv, one) },
			startNote: "when the loop starts '" + name + "' is the lower bound, " + lo.String(),
			step:      "one larger",
			exact:     func(iv static.Term) static.Term { return static.Eq(iv, top) },
		}
	}
	congruent := func(dist static.Term) static.Term {
		if k1 > 1 {
			return static.Eq(static.Bin("%", dist, k), static.Int(0))
		}
		return static.Bool(true)
	}
	if !rev {
		return forBounds{
			start: lo,
			head: func(iv static.Term) static.Term {
				return static.And(static.Bin("<=", lo, iv),
					static.Or(static.Eq(iv, lo), static.Bin("<", iv, static.Bin("+", hi, k))),
					congruent(static.Bin("-", iv, lo)))
			},
			cond:      func(iv static.Term) static.Term { return static.Bin("<", iv, hi) },
			next:      func(iv static.Term) static.Term { return static.Bin("+", iv, k) },
			startNote: "when the loop starts '" + name + "' is the lower bound, " + lo.String(),
			step:      "larger by " + k.String(),
		}
	}
	last := static.Bin("-", hi, one)
	return forBounds{
		start: last,
		head: func(iv static.Term) static.Term {
			return static.And(static.Bin("<=", iv, last),
				static.Or(static.Eq(iv, last), static.Bin(">", iv, static.Bin("-", static.Bin("-", lo, one), k))),
				congruent(static.Bin("-", last, iv)))
		},
		cond:      func(iv static.Term) static.Term { return static.Bin(">=", iv, lo) },
		next:      func(iv static.Term) static.Term { return static.Bin("-", iv, k) },
		startNote: "when the loop starts '" + name + "' is the upper bound minus one, " + last.String(),
		step:      "smaller by " + k.String(),
	}
}
