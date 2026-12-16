package check

import (
	"fmt"
	"math"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Reductions of parallel loops.
//
//	parallel for i in lo..hi reduce s with + { s = s + e(i); }
//
// In the body, s is the iteration's own share: it starts at the
// operator's identity, and every update 's = s op e' (or 's op= e',
// 's = min(s, e)', 's = max(s, e)') combines into it. The body may not
// read s otherwise, since at run time it holds only that share; erased
// code (an assert, an invariant, the loop's 'ensures') may, and then
// means the share. The generated code (cgen/parallel.go) cuts lo..hi into
// blocks whose size depends only on the number of iterations, combines
// the shares of a block in index order, the blocks' results in a fixed
// balanced tree, and that into s. So the result does not depend on the
// threads, but float rounding may differ from the sequential loop's.
//
// What is proved: every update in the body, as written, on the share
// (overflow included), and for an int or u64 '+' that no partial sum of
// shares can overflow, for any blocks: n * share and s + n * share
// must fit (n the number of iterations, s its value before the loop).
// The partial sums are then averages times at most n, inside the same
// convex range (reduceEnd).
//
// What is known after the loop (reduceAfter): every 'ensures' for every
// iteration, with s there meaning that iteration's share, an element of
// a fresh array; s itself is its old value when the range is empty, and
// otherwise, by operator: '+' on ints is between s + n * L and s + n * H
// for bounds 'L <= s', 's <= H' that an 'ensures' states (not mentioning
// the counter or an owned array); 'min' and 'max' on ints are at most
// (at least) the old value and every share, and one of them; '&&' and
// '||' are exact. Floats, '*', '&', '|' and '^' give the type only.

// redVar is one reduction of the loop being checked.
type redVar struct {
	r     *syntax.Reduction
	b     *binding
	start Ty     // s before the loop
	kind  string // int, u64, float, f32 or bool
	pos   diag.Pos
}

// reduceOps are the operators of a reduction by the kind of its var.
var reduceOps = map[string]string{
	"int":   "+ min max & | ^",
	"u64":   "+ min max & | ^",
	"float": "+ * min max",
	"f32":   "+ * min max",
	"bool":  "&& ||",
}

// reductions checks the 'reduce' clauses, before the counter is bound.
func (fs *fstate) reductions(par *parCtx) {
	par.reds = map[*binding]*redVar{}
	for _, r := range par.s.Par.Reduce {
		b := fs.lookupBinding(r.Name)
		switch {
		case b == nil:
			errf(r.NamePos, "unknown variable '%s'", r.Name)
		case par.reds[b] != nil:
			errf(r.NamePos, "'%s' is reduced twice", r.Name)
		case b.ghost:
			throw(diag.Errorf(r.NamePos, "'%s' is a ghost, and a reduction runs", r.Name).
				Note("reduce into a 'var'; a ghost cannot change in a parallel loop"))
		case !b.mutable || b.counter || b.borrowed:
			throw(diag.Errorf(r.NamePos, "'reduce %s' needs a 'var' declared before the loop, and '%s' is not one", r.Name, r.Name).
				Note("declare it first: 'var %s = 0;'", r.Name))
		}
		rv := &redVar{r: r, b: b, start: b.ty, pos: r.NamePos}
		switch t := b.ty.(type) {
		case TyInt:
			if b.nat != nil {
				w := b.nat.Fixed
				if w == "" {
					w = "nat"
				}
				throw(diag.Errorf(r.NamePos, "'%s' is a %s, but a reduction holds a plain int", r.Name, w).
					Note("declare it 'var %s: int = ...'", r.Name))
			}
			rv.kind = "int"
		case TyU64:
			rv.kind = "u64"
		case TyFloat:
			rv.kind = "float"
			if t.W32 {
				rv.kind = "f32"
			}
		case TyBool:
			rv.kind = "bool"
		case TyErr:
			fs.taint++
			throw(diag.Errorf(r.NamePos, "'%s' has no type", r.Name))
		default:
			throw(diag.Errorf(r.NamePos, "a reduction holds an int, u64, float, f32 or bool, but '%s' is %s", r.Name, shape(b.ty)).
				Note("for anything else let each iteration write its own element of an array ('owns part[i]') and combine them after the loop"))
		}
		if !strings.Contains(" "+reduceOps[rv.kind]+" ", " "+r.Op+" ") {
			err := diag.Errorf(r.OpPos, "'reduce %s with %s' does not work on %s", r.Name, r.Op, shape(b.ty)).
				Note("on %s a reduction may use: %s", shape(b.ty), reduceOps[rv.kind])
			if r.Op == "*" && (rv.kind == "int" || rv.kind == "u64") {
				err.Note("a product of ints overflows too easily to be proved for every order; multiply in an ordinary loop")
			}
			throw(err)
		}
		r.RT = rtOf(b.ty)
		par.reds[b] = rv
		par.redList = append(par.redList, rv)
	}
}

// identity is the type of a share before any update.
func (rv *redVar) identity() Ty {
	op := rv.r.Op
	switch rv.kind {
	case "int":
		v := map[string]int64{"+": 0, "|": 0, "^": 0, "&": -1, "min": maxInt64, "max": minInt64}[op]
		return TyInt{Idx: static.Int(v)}
	case "u64":
		if op == "&" || op == "min" {
			return TyU64{Idx: static.U64Max}
		}
		return TyU64{Idx: static.Int(0)}
	case "bool":
		return TyBool{Idx: static.Bool(op == "&&")}
	}
	w32 := rv.kind == "f32"
	f := func(v float64, text string) static.Term {
		if w32 {
			return static.F32(float32(v), text)
		}
		return static.Float(v, text)
	}
	switch op {
	case "+":
		return TyFloat{Idx: f(math.Copysign(0, -1), "-0.0"), W32: w32}
	case "*":
		return TyFloat{Idx: f(1, "1.0"), W32: w32}
	case "min":
		return TyFloat{Idx: f(math.Inf(1), "inf()"), W32: w32}
	}
	return TyFloat{Idx: f(math.Inf(-1), "-inf()"), W32: w32}
}

// startShares makes every reduction var its identity, for the body.
func (fs *fstate) startShares(par *parCtx) {
	for _, rv := range par.redList {
		rv.b.ty = rv.identity()
	}
}

// reduceUse rejects a read of a reduction var by running code (but its
// own mention in an update). It reports whether b is one.
func (fs *fstate) reduceUse(e *syntax.VarE, b *binding) bool {
	rv := fs.par.reds[b]
	if rv == nil {
		return false
	}
	if !fs.par.ok[e] {
		throw(diag.Errorf(e.Pos, "the body cannot read '%s': it is the reduction of this parallel loop, and an iteration holds only its own share", e.Name).
			Note("update it only as '%s', with an operand that does not mention '%s'; read it after the loop", rv.form(), e.Name))
	}
	return true
}

func (rv *redVar) form() string {
	s, op := rv.b.name, rv.r.Op
	if op == "min" || op == "max" {
		return fmt.Sprintf("%s = %s(%s, e)", s, op, s)
	}
	return fmt.Sprintf("%s = %s %s e", s, s, op)
}

// reduceAssign checks an assignment to the reduction var of rv in the
// body: an update of the share.
func (fs *fstate) reduceAssign(rv *redVar, s *syntax.AssignS) {
	op, name := rv.r.Op, rv.b.name
	var self *syntax.VarE
	var call *syntax.CallE
	switch v := s.Val.(type) {
	case *syntax.BinE:
		if l, ok := v.L.(*syntax.VarE); ok && l.Name == name && v.Op == op {
			self = l
		}
	case *syntax.CallE:
		if (op == "min" || op == "max") && v.Name == op && len(v.Args) == 2 && len(v.StaticArgs) == 0 {
			if l, ok := v.Args[0].(*syntax.VarE); ok && l.Name == name {
				self, call = l, v
			}
		}
	}
	if self == nil {
		throw(diag.Errorf(s.Pos, "'%s' is the reduction of this parallel loop ('reduce %s with %s'), so it may only be updated as '%s'", name, name, op, rv.form()).
			Note("an iteration adds its own share; the shares are combined after the loop"))
	}
	fs.par.ok[self] = true
	mark := len(fs.vars)
	var t Ty
	if call == nil {
		t = fs.inferWant(s.Val, wantOf(rv.b.ty))
		t = coerceWide(rv.b.ty, s.Val, t)
	} else {
		s.Reduce = op
		x := call.Args[1]
		et := coerceWide(rv.b.ty, x, fs.inferWant(x, wantOf(rv.b.ty)))
		if shape(et) != shape(rv.b.ty) && !hasErr(et) {
			throw(diag.Errorf(x.Info().Pos, "'%s(%s, e)' needs e of the same type as '%s' (%s), but it is %s", op, name, name, shape(rv.b.ty), shape(et)))
		}
		t = fs.minMax(op, rv.b.ty, et)
	}
	if hasErr(t) {
		rv.b.ty = TyErr{}
		return
	}
	if shape(t) != shape(rv.b.ty) {
		throw(diag.Errorf(s.Val.Info().Pos, "cannot assign %s to '%s', which holds %s", shape(t), name, shape(rv.b.ty)))
	}
	rv.b.ty = fs.named(name, t, mark)
	fs.assigns++
}

// minMax is the type of max(cur, x) as std/order has it: x unless x <
// cur (min: x if x < cur).
func (fs *fstate) minMax(op string, cur, x Ty) Ty {
	pick := func(c, v static.Term) static.Term {
		less := static.Bin("<", v, c)
		if op == "max" {
			return static.Ite(less, c, v)
		}
		return static.Ite(less, v, c)
	}
	switch c := cur.(type) {
	case TyInt:
		fs.assume(inInt64(x.(TyInt).Idx)) // a runtime value: the identity is below or above it
		return TyInt{Idx: pick(c.Idx, x.(TyInt).Idx)}
	case TyU64:
		fs.assume(u64Range(x.(TyU64).Idx))
		return TyU64{Idx: pick(c.Idx, x.(TyU64).Idx)}
	case TyFloat:
		return fs.someFloat("", c.W32)
	}
	return x
}

// reduceEnd proves, at an end of an iteration, that no partial sum of an
// int or u64 '+' can overflow: with n iterations and every share c,
// n * c and s0 + n * c fit, so every sum of some shares (an average
// times at most n) does, and so does s0 plus all of them.
func (fs *fstate) reduceEnd(par *parCtx, lo, hi static.Term) {
	for _, rv := range par.redList {
		if rv.r.Op != "+" || rv.kind != "int" && rv.kind != "u64" {
			continue
		}
		mode := fs.c.overflowModeAt(rv.r.OpPos)
		if mode == overflowOff {
			continue
		}
		c, s0 := intIdx(rv.b.ty), intIdx(rv.start)
		if c == nil || s0 == nil {
			continue
		}
		mark := len(fs.hyps)
		share := fs.fresh("share", static.SInt) // the name the message shows
		fs.assume(static.Eq(share, c))
		c = share
		n := static.Bin("-", hi, lo)
		all := static.Bin("*", n, c)
		var goal static.Term
		var msg, fits string
		if rv.kind == "int" {
			fs.assume(inInt64(c))
			fs.assume(inInt64(s0))
			fs.assumeRuntimeInts()
			goal = static.And(inInt64(all), inInt64(static.Bin("+", s0, all)))
			msg, fits = "int64", "[-2^63, 2^63 - 1]"
		} else {
			fs.assume(u64Range(c))
			fs.assume(u64Range(s0))
			goal = u64Range(static.Bin("+", s0, all))
			msg, fits = "u64", "0..2^64 - 1"
		}
		pos := rv.r.OpPos
		text := fmt.Sprintf("the sum in '%s' may overflow %s", rv.b.name, msg)
		why := fmt.Sprintf("the shares are added in blocks and in any grouping, so '%s' before the loop plus the number of iterations times every iteration's share (what it adds) must fit in %s, and so must that product alone",
			rv.b.name, fits)
		fix := fmt.Sprintf("bound what one iteration adds: 'requires' on the inputs and the count, or 'ensures %s <= ..' on the loop", rv.b.name)
		if mode == overflowWarn {
			fs.warning = true
			fs.prove(goal, pos, text, why, fix)
			fs.warning = false
		} else {
			fs.prove(goal, pos, text, why, fix)
		}
		fs.hyps = fs.hyps[:mark]
	}
}

func intIdx(t Ty) static.Term {
	switch t := t.(type) {
	case TyInt:
		return t.Idx
	case TyU64:
		return t.Idx
	}
	return nil
}

// shareSort is the sort of one share.
func (rv *redVar) shareSort() static.Sort {
	switch rv.kind {
	case "bool":
		return static.SBool
	case "float":
		return static.SFloat
	case "f32":
		return static.SF32
	}
	return static.SInt
}

// shareTy is a share of rv as a value of its type.
func (rv *redVar) shareTy(v static.Term) Ty {
	switch rv.kind {
	case "int":
		return TyInt{Idx: v}
	case "u64":
		return TyU64{Idx: v}
	case "bool":
		return TyBool{Idx: v}
	}
	return TyFloat{Idx: v, W32: rv.kind == "f32"}
}

// shareArrays gives each reduction var, for the loop's 'ensures' after
// the loop, the share of iteration q: an element of a fresh array.
func (fs *fstate) shareArrays(par *parCtx, q static.Term) map[*redVar]static.Term {
	out := map[*redVar]static.Term{}
	for _, rv := range par.redList {
		arr := fs.fresh("shares of "+rv.b.name, static.ArrayOf(rv.shareSort()))
		out[rv] = arr
		rv.b.ty = rv.shareTy(static.Select(arr, q))
	}
	return out
}

// reduceAfter gives each reduction var its value after the loop.
func (fs *fstate) reduceAfter(par *parCtx, shares map[*redVar]static.Term, lo, hi static.Term) {
	in := func(t static.Term) static.Term {
		return static.And(static.Bin("<=", lo, t), static.Bin("<", t, hi))
	}
	empty := static.Bin("<=", hi, lo)
	n := static.Bin("-", hi, lo)
	for _, rv := range par.redList {
		if _, bad := rv.start.(TyErr); bad {
			rv.b.ty = TyErr{}
			continue
		}
		var r static.Term
		switch rv.kind {
		case "float", "f32":
			// Floats: nothing, not even the empty loop (== is IEEE).
			rv.b.ty = fs.someFloat(rv.b.name, rv.kind == "f32")
			continue
		case "bool":
			r = fs.fresh(rv.b.name, static.SBool)
		default:
			r = fs.fresh(rv.b.name, static.SInt)
		}
		s0 := rv.start
		var v0 static.Term
		switch t := s0.(type) {
		case TyInt:
			v0 = t.Idx
		case TyU64:
			v0 = t.Idx
		case TyBool:
			v0 = t.Idx
		}
		if rv.kind == "u64" {
			fs.assume(u64Range(r))
		}
		fs.assume(static.Implies(empty, static.Eq(r, v0)))
		arr := shares[rv]
		q := &static.Var{ID: boundID(), Display: par.s.Var, S: static.SInt}
		share := static.Select(arr, q)
		all := func(body static.Term) static.Term {
			return &static.Quant{All: true, Vars: []*static.Var{q}, Body: static.Implies(in(q), body)}
		}
		some := func(body static.Term) static.Term {
			return &static.Quant{All: false, Vars: []*static.Var{q}, Body: static.And(in(q), body)}
		}
		switch rv.r.Op {
		case "&&":
			fs.assume(static.Eq(r, static.And(v0, all(share))))
		case "||":
			fs.assume(static.Eq(r, static.Or(v0, some(share))))
		case "min", "max":
			rel := "<="
			if rv.r.Op == "max" {
				rel = ">="
			}
			fs.assume(static.Bin(rel, r, v0))
			fs.assume(all(static.Bin(rel, r, share)))
			fs.assume(static.Or(static.Eq(r, v0), some(static.Eq(r, share))))
		case "+":
			if rv.kind == "u64" && fs.c.overflowModeAt(rv.r.OpPos) == overflowOff {
				break // it wraps
			}
			los, his := fs.shareBounds(par, rv)
			for _, l := range los {
				fs.assume(static.Implies(static.Not(empty), static.Bin("<=", static.Bin("+", v0, static.Bin("*", n, l)), r)))
			}
			for _, h := range his {
				fs.assume(static.Implies(static.Not(empty), static.Bin("<=", r, static.Bin("+", v0, static.Bin("*", n, h)))))
			}
		}
		rv.b.ty = rv.shareTy(r)
	}
}

// shareBounds are the bounds of one share that the loop's 'ensures'
// state as conjuncts 'L <= s', 's <= H' (also <, >, >=, ==), where L
// and H do not mention s, the counter or an owned array. They are
// converted after the loop, in its scope.
func (fs *fstate) shareBounds(par *parCtx, rv *redVar) (los, his []static.Term) {
	name := rv.b.name
	usable := func(x syntax.Expr) bool {
		ok := true
		walkExpr(x, func(y syntax.Expr) {
			switch y := y.(type) {
			case *syntax.VarE:
				b := fs.lookupBinding(y.Name)
				if y.Name == name || y.Name == par.s.Var || b != nil && par.owned(b) || strings.HasPrefix(y.Name, "old ") {
					ok = false
				}
			case *syntax.QuantE, *syntax.CallE:
				if c, isCall := y.(*syntax.CallE); !isCall || c.Name == "old" {
					ok = false
				}
			}
		})
		return ok
	}
	isS := func(x syntax.Expr) bool {
		v, ok := x.(*syntax.VarE)
		return ok && v.Name == name
	}
	var conj func(e syntax.Expr)
	conj = func(e syntax.Expr) {
		b, ok := e.(*syntax.BinE)
		if !ok {
			return
		}
		if b.Op == "&&" {
			conj(b.L)
			conj(b.R)
			return
		}
		op, other := b.Op, b.R
		switch {
		case isS(b.L) && usable(b.R):
		case isS(b.R) && usable(b.L):
			other = b.L
			op = map[string]string{"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "=="}[op]
		default:
			return
		}
		t, err := fs.tryConv(other)
		if err || t.Sort() != static.SInt {
			return
		}
		one := static.Int(1)
		switch op {
		case "<=":
			his = append(his, t)
		case "<":
			his = append(his, static.Bin("-", t, one))
		case ">=":
			los = append(los, t)
		case ">":
			los = append(los, static.Bin("+", t, one))
		case "==":
			los, his = append(los, t), append(his, t)
		}
	}
	for _, e := range par.s.Par.Ensures {
		conj(e)
	}
	return los, his
}

// tryConv converts an erased expression, reporting whether that failed.
func (fs *fstate) tryConv(e syntax.Expr) (t static.Term, failed bool) {
	defer func() {
		if r := recover(); r != nil {
			t, failed = nil, true
		}
	}()
	return conv(e, fs.look, nil), false
}
