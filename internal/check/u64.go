package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Unsigned 64-bit integers. A u64 is its own kind of value (TyU64, a C
// uint64_t), not a range of int: 0..2^64 - 1 does not fit int64, so its
// arithmetic must run in unsigned C arithmetic, and a u64 never mixes
// with an int (that would need a conversion C does differently for
// negative ints, or a value an int64 cannot hold). Its index is still an
// ordinary mathematical integer of sort SInt, in 0..2^64 - 1, so
// contracts, invariants and asserts state facts about u64 values with
// the usual operators (they are math there, as for ints).
//
// At run time:
//   - + - * << are proved to stay in 0..2^64 - 1 under the file's
//     overflow mode (an error with 'check', a warning with 'warn'); with
//     'overflow off' the result is what C computes, the term
//     wrap_u64(x op y), so even that mode stays sound;
//   - wrap_u64(e) wraps on purpose: the + - * << on the way down from e
//     (through other + - * <<, which C computes modulo 2^64 exactly)
//     are not checked, and the value is the mathematical one mod 2^64;
//     wrap_u64(i) of an int is its two's complement bits;
//   - / % prove a divisor != 0; & | ^ >> cannot leave the range; ~x is
//     2^64 - 1 - x; shift amounts are proved in 0..63;
//   - to_u64(i) proves i >= 0, to_int(x) proves x <= 2^63 - 1;
//   - an int whose value is a constant >= 0 (a literal, or a name bound
//     to one) is accepted where a u64 is expected; a literal above the
//     largest int (2^63 .. 2^64 - 1, decimal or hex) is a u64.
//
// Erased code (asserts, ghost code, lemma bodies) computes with u64
// values as plain integers, so 'assert a + b <= x' means the sum.

// TyU64 is a u64 equal to Idx (an int term in 0..2^64 - 1).
type TyU64 struct{ Idx static.Term }

func (TyU64) isTy() {}

// u64Elem is the element type of an arr(u64).
var u64Elem = Elem{Kind: syntax.RU64}

// u64RangeText spells the range of a u64 for messages.
const u64RangeText = "0..18446744073709551615"

// u64Range is the range fact of a u64 value x.
func u64Range(x static.Term) static.Term {
	return static.And(static.Bin(">=", x, static.Int(0)), static.Bin("<=", x, static.U64Max))
}

// asU64 gives the value of t where a u64 is expected: a u64's index, or
// an int's when it is a constant >= 0 (C converts it exactly).
func asU64(t Ty) (static.Term, bool) {
	switch t := t.(type) {
	case TyU64:
		return t.Idx, true
	case TyInt:
		if _, ok := static.ConstU64(t.Idx); ok {
			return t.Idx, true
		}
	}
	return nil, false
}

// wantU64 checks that t (the type of e) is a u64 (or a constant int
// >= 0) and gives its value.
func (fs *fstate) wantU64(e syntax.Expr, t Ty) static.Term {
	if _, poisoned := t.(TyErr); poisoned {
		return fs.poisonVar(static.SInt)
	}
	if x, ok := asU64(t); ok {
		return x
	}
	throw(u64Mismatch(e, t))
	return nil
}

// u64Mismatch is the error for a value of type t where a u64 is needed.
func u64Mismatch(e syntax.Expr, t Ty) *diag.Error {
	err := diag.Errorf(e.Info().Pos, "expected u64, found %s", shape(t))
	if _, ok := t.(TyInt); ok {
		if lit, ok := e.(*syntax.UnE); ok && lit.Op == "-" {
			return err.Note("a u64 is never negative; wrap_u64(%s) gives its two's complement bits", srcText(e))
		}
		return err.Note("ints and u64 values do not mix implicitly: convert with to_u64(%s) (proved >= 0) or wrap_u64(%s) (its bits)", srcText(e), srcText(e))
	}
	return err
}

// intOfU64 is the error for a u64 where an int is needed.
func intOfU64(e syntax.Expr) *diag.Error {
	return diag.Errorf(e.Info().Pos, "expected int, found u64").
		Note("ints and u64 values do not mix implicitly: convert with to_int(%s) (proved <= 2^63 - 1)", srcText(e))
}

// wantIndex is wantInt for an array index, which may also be a u64: it
// is proved below the array's length, an int64, so C reads the same
// element (a checked fn's runtime test sees a huge u64 as negative).
func (fs *fstate) wantIndex(e syntax.Expr, t Ty) static.Term {
	if u, ok := t.(TyU64); ok {
		return u.Idx
	}
	return fs.wantInt(e, t)
}

// coerceU64 gives a value of type t (accepted as a u64 by asU64) stored
// as a u64, e.g. 'let x: u64 = 5;': the expression's C type becomes
// uint64_t, so the binding is one.
func coerceU64(e syntax.Expr, t Ty) Ty {
	if _, ok := t.(TyInt); ok {
		if x, ok := asU64(t); ok {
			e.Info().RT = &syntax.RType{Kind: syntax.RU64}
			return TyU64{x}
		}
	}
	return t
}

// u64Literal reports whether e is an integer literal, which takes the
// u64 type from the other operand of a binary operator.
func u64Literal(e syntax.Expr) bool {
	_, ok := e.(*syntax.IntE)
	return ok
}

// isU64 reports whether t is a u64.
func isU64(t Ty) bool {
	_, ok := t.(TyU64)
	return ok
}

// u64Binary checks a binary operator with a u64 operand, at run time.
func (fs *fstate) u64Binary(e *syntax.BinE, lt, rt Ty) Ty {
	if hasErr(lt) || hasErr(rt) {
		switch e.Op {
		case "<", "<=", ">", ">=", "==", "!=":
			return TyBool{fs.fresh("", static.SBool)}
		}
		return TyU64{fs.fresh("", static.SInt)}
	}
	switch e.Op {
	case "<<", ">>", ">>>":
		l := fs.wantU64(e.L, lt)
		k := fs.shiftAmount(e.R, rt)
		fs.proveCheck(static.And(static.Bin(">=", k, static.Int(0)), static.Bin("<", k, static.Int(64))), e.R.Info().Pos,
			fmt.Sprintf("the shift amount %s may be out of range (0..63)", srcText(e.R)), &e.RTShift,
			"C leaves shifts by 64 or more undefined; test the amount first, or mask it: 'k & 63'")
		op := e.Op
		if op == ">>>" {
			op = ">>" // '>>' on a u64 is already logical
		}
		t := static.BitBin(op, l, k)
		if e.Op == "<<" {
			return TyU64{fs.u64Result(e, t, l)}
		}
		fs.assume(u64Range(t)) // true, and not linear for a computed amount
		return TyU64{t}
	}
	l, r := fs.u64Operand(e, e.L, lt, rt), fs.u64Operand(e, e.R, rt, lt)
	switch e.Op {
	case "==":
		return TyBool{static.Eq(l, r)}
	case "!=":
		return TyBool{static.Bin("distinct", l, r)}
	case "<", "<=", ">", ">=":
		return TyBool{static.Bin(e.Op, l, r)}
	case "+", "-", "*":
		return TyU64{fs.u64Result(e, static.Bin(e.Op, l, r), l, r)}
	case "/", "%":
		fs.proveCheck(static.Bin("distinct", r, static.Int(0)), e.R.Info().Pos, "possible division by zero", &e.RTCheck)
		t := static.TruncMod(l, r)
		if e.Op == "/" {
			t = static.TruncDiv(l, r)
		}
		fs.assume(u64Range(t)) // true of C's unsigned division, and not linear
		return TyU64{t}
	case "&", "|", "^":
		t := static.BitBin(e.Op, l, r)
		fs.assume(u64Range(t)) // true of the operator on two u64 values
		return TyU64{t}
	case "&&", "||", "==>":
		errf(e.Pos, "'%s' works on bools, not u64", e.Op)
	}
	errf(e.Pos, "'%s' does not take u64 values", e.Op)
	return nil
}

// u64Operand is the value of operand x (of type t) of a u64 operator
// whose other operand has type other.
func (fs *fstate) u64Operand(e *syntax.BinE, x syntax.Expr, t, other Ty) static.Term {
	if v, ok := asU64(t); ok {
		return v
	}
	if _, ok := t.(TyInt); ok && isU64(other) {
		throw(diag.Errorf(e.Pos, "'%s' on u64 and int: ints and u64 values do not mix implicitly", e.Op).
			Note("convert the int with to_u64(%s) (proved >= 0) or wrap_u64(%s), or the u64 with to_int(x) (proved <= 2^63 - 1)", srcText(x), srcText(x)))
	}
	throw(u64Mismatch(x, t))
	return nil
}

// shiftAmount is the value of a shift amount: an int or a u64.
func (fs *fstate) shiftAmount(e syntax.Expr, t Ty) static.Term {
	if u, ok := t.(TyU64); ok {
		return u.Idx
	}
	return fs.wantInt(e, t)
}

// u64Result is the value of a u64 '+', '-', '*' or '<<' with the
// mathematical result t. Under wrap_u64 (fs.wrapping) it is t itself,
// unchecked: only the wrap reads it. Otherwise the file's overflow mode
// decides: proved (an error or a warning) to be in range, after which
// the range is known; with overflow off, what C computes: t mod 2^64.
func (fs *fstate) u64Result(e *syntax.BinE, t static.Term, operands ...static.Term) static.Term {
	if fs.wrapping[e] {
		return t
	}
	mode := fs.c.overflowModeAt(e.Pos)
	if mode == overflowOff {
		return static.Wrap("wrap_u64", t)
	}
	mark := len(fs.hyps)
	for _, o := range operands {
		fs.assume(u64Range(o)) // runtime u64 values
	}
	var msg string
	if e.Op == "-" {
		msg = "this '-' may go below 0: a u64 has no negative values"
	} else {
		msg = fmt.Sprintf("this '%s' may overflow u64 (above 18446744073709551615)", e.Op)
	}
	wrapNote := fmt.Sprintf("bound the operands with 'requires' or a runtime check, or wrap on purpose: wrap_u64(%s)", srcText(e))
	if mode == overflowWarn {
		fs.warning = true
		fs.prove(u64Range(t), e.Pos, msg,
			"every u64 result should fit in 0..2^64 - 1; this is a warning only because of 'overflow warn' (or --warn-overflow)", wrapNote)
		fs.warning = false
	} else {
		fs.proveOverflow(u64Range(t), e.Pos, msg, &e.RTOverflow, wrapNote)
	}
	fs.hyps = fs.hyps[:mark]
	fs.assume(u64Range(t))
	return t
}

// u64Not checks ~x on a u64: 2^64 - 1 - x.
func (fs *fstate) u64Not(e *syntax.UnE, t TyU64) Ty {
	return TyU64{static.Bin("-", static.U64Max, t.Idx)}
}

var u64Builtins = map[string]bool{"to_u64": true, "wrap_u64": true}

func init() {
	for n := range u64Builtins {
		builtins[n] = true
	}
}

// u64Builtin checks to_u64(i) and wrap_u64(x). Both are pure: erased
// code may use them (to_u64(x) is just x there, nothing is proved).
func (fs *fstate) u64Builtin(e *syntax.CallE) Ty {
	fs.arity(e, 1)
	arg := e.Args[0]
	runtime := !fs.ghost && fs.erased == 0
	if e.Name == "wrap_u64" && runtime {
		fs.markWrapping(arg, true)
		defer fs.markWrapping(arg, false)
	}
	t := fs.infer(arg)
	if _, poisoned := t.(TyErr); poisoned {
		return TyU64{fs.poisonVar(static.SInt)}
	}
	if e.Name == "to_u64" {
		if w, ok := t.(TyI128); ok {
			return TyU64{fs.i128Narrow(e, arg, w, true)} // i128.go
		}
		if isU64(t) && runtime {
			errf(arg.Info().Pos, "to_u64 takes an int, and this is already a u64")
		}
		x := fs.wantInt(arg, wideAsInt(t))
		if runtime {
			fs.proveCheck(static.Bin(">=", x, static.Int(0)), arg.Info().Pos, fmt.Sprintf("%s may be negative, so it is not a u64", srcText(arg)), &e.RTConv,
				fmt.Sprintf("test it first, or take its two's complement bits with wrap_u64(%s)", srcText(arg)))
			fs.assume(static.Bin("<=", x, static.Int(maxInt64))) // a runtime int
		}
		return TyU64{x}
	}
	if u, ok := t.(TyU64); ok {
		if be, ok := arg.(*syntax.BinE); ok && fs.wrapRing(be) {
			return TyU64{static.Wrap("wrap_u64", u.Idx)}
		}
		return u // a u64 is in range already
	}
	return TyU64{static.Wrap("wrap_u64", fs.wantInt(arg, t))}
}

// wrapRing reports whether a u64 operator is computed modulo 2^64 by C
// under wrap_u64: '+', '-', '*' and '<<'.
func (fs *fstate) wrapRing(e *syntax.BinE) bool {
	switch e.Op {
	case "+", "-", "*", "<<":
		return true
	}
	return false
}

// markWrapping marks (or unmarks) the operators under wrap_u64 whose
// results C computes modulo 2^64: + - * << and, through them, their
// operands (the left one of a shift) that are such operators too. An
// int operator is never affected (int arithmetic is checked as usual).
func (fs *fstate) markWrapping(e syntax.Expr, on bool) {
	be, ok := e.(*syntax.BinE)
	if !ok || !fs.wrapRing(be) {
		return
	}
	if on {
		if fs.wrapping == nil {
			fs.wrapping = map[*syntax.BinE]bool{}
		}
		fs.wrapping[be] = true
	} else {
		delete(fs.wrapping, be)
	}
	fs.markWrapping(be.L, on)
	if be.Op != "<<" {
		fs.markWrapping(be.R, on)
	}
}

// u64ToInt checks to_int(x) on a u64: proved <= 2^63 - 1 (an int64).
func (fs *fstate) u64ToInt(e *syntax.CallE, arg syntax.Expr, t TyU64) Ty {
	if !fs.ghost && fs.erased == 0 {
		fs.proveCheck(static.Bin("<=", t.Idx, static.Int(maxInt64)), arg.Info().Pos,
			fmt.Sprintf("%s may be above the largest int (2^63 - 1)", srcText(arg)), &e.RTConv,
			"test it first (x <= 9223372036854775807), or keep the bits you need: to_int(x >> 1), to_int(x & 0xffff_ffff)")
	}
	return TyInt{Idx: t.Idx}
}

// u64Static converts to_u64(x), to_i128(x) and wrap_u64(x) in a static
// expression (conv): the first two are x, wrap_u64(x) the exact reduction. ok is false
// for other names.
func u64Static(e *syntax.CallE, look lookupFn, implicit implicitFn) (static.Term, bool) {
	if !u64Builtins[e.Name] && e.Name != "to_i128" || len(e.Args) != 1 {
		return nil, false
	}
	if _, user := look(e.Name); user {
		return nil, false
	}
	x := conv(e.Args[0], look, implicit)
	wantSort(e.Args[0], x, static.SInt)
	if e.Name != "wrap_u64" {
		return x, true
	}
	return static.Wrap(e.Name, x), true
}
