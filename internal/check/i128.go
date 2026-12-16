package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Signed 128-bit integers. An i128 is its own kind of value (TyI128, a C
// __int128), as a u64 is (u64.go): it holds products of two ints, which
// an int64 does not, and never mixes with an int implicitly, so the
// width of every operation is seen in the source. Its index is an
// ordinary mathematical integer of sort SInt, in -2^127..2^127 - 1, so
// contracts and asserts compute with it as with ints.
//
// At run time:
//   - + - * and unary - are proved to stay in range under the file's
//     overflow mode; with 'overflow off' the result is what C computes,
//     the term wrap_i128(x op y), so even that mode stays sound (cgen
//     computes in unsigned __int128, which wraps);
//   - / % truncate like an int's; the divisor is proved != 0 and the
//     quotient in range (-2^127 / -1 is not);
//   - to_i128(x) takes an int or a u64 and always fits; to_int(w) and
//     to_u64(w) are proved to fit;
//   - an int whose value is a constant (a literal, or a name bound to
//     one) is accepted where an i128 is expected, and a literal above
//     the largest int is an i128 there.
//
// There are no bit operators and no shifts. Literals end at 2^64 - 1: a
// larger constant is written as a product.

// TyI128 is an i128 equal to Idx (an int term in -2^127..2^127 - 1).
type TyI128 struct{ Idx static.Term }

func (TyI128) isTy() {}

// i128Elem is the element type of an arr(i128).
var i128Elem = Elem{Kind: syntax.RI128}

// i128RangeText spells the range of an i128 for messages.
const i128RangeText = "-2^127..2^127 - 1"

const i128Mix = "ints and i128 values do not mix implicitly: "

// i128Range is the range fact of an i128 value x.
func i128Range(x static.Term) static.Term {
	return static.And(static.Bin(">=", x, static.I128Min), static.Bin("<=", x, static.I128Max))
}

// asI128 gives the value of t where an i128 is expected: an i128's
// index, or an int's when it is a constant (C converts it exactly).
func asI128(t Ty) (static.Term, bool) {
	switch t := t.(type) {
	case TyI128:
		return t.Idx, true
	case TyInt:
		if _, ok := static.ConstBig(t.Idx); ok {
			return t.Idx, true
		}
	}
	return nil, false
}

// isI128 reports whether t is an i128.
func isI128(t Ty) bool {
	_, ok := t.(TyI128)
	return ok
}

// wantI128 checks that t (the type of e) is an i128 (or a constant int)
// and gives its value.
func (fs *fstate) wantI128(e syntax.Expr, t Ty) static.Term {
	if _, poisoned := t.(TyErr); poisoned {
		return fs.poisonVar(static.SInt)
	}
	if x, ok := asI128(t); ok {
		return x
	}
	throw(i128Mismatch(e, t))
	return nil
}

// i128Mismatch is the error for a value of type t where an i128 is
// needed.
func i128Mismatch(e syntax.Expr, t Ty) *diag.Error {
	err := diag.Errorf(e.Info().Pos, "expected i128, found %s", shape(t))
	switch t.(type) {
	case TyInt, TyU64:
		return err.Note("convert with %s", widened(e))
	}
	return err
}

// widened spells the conversion of the int expression e to an i128: of
// a product, each factor, since an int product overflows first.
func widened(e syntax.Expr) string {
	if b, ok := e.(*syntax.BinE); ok && (b.Op == "+" || b.Op == "-" || b.Op == "*") {
		return widenedOperand(b.L) + " " + b.Op + " " + widenedOperand(b.R)
	}
	return "to_i128(" + srcText(e) + ")"
}

func widenedOperand(e syntax.Expr) string {
	if b, ok := e.(*syntax.BinE); ok && (b.Op == "+" || b.Op == "-" || b.Op == "*") {
		return "(" + widened(b) + ")"
	}
	if _, ok := e.(*syntax.IntE); ok {
		return srcText(e)
	}
	return "to_i128(" + srcText(e) + ")"
}

// intOfI128 is the error for an i128 where an int is needed.
func intOfI128(e syntax.Expr) *diag.Error {
	return diag.Errorf(e.Info().Pos, "expected int, found i128").
		Note(i128Mix+"convert with to_int(%s) (proved to fit)", srcText(e))
}

// wideOf gives the index of a u64 or an i128.
func wideOf(t Ty) (static.Term, bool) {
	switch t := t.(type) {
	case TyU64:
		return t.Idx, true
	case TyI128:
		return t.Idx, true
	}
	return nil, false
}

// wideAsInt is t with a u64 or an i128 read as the int it equals (erased
// code).
func wideAsInt(t Ty) Ty {
	if x, ok := wideOf(t); ok {
		return TyInt{Idx: x}
	}
	return t
}

// coerceI128 gives a value of type t (accepted as an i128 by asI128)
// stored as one, e.g. 'let x: i128 = 5;': the expression's C type
// becomes __int128, so the binding is one.
func coerceI128(e syntax.Expr, t Ty) Ty {
	if _, ok := t.(TyInt); ok {
		if x, ok := asI128(t); ok {
			e.Info().RT = &syntax.RType{Kind: syntax.RI128}
			return TyI128{x}
		}
	}
	return t
}

// coerceWide is coerceU64 or coerceI128, as the wanted type says.
func coerceWide(want Ty, e syntax.Expr, t Ty) Ty {
	switch want.(type) {
	case TyU64:
		return coerceU64(e, t)
	case TyI128:
		return coerceI128(e, t)
	}
	return t
}

// coerceAnnot is coerceWide for a written type.
func coerceAnnot(want syntax.TypeExpr, e syntax.Expr, t Ty) Ty {
	switch want.(type) {
	case *syntax.TU64:
		return coerceU64(e, t)
	case *syntax.TI128:
		return coerceI128(e, t)
	}
	return t
}

// signedLiteral reports whether e is an integer literal or a negated
// one.
func signedLiteral(e syntax.Expr) bool {
	if u, ok := e.(*syntax.UnE); ok && u.Op == "-" {
		e = u.X
	}
	_, ok := e.(*syntax.IntE)
	return ok
}

// i128Binary checks a binary operator with an i128 operand, at run time.
func (fs *fstate) i128Binary(e *syntax.BinE, lt, rt Ty) Ty {
	if hasErr(lt) || hasErr(rt) {
		switch e.Op {
		case "<", "<=", ">", ">=", "==", "!=":
			return TyBool{fs.fresh("", static.SBool)}
		}
		return TyI128{fs.fresh("", static.SInt)}
	}
	if static.BitOps[e.Op] {
		throw(diag.Errorf(e.Pos, "'%s' does not take i128 values: an i128 has no bit operators", e.Op).
			Note("divide or multiply by a power of two, or convert with to_int(x) or to_u64(x) (proved to fit)"))
	}
	l, r := fs.i128Operand(e, e.L, lt, rt), fs.i128Operand(e, e.R, rt, lt)
	switch e.Op {
	case "==":
		return TyBool{static.Eq(l, r)}
	case "!=":
		return TyBool{static.Bin("distinct", l, r)}
	case "<", "<=", ">", ">=":
		return TyBool{static.Bin(e.Op, l, r)}
	case "+", "-", "*":
		return TyI128{fs.i128Result(e.Pos, e.Op, &e.RTOverflow, static.Bin(e.Op, l, r), l, r)}
	case "/", "%":
		fs.proveCheck(static.Bin("distinct", r, static.Int(0)), e.R.Info().Pos, "possible division by zero", &e.RTCheck)
		q := static.TruncDiv(l, r)
		// -2^127 / -1 is the only quotient out of range (and C makes
		// -2^127 % -1 undefined too).
		w := fs.i128Result(e.Pos, e.Op, &e.RTOverflow, q, l, r)
		if e.Op == "/" {
			return TyI128{w}
		}
		t := static.TruncMod(l, r)
		fs.assume(i128Range(t)) // true of the remainder, and not linear
		return TyI128{t}
	}
	errf(e.Pos, "'%s' works on bools, not i128", e.Op)
	return nil
}

// i128Operand is the value of operand x (of type t) of an i128 operator
// whose other operand has type other.
func (fs *fstate) i128Operand(e *syntax.BinE, x syntax.Expr, t, other Ty) static.Term {
	if v, ok := asI128(t); ok {
		return v
	}
	switch t.(type) {
	case TyInt, TyU64:
		if isI128(other) {
			l, r := shape(t), "i128"
			if x == e.R {
				l, r = r, l
			}
			throw(diag.Errorf(e.Pos, "'%s' on %s and %s: the two do not mix implicitly", e.Op, l, r).
				Note("convert the %s with %s, which always fits", shape(t), widened(x)))
		}
	}
	throw(i128Mismatch(x, t))
	return nil
}

// i128Result is the value of an i128 operator with the mathematical
// result t, as the file's overflow mode decides: proved (an error or a
// warning) to be in range, after which the range is known; with
// overflow off, what C computes: t wrapped to 128 bits.
func (fs *fstate) i128Result(pos diag.Pos, op string, flag *bool, t static.Term, operands ...static.Term) static.Term {
	mode := fs.c.overflowModeAt(pos)
	if mode == overflowOff {
		return static.Wrap("wrap_i128", t)
	}
	mark := len(fs.hyps)
	for _, o := range operands {
		fs.assume(i128Range(o)) // runtime i128 values
	}
	fs.assumeRuntimeInts()
	msg := fmt.Sprintf("this '%s' may overflow i128", op)
	fix := "bound the operands with 'requires' or a runtime check"
	if mode == overflowWarn {
		fs.warning = true
		fs.prove(i128Range(t), pos, msg,
			"every i128 result should fit in -2^127..2^127 - 1; this is a warning only because of 'overflow warn' (or --warn-overflow)", fix)
		fs.warning = false
	} else {
		fs.proveOverflow(i128Range(t), pos, msg, flag, "every i128 result must fit in -2^127..2^127 - 1", fix)
	}
	fs.hyps = fs.hyps[:mark]
	fs.assume(i128Range(t))
	return t
}

func init() { builtins["to_i128"] = true }

// i128Builtin checks to_i128(x) of an int or a u64. It is pure: erased
// code may use it (to_i128(x) is just x there).
func (fs *fstate) i128Builtin(e *syntax.CallE) Ty {
	fs.arity(e, 1)
	arg := e.Args[0]
	runtime := !fs.ghost && fs.erased == 0
	if runtime {
		fs.widening = append(fs.widening, arg)
		defer func() { fs.widening = fs.widening[:len(fs.widening)-1] }()
	}
	t := fs.infer(arg)
	switch t := t.(type) {
	case TyErr:
		return TyI128{fs.poisonVar(static.SInt)}
	case TyI128:
		if runtime {
			errf(arg.Info().Pos, "to_i128 takes an int or a u64, and this is already an i128")
		}
		return t
	case TyU64:
		return TyI128{t.Idx}
	}
	x := fs.wantInt(arg, t)
	if runtime {
		fs.assume(inInt64(x)) // a runtime int
	}
	return TyI128{x}
}

// widenNote is the advice for an int operator at pos that may overflow
// right under a to_i128: widen before computing, not after ("" elsewhere).
func (fs *fstate) widenNote(pos diag.Pos) string {
	if len(fs.widening) == 0 {
		return ""
	}
	e, ok := fs.widening[len(fs.widening)-1].(*syntax.BinE)
	if !ok || e.Pos != pos || e.Op == "/" || e.Op == "%" {
		return ""
	}
	return "the result is computed as an int before to_i128 sees it; widen the operands instead: " + widened(e)
}

// i128Narrow checks to_int(x) and to_u64(x) on an i128: proved to fit.
func (fs *fstate) i128Narrow(e *syntax.CallE, arg syntax.Expr, t TyI128, u64 bool) static.Term {
	if !fs.ghost && fs.erased == 0 {
		fit, what := inInt64(t.Idx), "an int (-2^63..2^63 - 1)"
		if u64 {
			fit, what = u64Range(t.Idx), "a u64 (0..2^64 - 1)"
		}
		mark := len(fs.hyps)
		fs.assumeRuntimeInts() // 'w <= a' for an int a is enough
		fs.proveCheck(fit, arg.Info().Pos, fmt.Sprintf("%s may not fit in %s", srcText(arg), what), &e.RTConv,
			"bound the value with 'requires', or test it first with an 'if'")
		fs.hyps = fs.hyps[:mark]
		fs.assume(fit)
	}
	return t.Idx
}
