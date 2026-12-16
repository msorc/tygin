package static

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

// Floats (C doubles) as static terms.
//
// The solver does not see IEEE binary64 itself: Z3's FloatingPoint
// theory bit-blasts every operation, and on our measurements (DESIGN.md)
// one multiplication or division of two unknown doubles already takes
// seconds or times out, even when a NaN would refute the goal at once.
// Instead a float is a value of the datatype
//
//	TgF = tgf_num(val: Real) | tgf_inf(pos: Bool) | tgf_nan
//
// (both zeros are tgf_num(0)), comparisons are IEEE's (anything with NaN
// is false, -inf < numbers < +inf, == is numeric so NaN != NaN), and an
// operation on two numbers is the exact real result passed through
// tgf_round, an uninterpreted function standing for round-to-nearest-
// even. tgf_round gets, for each application in a query, only facts that
// are true of the real rounding (floatFacts): never NaN; finite exactly
// below the overflow threshold, infinite with the sign of its argument
// above it; monotone between any two applications; a fixed point at
// every double the query mentions (literals and float variables, whose
// values are doubles): a <= d ==> round(a) <= d; and exact on integers
// of magnitude up to 2^53. A subtraction a - b of two numbers also gets
// "a result of 0 means a == b" (floatSubFact). So rounding errors are never assumed away,
// yet signs, bounds, clamping and small integer arithmetic go through,
// and everything is linear unless the program multiplies two unknowns.
//
// Infinities and NaN follow IEEE (inf - inf, 0 * inf, 0 / 0, inf / inf
// are NaN; x / 0 for x != 0 is an infinity whose sign depends on the sign
// of the zero, so the model knows it only when the divisor is written as
// a literal zero: LitZeroDiv). sqrt is NaN below 0
// and otherwise some value tgf_rsqrt(v) with its own facts (0 and 1 are
// fixed, monotone, between 1 and v, never negative); floor, ceil, round,
// fabs, negation and to_int are exact. pow, exp, log, sin, ... (whose C
// results are not correctly rounded) give fresh values, of which sin,
// cos and atan2 have their range (LibmRange). x % y (C's fmod) is the
// uninterpreted tgf_fmod(x, y), one function for both widths (fmod is
// exact, so an f32 remainder is the double one), with the facts of
// fmodFacts for each application: NaN exactly when x is not finite or y
// is NaN or 0, else smaller than y and no larger than x in magnitude,
// with the sign of x, and x itself when |x| < |y|. When an application
// is under a quantifier, the same facts are one axiom with the pattern
// tgf_fmod(x, y), so they hold of the solver's instances too.

// SFloat is the sort of a float value; SF32 that of an f32 (a C float,
// IEEE binary32). Both are TgF values in the solver: they differ in the
// rounding function their operations go through (fwidth).
const (
	SFloat Sort = 100
	SF32   Sort = 101
)

// IsFloatSort reports whether s is SFloat or SF32.
func IsFloatSort(s Sort) bool { return s == SFloat || s == SF32 }

// FloatC is a float literal: exactly the double V, as C reads it; with
// W32, an f32 literal: V is a binary32 value.
type FloatC struct {
	V    float64
	Text string // as written, for messages ("" prints V)
	W32  bool
}

func (c FloatC) Sort() Sort {
	if c.W32 {
		return SF32
	}
	return SFloat
}
func (c FloatC) String() string {
	if c.Text != "" {
		return c.Text
	}
	if c.V == 0 && math.Signbit(c.V) { // matters in 'x / -0.0'
		return "-" + FloatC{W32: c.W32}.String()
	}
	if math.IsNaN(c.V) || math.IsInf(c.V, 0) { // as the built-ins that make them
		s := "nan"
		if math.IsInf(c.V, 0) {
			s = "inf"
		}
		if c.W32 {
			s += "_f32"
		}
		if math.IsInf(c.V, -1) {
			return "-" + s + "()"
		}
		return s + "()"
	}
	if c.W32 {
		return FormatF32(c.V) + "f32"
	}
	return FormatFloat(c.V)
}
func (c FloatC) SMT() string { return floatSMT(c.V) }

// Float is the literal v (text is its spelling, or "").
func Float(v float64, text string) Term { return FloatC{V: v, Text: text} }

// F32 is the f32 literal v (a binary32 value; text is its spelling, or "").
func F32(v float32, text string) Term { return FloatC{V: float64(v), Text: text, W32: true} }

// FormatFloat prints v like Tygin's print: shortest round trip, with
// ".0" on integral values, and inf, -inf, nan.
func FormatFloat(v float64) string {
	switch {
	case math.IsNaN(v):
		return "nan"
	case math.IsInf(v, 1):
		return "inf"
	case math.IsInf(v, -1):
		return "-inf"
	}
	if v == 0 {
		return "0.0" // and -0.0: the static value has no sign of zero
	}
	s := strconv.FormatFloat(v, 'g', -1, 64)
	if !strings.ContainsAny(s, ".eEn") {
		s += ".0"
	}
	return s
}

// FormatF32 prints the binary32 value v like Tygin's print of an f32:
// the shortest decimal that reads back as the same f32, all digits
// below 1e16 (16777216.0, not 1.6777216e+07).
func FormatF32(v float64) string {
	if math.IsNaN(v) || math.IsInf(v, 0) || v == 0 {
		return FormatFloat(v)
	}
	s := strconv.FormatFloat(v, 'g', -1, 32)
	if math.Abs(v) >= 1 && math.Abs(v) < 1e16 {
		s = strconv.FormatFloat(v, 'f', -1, 32)
	}
	if !strings.ContainsAny(s, ".eEn") {
		s += ".0"
	}
	return s
}

// floatSMT spells the double v as a TgF value.
func floatSMT(v float64) string {
	switch {
	case math.IsNaN(v):
		return "tgf_nan"
	case math.IsInf(v, 1):
		return "(tgf_inf true)"
	case math.IsInf(v, -1):
		return "(tgf_inf false)"
	}
	return "(tgf_num " + realSMT(new(big.Rat).SetFloat64(v)) + ")"
}

// realSMT spells an exact rational as an SMT Real.
func realSMT(r *big.Rat) string {
	neg := r.Sign() < 0
	a := new(big.Rat).Abs(r)
	s := a.Num().String() + ".0"
	if !a.IsInt() {
		s = "(/ " + s + " " + a.Denom().String() + ".0)"
	}
	if neg {
		return "(- " + s + ")"
	}
	return s
}

// floatOps maps each float operator to its result sort.
var floatOps = map[string]Sort{
	"f+": SFloat, "f-": SFloat, "f*": SFloat, "f/": SFloat, "f%": SFloat, "fneg": SFloat,
	"sqrt": SFloat, "fabs": SFloat, "floor": SFloat, "ceil": SFloat, "round": SFloat,
	"to_float": SFloat, "to_f32": SF32, "to_int": SInt,
	"f<": SBool, "f<=": SBool, "f>": SBool, "f>=": SBool, "f==": SBool,
	"is_nan": SBool, "is_finite": SBool,
}

// floatSort is the sort of a float operator application: an arithmetic
// operation or math function has its operand's width.
func floatSort(a *App) Sort {
	s := floatOps[a.Op]
	if s == SFloat && a.Op != "to_float" {
		return a.Args[0].Sort()
	}
	return s
}

// IsFloatOp reports whether op is a float operator.
func IsFloatOp(op string) bool {
	_, ok := floatOps[op]
	return ok
}

// FloatCalls are the float functions with a static meaning (they are
// written as calls: sqrt(x), to_int(x), is_nan(x), ...).
var FloatCalls = map[string]bool{
	"sqrt": true, "fabs": true, "floor": true, "ceil": true, "round": true,
	"to_float": true, "to_f32": true, "to_int": true, "is_nan": true, "is_finite": true,
	"float_from_bits": true, "f32_from_bits": true,
}

// FloatFromBits is the float (an f32 with w32) that the bits b store: an
// uninterpreted function of b. Equal bits give equal floats; the model
// has one zero and one NaN, which several bit patterns store, so nothing
// is said of the way back.
func FloatFromBits(b Term, w32 bool) Term {
	if w32 {
		return &UF{Name: "tgf32_from_bits", Display: "f32_from_bits", ArgSorts: []Sort{SInt}, Ret: SF32, Args: []Term{b}}
	}
	return &UF{Name: "tgf_from_bits", Display: "float_from_bits", ArgSorts: []Sort{SInt}, Ret: SFloat, Args: []Term{b}}
}

// FBin builds x op y for op one of + - * / < <= > >= == != on floats.
// For "/", dz is the sign an infinite quotient by zero takes (a fresh
// bool at run time, FloatDivZero in a static expression, LitZeroDiv for a
// divisor written as a literal zero in either). Literals fold
// exactly (Go's float64 arithmetic is IEEE round-to-nearest-even; an f32
// result is the double result rounded to binary32, which for + - * / of
// binary32 operands is the correctly rounded result, since 53 >= 2*24+2).
func FBin(op string, x, y, dz Term) Term {
	a, aok := x.(FloatC)
	b, bok := y.(FloatC)
	if aok && bok && a.W32 == b.W32 {
		res := func(v float64) Term {
			if a.W32 {
				return FloatC{V: float64(float32(v)), W32: true}
			}
			return FloatC{V: v}
		}
		switch op {
		case "+":
			return res(float64(a.V + b.V))
		case "-":
			return res(float64(a.V - b.V))
		case "*":
			return res(float64(a.V * b.V))
		case "/":
			if b.V != 0 {
				return res(float64(a.V / b.V))
			}
			// b.V's own sign says nothing (a term equal to 0 may stand for
			// either zero): only a known dz does.
			if pos, ok := dz.(BoolC); ok {
				switch {
				case a.V == 0 || math.IsNaN(a.V):
					return res(math.NaN())
				case pos.V:
					return res(math.Inf(1))
				}
				return res(math.Inf(-1))
			}
		case "<":
			return BoolC{a.V < b.V}
		case "<=":
			return BoolC{a.V <= b.V}
		case ">":
			return BoolC{a.V > b.V}
		case ">=":
			return BoolC{a.V >= b.V}
		case "==":
			return BoolC{a.V == b.V}
		case "!=":
			return BoolC{a.V != b.V}
		}
	}
	switch op {
	case "!=":
		return Not(&App{Op: "f==", Args: []Term{x, y}})
	case "/":
		return &App{Op: "f/", Args: []Term{x, y, dz}}
	}
	return &App{Op: "f" + op, Args: []Term{x, y}}
}

// FMod is x % y on floats (or f32s): C's fmod, the remainder x - n * y
// for the n that x / y truncates to. It is exact, so two literals fold
// (Go's math.Mod is fmod, and the remainder of two f32s is one).
func FMod(x, y Term) Term {
	a, aok := x.(FloatC)
	b, bok := y.(FloatC)
	if aok && bok && a.W32 == b.W32 {
		return FloatC{V: math.Mod(a.V, b.V), W32: a.W32}
	}
	return &App{Op: "f%", Args: []Term{x, y}}
}

// fmodFacts are true facts about r = tgf_fmod(x, y) (in SMT).
func fmodFacts(x, y string) []string {
	r := fmt.Sprintf("(tgf_fmod %s %s)", x, y)
	abs := func(t string) string { return "(tgf_f_fabs " + t + ")" }
	num := "(not ((_ is tgf_nan) " + r + "))"
	return []string{
		fmt.Sprintf("(= ((_ is tgf_nan) %s) (or (not ((_ is tgf_num) %s)) ((_ is tgf_nan) %s) (tgf_zero %s)))", r, x, y, y),
		fmt.Sprintf("(=> %s (and (tgf_lt %s %s) (tgf_le %s %s)))", num, abs(r), abs(y), abs(r), abs(x)),
		fmt.Sprintf("(=> (and %s (tgf_le (tgf_num 0.0) %s)) (tgf_le (tgf_num 0.0) %s))", num, x, r),
		fmt.Sprintf("(=> (and %s (tgf_le %s (tgf_num 0.0))) (tgf_le %s (tgf_num 0.0)))", num, x, r),
		fmt.Sprintf("(=> (and %s (tgf_lt %s %s)) (tgf_eq %s %s))", num, abs(x), abs(y), r, x),
	}
}

// FloatDivZero is the sign of x / y when y is a zero, in a static
// expression: some fixed bool for x and y (the program's own divisions
// use a fresh one each, since the sign of a zero is not in the model).
func FloatDivZero(x, y Term) Term {
	return &UF{Name: "tgf_dz", Display: "sign_of_div_by_zero", ArgSorts: []Sort{x.Sort(), y.Sort()}, Ret: SBool, Args: []Term{x, y}}
}

// LitZeroDiv is the sign of x / 0.0 (of x / -0.0 with neg) for a divisor
// that is a zero of known sign: the sign of x, or its opposite. A zero or
// NaN x gives NaN whatever the bool. The caller must know the sign from
// the program text, never from a term, which both zeros share.
func LitZeroDiv(x Term, neg bool) Term {
	zero := FloatC{W32: x.Sort() == SF32}
	if neg {
		return FBin("<", x, zero, nil)
	}
	return FBin("<", zero, x, nil)
}

// FCall applies a float function of FloatCalls (or "fneg"). An f32
// operand gives an f32 result (but to_float widens it, exactly).
func FCall(op string, x Term) Term {
	if c, ok := x.(FloatC); ok {
		same := func(v float64) Term { return FloatC{V: v, W32: c.W32} }
		switch op {
		case "fneg":
			return same(-c.V)
		case "fabs":
			return same(math.Abs(c.V))
		case "floor":
			return same(math.Floor(c.V))
		case "ceil":
			return same(math.Ceil(c.V))
		case "round":
			return same(math.Round(c.V)) // half away from zero, as C
		case "sqrt":
			if c.W32 { // double rounding is innocuous for sqrt (53 >= 2*24+2)
				return same(float64(float32(math.Sqrt(c.V))))
			}
			return same(math.Sqrt(c.V)) // correctly rounded, as C
		case "to_float":
			if c.W32 {
				return FloatC{V: c.V} // exact
			}
		case "to_f32":
			if !c.W32 && !math.IsNaN(c.V) && math.Abs(c.V) <= math.MaxFloat32 {
				return FloatC{V: float64(float32(c.V)), W32: true}
			}
		case "is_nan":
			return BoolC{math.IsNaN(c.V)}
		case "is_finite":
			return BoolC{!math.IsNaN(c.V) && !math.IsInf(c.V, 0)}
		}
	}
	if c, ok := x.(IntC); ok && op == "to_float" {
		return FloatC{V: float64(c.V)} // round to nearest even, as C's (double)
	}
	if c, ok := x.(IntC); ok && op == "to_f32" {
		return FloatC{V: float64(float32(c.V)), W32: true} // as C's (float)
	}
	return &App{Op: op, Args: []Term{x}}
}

// LibmRange is what is known of r, the result of the C library's sin,
// cos or atan2 (of double or float, by args[0]'s sort): a fact the
// checker assumes about the fresh value the call gives. It is nil for
// other functions (tan is unbounded, and nothing is said of it).
//
//   - sin(x), cos(x) are NaN exactly when x is infinite or NaN (C Annex
//     F), and otherwise in [-1, 1];
//   - atan2(y, x) is NaN exactly when an argument is, and otherwise in
//     [-P, P], P the value of pi rounded to the width. For f32, P is
//     above pi, and atan2f can return it.
//
// No libm promises these bounds formally (IEEE 754 does not require
// correctly rounded results for them), so the generated C enforces them:
// tl_sin, tl_atan2, ... clamp what libm returns (cgen/float.go), which
// does nothing with glibc.
func LibmRange(op string, r Term, args []Term) Term {
	w32 := args[0].Sort() == SF32
	lit := func(v float64) Term {
		if w32 {
			return F32(float32(v), "")
		}
		return Float(v, "")
	}
	within := func(b float64) Term {
		return And(FBin("<=", lit(-b), r, nil), FBin("<=", r, lit(b), nil))
	}
	switch op {
	case "sin", "cos":
		fin := FCall("is_finite", args[0])
		return And(Or(Not(fin), within(1)), Or(fin, FCall("is_nan", r)))
	case "atan2":
		nan := Or(FCall("is_nan", args[0]), FCall("is_nan", args[1]))
		return And(Or(Not(nan), FCall("is_nan", r)), Or(nan, within(math.Pi)))
	}
	return nil
}

// floatSubFact is the fact about r, the rounding of a = x - y for two
// values x and y of one width (x, y, a in SMT): if both are numbers and
// r is 0, then a is 0, that is x == y. It holds because of gradual
// underflow: the difference of two doubles is a multiple of the
// smallest subnormal, so a nonzero one does not round to 0 (likewise
// for f32s). With monotonicity and the fixed point at 0 it gives a < b
// ==> a - b < 0. It is not true of the rounding of an arbitrary real
// (1e-200 * 1e-200 rounds to 0), so it is attached to subtractions
// alone. It assumes no flush-to-zero: the C is built without
// -ffast-math.
func floatSubFact(x, y, a, r string) string {
	return fmt.Sprintf("(=> (and ((_ is tgf_num) %s) ((_ is tgf_num) %s) (= %s (tgf_num 0.0))) (= %s 0.0))", x, y, r, a)
}

// fwidth is what differs between doubles and f32s in the model: the
// rounding function, the bounds of a finite value and of rounding, and
// the sqrt function.
type fwidth struct {
	round, rsqrt string // uninterpreted functions
	close        string // the error bound of a finite rounding (prelude)
	closeSum     string // the error bound of a finite sum (prelude)
	isVal        string // a TgF value of this width (prelude)
	overflowAt   string // reals of at least this magnitude round to infinities
	exactIntMax  string // integers up to this magnitude are exact
	sqrtMax      string // a bound on the root of any finite value
}

var (
	width64 = &fwidth{"tgf_round", "tgf_rsqrt", "tgf_close", "tgf_close_sum", "tgf_double", overflowAt, exactIntMax,
		realSMT(new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), 512)))}
	width32 = &fwidth{"tgf32_round", "tgf32_rsqrt", "tgf32_close", "tgf32_close_sum", "tgf_single",
		realSMT(new(big.Rat).Sub(new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), 128)), new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), 103)))),
		"16777216.0", // 2^24
		realSMT(new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), 64)))}
)

// widthOf is the width of a float sort.
func widthOf(s Sort) *fwidth {
	if s == SF32 {
		return width32
	}
	return width64
}

// roundWidth is the width of the rounding a float operation does (nil
// for one that does not round: to_float of an f32 is exact).
func roundWidth(t *App) *fwidth {
	switch t.Op {
	case "to_float":
		if t.Args[0].Sort() == SF32 {
			return nil
		}
		return width64
	case "to_f32":
		return width32
	}
	return widthOf(t.Args[0].Sort())
}

func init() {
	floatPrelude = append(floatPrelude, roundedMacros("tgf_round")[:4]...) // no narrowing to a double
	f32Prelude = append(f32Prelude, roundedMacros("tgf32_round")...)
}

// roundedOps names the macros of the rounded operations.
var roundedOps = map[string]string{"f+": "add", "f-": "sub", "f*": "mul"}

// roundedMacros defines, for the rounding function round, the operations
// that use it: round_add, round_sub, round_mul, round_div (each of a
// rounding of the exact result, as roundArg spells it) and round_narrow.
func roundedMacros(round string) []string {
	r := func(op string) string { return "(" + round + " (" + op + " (tgf_val x) (tgf_val y)))" }
	return []string{
		"(define-fun " + round + "_add ((x TgF) (y TgF)) TgF (tgf_add x y " + r("+") + "))",
		"(define-fun " + round + "_sub ((x TgF) (y TgF)) TgF (tgf_add x (tgf_neg y) " + r("-") + "))",
		"(define-fun " + round + "_mul ((x TgF) (y TgF)) TgF (tgf_mul x y " + r("*") + "))",
		"(define-fun " + round + "_div ((x TgF) (y TgF) (dz Bool)) TgF (tgf_div x y " + r("/") + " dz))",
		"(define-fun " + round + "_narrow ((x TgF)) TgF (tgf_narrow x (" + round + " (tgf_val x))))",
	}
}

// floatSMTApp spells a float operator application.
func (a *App) floatSMT() string {
	arg := func(i int) string { return a.Args[i].SMT() }
	val := func(i int) string { return "(tgf_val " + arg(i) + ")" }
	switch a.Op {
	case "f+", "f-", "f*", "f/", "to_float", "to_f32":
		w := roundWidth(a)
		if w == nil {
			return arg(0) // to_float of an f32: the same value
		}
		// Through the macros of roundedOps, which name each operand once:
		// spelled out, an operand is also inside the rounding's argument,
		// and the text doubled with each level of an expression.
		switch a.Op {
		case "f+", "f-", "f*":
			return fmt.Sprintf("(%s_%s %s %s)", w.round, roundedOps[a.Op], arg(0), arg(1))
		case "f/":
			return fmt.Sprintf("(%s_div %s %s %s)", w.round, arg(0), arg(1), arg(2))
		}
		if a.Args[0].Sort() == SInt {
			return "(" + w.round + " " + roundArg(a) + ")"
		}
		return fmt.Sprintf("(%s_narrow %s)", w.round, arg(0)) // to_f32 of a float
	case "fneg":
		return "(tgf_neg " + arg(0) + ")"
	case "f%":
		return fmt.Sprintf("(tgf_fmod %s %s)", arg(0), arg(1))
	case "sqrt":
		return fmt.Sprintf("(tgf_sqrt %s (%s %s))", arg(0), widthOf(a.Args[0].Sort()).rsqrt, val(0))
	case "f<":
		return fmt.Sprintf("(tgf_lt %s %s)", arg(0), arg(1))
	case "f<=":
		return fmt.Sprintf("(tgf_le %s %s)", arg(0), arg(1))
	case "f>":
		return fmt.Sprintf("(tgf_lt %s %s)", arg(1), arg(0))
	case "f>=":
		return fmt.Sprintf("(tgf_le %s %s)", arg(1), arg(0))
	case "f==":
		return fmt.Sprintf("(tgf_eq %s %s)", arg(0), arg(1))
	}
	return "(tgf_f_" + a.Op + " " + arg(0) + ")" // fabs floor ceil round to_int is_nan is_finite
}

// floatString prints a float operator application as Tygin source.
func (a *App) floatString() string {
	switch a.Op {
	case "fneg":
		if s := a.Args[0].String(); strings.HasPrefix(s, "-") {
			return "-(" + s + ")"
		}
		return "-" + wrap(a.Args[0], precUnary)
	case "f+", "f-", "f*", "f/", "f%", "f<", "f<=", "f>", "f>=", "f==":
		p := prec(a)
		l, r := p, p+1
		if p == precCmp {
			l, r = p+1, p+1
		}
		return wrap(a.Args[0], l) + " " + strings.TrimPrefix(a.Op, "f") + " " + wrap(a.Args[1], r)
	}
	return a.Op + "(" + a.Args[0].String() + ")"
}

// The largest double, and the overflow threshold of round-to-nearest-
// even: a real of magnitude at least 2^1024 - 2^970 rounds to an
// infinity, anything smaller to a finite double.
var (
	maxDouble   = realSMT(new(big.Rat).SetFloat64(math.MaxFloat64))
	overflowAt  = realSMT(new(big.Rat).Sub(new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), 1024)), new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), 970))))
	exactIntMax = "9007199254740992.0" // 2^53
	maxSingle   = realSMT(new(big.Rat).SetFloat64(math.MaxFloat32))
)

// floatPrelude declares the float sort and its operations.
var floatPrelude = []string{
	"(declare-datatypes () ((TgF (tgf_num (tgf_val Real)) (tgf_inf (tgf_pos Bool)) (tgf_nan))))",
	"(declare-fun tgf_round (Real) TgF)",
	"(declare-fun tgf_rsqrt (Real) Real)",
	closeDef("tgf_close", -53, -1074),
	"(define-fun tgf_double ((x TgF)) Bool (=> ((_ is tgf_num) x) (and (<= (- " + maxDouble + ") (tgf_val x)) (<= (tgf_val x) " + maxDouble + "))))",
	`(define-fun tgf_lt ((x TgF) (y TgF)) Bool
 (ite ((_ is tgf_num) x)
  (ite ((_ is tgf_num) y) (< (tgf_val x) (tgf_val y)) (and ((_ is tgf_inf) y) (tgf_pos y)))
  (and ((_ is tgf_inf) x) (not (tgf_pos x)) (or ((_ is tgf_num) y) (and ((_ is tgf_inf) y) (tgf_pos y))))))`,
	`(define-fun tgf_eq ((x TgF) (y TgF)) Bool
 (ite ((_ is tgf_num) x)
  (and ((_ is tgf_num) y) (= (tgf_val x) (tgf_val y)))
  (and ((_ is tgf_inf) x) ((_ is tgf_inf) y) (= (tgf_pos x) (tgf_pos y)))))`,
	"(define-fun tgf_le ((x TgF) (y TgF)) Bool (or (tgf_lt x y) (tgf_eq x y)))",
	"(define-fun tgf_zero ((x TgF)) Bool (and ((_ is tgf_num) x) (= (tgf_val x) 0.0)))",
	`(define-fun tgf_neg ((x TgF)) TgF
 (ite ((_ is tgf_num) x) (tgf_num (- (tgf_val x))) (ite ((_ is tgf_inf) x) (tgf_inf (not (tgf_pos x))) tgf_nan)))`,
	`(define-fun tgf_add ((x TgF) (y TgF) (r TgF)) TgF
 (ite (or ((_ is tgf_nan) x) ((_ is tgf_nan) y)) tgf_nan
 (ite ((_ is tgf_inf) x) (ite (and ((_ is tgf_inf) y) (distinct (tgf_pos x) (tgf_pos y))) tgf_nan x)
 (ite ((_ is tgf_inf) y) y r))))`,
	`(define-fun tgf_mul ((x TgF) (y TgF) (r TgF)) TgF
 (ite (or ((_ is tgf_nan) x) ((_ is tgf_nan) y)) tgf_nan
 (ite (and ((_ is tgf_num) x) ((_ is tgf_num) y)) r
 (ite (or (tgf_zero x) (tgf_zero y)) tgf_nan
 (tgf_inf (= (ite ((_ is tgf_num) x) (> (tgf_val x) 0.0) (tgf_pos x)) (ite ((_ is tgf_num) y) (> (tgf_val y) 0.0) (tgf_pos y))))))))`,
	`(define-fun tgf_div ((x TgF) (y TgF) (r TgF) (dz Bool)) TgF
 (ite (or ((_ is tgf_nan) x) ((_ is tgf_nan) y) (and ((_ is tgf_inf) x) ((_ is tgf_inf) y)) (and (tgf_zero x) (tgf_zero y))) tgf_nan
 (ite (tgf_zero y) (tgf_inf dz)
 (ite ((_ is tgf_inf) y) (tgf_num 0.0)
 (ite ((_ is tgf_inf) x) (tgf_inf (= (tgf_pos x) (> (tgf_val y) 0.0)))
 r)))))`,
	`(define-fun tgf_sqrt ((x TgF) (s Real)) TgF
 (ite ((_ is tgf_num) x) (ite (< (tgf_val x) 0.0) tgf_nan (tgf_num s))
 (ite (and ((_ is tgf_inf) x) (tgf_pos x)) x tgf_nan)))`,
	`(define-fun tgf_f_fabs ((x TgF)) TgF
 (ite ((_ is tgf_num) x) (tgf_num (ite (< (tgf_val x) 0.0) (- (tgf_val x)) (tgf_val x))) (ite ((_ is tgf_inf) x) (tgf_inf true) tgf_nan)))`,
	"(define-fun tgf_f_floor ((x TgF)) TgF (ite ((_ is tgf_num) x) (tgf_num (to_real (to_int (tgf_val x)))) x))",
	"(define-fun tgf_f_ceil ((x TgF)) TgF (ite ((_ is tgf_num) x) (tgf_num (- (to_real (to_int (- (tgf_val x)))))) x))",
	`(define-fun tgf_f_round ((x TgF)) TgF
 (ite ((_ is tgf_num) x) (tgf_num (ite (>= (tgf_val x) 0.0) (to_real (to_int (+ (tgf_val x) 0.5))) (- (to_real (to_int (+ (- (tgf_val x)) 0.5)))))) x))`,
	`(define-fun tgf_f_to_int ((x TgF)) Int
 (ite ((_ is tgf_num) x)
  (ite (>= (tgf_val x) 9223372036854775808.0) 9223372036854775807
  (ite (<= (tgf_val x) (- 9223372036854775808.0)) (- 9223372036854775808)
  (ite (>= (tgf_val x) 0.0) (to_int (tgf_val x)) (- (to_int (- (tgf_val x)))))))
  (ite ((_ is tgf_inf) x) (ite (tgf_pos x) 9223372036854775807 (- 9223372036854775808)) 0)))`,
	"(define-fun tgf_f_is_nan ((x TgF)) Bool ((_ is tgf_nan) x))",
	"(define-fun tgf_f_is_finite ((x TgF)) Bool ((_ is tgf_num) x))",
}

// f32Prelude declares what f32 values need besides floatPrelude: their
// rounding (relative error 2^-24, absolute 2^-149 below the normal
// range) and sqrt, the bound of a finite f32, and to_f32 of a float
// (NaN and the infinities stay, a number rounds).
var f32Prelude = []string{
	"(declare-fun tgf32_round (Real) TgF)",
	"(declare-fun tgf32_rsqrt (Real) Real)",
	closeDef("tgf32_close", -24, -149),
	"(define-fun tgf_single ((x TgF)) Bool (=> ((_ is tgf_num) x) (and (<= (- " + maxSingle + ") (tgf_val x)) (<= (tgf_val x) " + maxSingle + "))))",
	"(define-fun tgf_narrow ((x TgF) (r TgF)) TgF (ite ((_ is tgf_num) x) r x))",
}

// closeDef defines name(a, v): v is within |a| * 2^rel + 2^abs of a.
func closeDef(name string, rel, abs int) string {
	return closeTo(name, "(+ "+relErr(rel)+" "+realSMT(new(big.Rat).SetFloat64(math.Ldexp(1, abs)))+")")
}

// closeSumDef defines name(a, v): v is within |a| * 2^rel of a.
func closeSumDef(name string, rel int) string { return closeTo(name, relErr(rel)) }

func relErr(rel int) string {
	return "(* (ite (>= a 0.0) a (- a)) " + realSMT(new(big.Rat).SetFloat64(math.Ldexp(1, rel))) + ")"
}

func closeTo(name, e string) string {
	return "(define-fun " + name + " ((a Real) (v Real)) Bool (let ((e " + e + ")) (and (<= (- v a) e) (<= (- a v) e))))"
}

// roundLimit bounds the pairs of rounding facts per query: beyond it,
// applications are related only to the doubles the query names.
const roundLimit = 24

// floatSupport lists what a query over ts (and its free variables vars)
// needs for floats: the prelude, and the facts about each rounding and
// sqrt application and each float variable, per width (doubles and
// f32s round with different functions and bounds). The last of ts is the
// goal, the others are known.
func floatSupport(ts []Term, vars map[string]*Var) (decls, facts []string) {
	uses, uses32 := false, false
	reals := false // the query speaks of exact values (real.go)
	ws := map[*fwidth]*floatUses{width64: newFloatUses(), width32: newFloatUses()}
	note := func(s Sort) {
		switch s {
		case SFloat, SArrFloat:
			uses = true
		case SF32, SArrF32:
			uses, uses32 = true, true
		case SReal:
			reals = true
		}
		if s.IsStruct() || s.IsStructArray() { // struct.go
			for _, f := range s.StructFields() {
				uses = uses || IsFloatSort(f.Sort)
				uses32 = uses32 || f.Sort == SF32
			}
		}
	}
	// A variable that stands for a bound one is any TgF, like the bound one:
	// the solver's own instances of an 'exists' are, so a fact that holds
	// for doubles only would let a proved 'forall' contradict a proved
	// 'exists'. What is known of rounding any real is still stated.
	anys := map[string]bool{}
	for _, v := range vars {
		if v.Any && (IsFloatSort(v.S) || v.S.IsStruct()) {
			anys[v.ID] = true
		}
	}
	fmod, fmodBound := false, false
	var fmods [][2]string // the applications of tgf_fmod outside quantifiers
	seenFmod := map[string]bool{}
	var visit func(t Term, bound map[string]bool)
	visit = func(t Term, bound map[string]bool) {
		note(t.Sort())
		switch t := t.(type) {
		case FloatC:
			ws[widthOf(t.Sort())].val(t.SMT())
		case *Var:
			if IsFloatSort(t.S) && !bound[t.ID] && !anys[t.ID] {
				ws[widthOf(t.S)].val(t.ID)
			}
		case *App:
			if (t.Op == "select" || strings.HasPrefix(t.Op, getStruct)) && IsFloatSort(t.Sort()) && !mentions(t, bound) && !mentions(t, anys) {
				ws[widthOf(t.Sort())].read(t.SMT())
			}
			if IsFloatOp(t.Op) {
				uses = true
				fmod = fmod || t.Op == "f%"
				fmodBound = fmodBound || t.Op == "f%" && mentions(t, bound)
				for _, a := range t.Args {
					note(a.Sort())
				}
				if !mentions(t, bound) {
					switch t.Op {
					case "f+", "f-", "f*", "f/", "to_float", "to_f32":
						if w := roundWidth(t); w != nil {
							p := ws[w]
							a := roundArg(t)
							p.see(a)
							p.rounds[a] = p.rounds[a] || linearRound(t)
							if mentions(t, anys) {
								break // the rest is true of two doubles only
							}
							if t.Op == "f+" || t.Op == "f-" {
								p.sums[a] = [2]string{t.Args[0].SMT(), t.Args[1].SMT()}
							}
							if t.Op == "f-" {
								p.subs[a] = [2]string{t.Args[0].SMT(), t.Args[1].SMT()}
							}
						}
					case "f%":
						if k := t.SMT(); !seenFmod[k] {
							seenFmod[k] = true
							fmods = append(fmods, [2]string{t.Args[0].SMT(), t.Args[1].SMT()})
						}
					case "sqrt":
						if mentions(t, anys) {
							break // the root of a double is bounded
						}
						p := ws[widthOf(t.Args[0].Sort())]
						a := "(tgf_val " + t.Args[0].SMT() + ")"
						p.see(a)
						p.sqrts[a] = true
					}
				}
			}
			for _, a := range t.Args {
				visit(a, bound)
			}
		case *UF:
			note(t.Ret)
			for _, a := range t.Args {
				note(a.Sort())
				visit(a, bound)
			}
		case *Quant:
			inner := map[string]bool{}
			for k := range bound {
				inner[k] = true
			}
			for _, v := range t.Vars {
				note(v.S) // declared also when the body does not read it
				inner[v.ID] = true
			}
			visit(t.Body, inner)
		}
	}
	for _, t := range ts {
		visit(t, map[string]bool{})
	}
	for _, v := range vars {
		note(v.S)
	}
	if !uses {
		return nil, nil
	}
	decls = floatPrelude
	if reals {
		decls = append(append([]string(nil), decls...), closeSumDef("tgf_close_sum", -53), closeSumDef("tgf32_close_sum", -24))
	}
	if uses32 {
		decls = append(append([]string(nil), decls...), f32Prelude...)
	}
	if fmod {
		decls = append(append([]string(nil), decls...), "(declare-fun tgf_fmod (TgF TgF) TgF)")
	}
	for _, p := range fmods {
		facts = append(facts, fmodFacts(p[0], p[1])...)
	}
	if fmodBound {
		// an application under a quantifier: the facts hold of the
		// instances the solver makes of it
		facts = append(facts, fmt.Sprintf("(forall ((tgf_mx TgF) (tgf_my TgF)) (! (and %s) :pattern ((tgf_fmod tgf_mx tgf_my))))",
			strings.Join(fmodFacts("tgf_mx", "tgf_my"), " ")))
	}
	isNum := func(x string) string { return "((_ is tgf_num) " + x + ")" }
	for _, w := range []*fwidth{width64, width32} {
		facts = append(facts, ws[w].facts(w, isNum, reals)...)
	}
	last := len(ts) - 1 // interval.go
	facts = append(facts, intervalFacts(ts[:last], ts[last], reals, anys)...)
	return decls, facts
}

// floatUses is what a query mentions of one width.
type floatUses struct {
	rounds map[string]bool // arguments of the rounding, in SMT: true when linear
	sqrts  map[string]bool
	subs   map[string][2]string // the roundings that are subtractions: their operands
	sums   map[string][2]string // those that are additions or subtractions
	vals   map[string]bool      // terms whose values are of this width
	reads  map[string]bool      // those of them that are array elements
	// first is the order in which the query mentions them: the facts
	// follow it, so that the query's text depends on its terms alone
	// and not on the variables' internal IDs (which may be numbered in
	// another order from one check to the next).
	first map[string]int
}

func newFloatUses() *floatUses {
	p := &floatUses{rounds: map[string]bool{}, sqrts: map[string]bool{}, subs: map[string][2]string{}, sums: map[string][2]string{}, vals: map[string]bool{}, reads: map[string]bool{}, first: map[string]int{}}
	p.val("(tgf_num 0.0)")
	p.val("(tgf_num 1.0)")
	return p
}

// see records the first mention of k.
func (p *floatUses) see(k string) {
	if _, ok := p.first[k]; !ok {
		p.first[k] = len(p.first)
	}
}

// val records a term whose value is of the width.
func (p *floatUses) val(k string) {
	p.see(k)
	p.vals[k] = true
}

// read records an array element. Like a variable, and unlike a literal or
// a rounded result, only the fact says that it is of the width.
func (p *floatUses) read(k string) {
	p.val(k)
	p.reads[k] = true
}

// inOrder lists the keys of m in the order the query mentions them.
func (p *floatUses) inOrder(m map[string]bool) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Slice(out, func(i, j int) bool { return p.first[out[i]] < p.first[out[j]] })
	return out
}

// facts are the facts about the roundings, sqrts and values of width w.
// With reals, the query speaks of exact values: then the error of a
// product or quotient of unknowns is a fact too (it is what such a goal
// is about, and worth its cost), and so is that a sum has no absolute
// error: gradual underflow makes every sum of two values below the normal
// range exact, so the error of a + b is at most |a + b| * 2^-53. (The
// absolute error of a factor would be multiplied by the other factor,
// however large, and no bound on the product would follow.)
func (p *floatUses) facts(w *fwidth, isNum func(string) string, reals bool) (facts []string) {
	// Every value is of its width: a number is at most the largest.
	ds := p.inOrder(p.vals)
	for _, d := range ds {
		if strings.HasPrefix(d, "(") && !p.reads[d] {
			continue
		}
		facts = append(facts, "("+w.isVal+" "+d+")")
	}
	rs := p.inOrder(p.rounds)
	for _, a := range rs {
		r := "(" + w.round + " " + a + ")"
		facts = append(facts,
			fmt.Sprintf("(not ((_ is tgf_nan) %s))", r),
			fmt.Sprintf("(= %s (and (< (- %s) %s) (< %s %s)))", isNum(r), w.overflowAt, a, a, w.overflowAt),
			fmt.Sprintf("(=> ((_ is tgf_inf) %s) (= (tgf_pos %s) (> %s 0.0)))", r, r, a),
			"("+w.isVal+" "+r+")")
		if s, ok := p.subs[a]; ok {
			facts = append(facts, floatSubFact(s[0], s[1], a, r))
		}
		if p.rounds[a] {
			// Exact on small integers, and the error of a finite result
			// is at most half an ulp: |a| * 2^-53 for normal numbers and
			// 2^-1075 below them (2^-24 and 2^-150 for f32s). Only for a
			// linear a (+, -, conversions, a product or quotient by a
			// literal): over a product of two unknowns these facts make
			// Z3's nonlinear arithmetic slow (a chain of 30 such products
			// went from 10 s to timeouts).
			facts = append(facts,
				fmt.Sprintf("(=> (and (is_int %s) (<= (- %s) %s) (<= %s %s)) (= %s (tgf_num %s)))", a, w.exactIntMax, a, a, w.exactIntMax, r, a),
				fmt.Sprintf("(=> %s (%s %s (tgf_val %s)))", isNum(r), w.close, a, r))
		} else if reals {
			facts = append(facts, fmt.Sprintf("(=> %s (%s %s (tgf_val %s)))", isNum(r), w.close, a, r))
		}
		if s, ok := p.sums[a]; ok && reals {
			facts = append(facts, fmt.Sprintf("(=> (and %s %s %s) (%s %s (tgf_val %s)))", isNum(s[0]), isNum(s[1]), isNum(r), w.closeSum, a, r))
		}
		// A fixed point at every value of the width the query names.
		for _, d := range ds {
			facts = append(facts,
				fmt.Sprintf("(=> (and %s (<= %s (tgf_val %s))) (tgf_le %s %s))", isNum(d), a, d, r, d),
				fmt.Sprintf("(=> (and %s (>= %s (tgf_val %s))) (tgf_le %s %s))", isNum(d), a, d, d, r))
		}
	}
	// Monotone: a <= b ==> round(a) <= round(b); and each rounded value
	// is of the width, so a fixed point for the others. Between linear
	// applications only (pairs of products of unknowns made a chain of
	// 30 of them time out), and at most roundLimit of them.
	var lin []string
	for _, a := range rs {
		if p.rounds[a] && len(lin) < roundLimit {
			lin = append(lin, a)
		}
	}
	for i, a := range lin {
		for _, b := range lin[i+1:] {
			ra, rb := "("+w.round+" "+a+")", "("+w.round+" "+b+")"
			facts = append(facts,
				fmt.Sprintf("(=> (<= %s %s) (tgf_le %s %s))", a, b, ra, rb),
				fmt.Sprintf("(=> (<= %s %s) (tgf_le %s %s))", b, a, rb, ra),
				fmt.Sprintf("(=> (and %s (<= %s (tgf_val %s))) (tgf_le %s %s))", isNum(rb), a, rb, ra, rb),
				fmt.Sprintf("(=> (and %s (>= %s (tgf_val %s))) (tgf_le %s %s))", isNum(rb), a, rb, rb, ra),
				fmt.Sprintf("(=> (and %s (<= %s (tgf_val %s))) (tgf_le %s %s))", isNum(ra), b, ra, rb, ra),
				fmt.Sprintf("(=> (and %s (>= %s (tgf_val %s))) (tgf_le %s %s))", isNum(ra), b, ra, ra, rb))
		}
	}
	// sqrt of a value of the width is a value of the width, so 0 and 1
	// are fixed, it is monotone, between 1 and v above 1 and between v
	// and 1 below.
	ss := p.inOrder(p.sqrts)
	for i, v := range ss {
		s := "(" + w.rsqrt + " " + v + ")"
		facts = append(facts,
			fmt.Sprintf("(=> (>= %s 0.0) (and (<= 0.0 %s) (<= %s %s)))", v, s, s, w.sqrtMax),
			fmt.Sprintf("(=> (= %s 0.0) (= %s 0.0))", v, s),
			fmt.Sprintf("(=> (= %s 1.0) (= %s 1.0))", v, s),
			fmt.Sprintf("(=> (>= %s 1.0) (and (<= 1.0 %s) (<= %s %s)))", v, s, s, v),
			fmt.Sprintf("(=> (and (<= 0.0 %s) (<= %s 1.0)) (and (<= %s %s) (<= %s 1.0)))", v, v, v, s, s))
		if i < roundLimit {
			for _, u := range ss[i+1:] {
				facts = append(facts,
					fmt.Sprintf("(=> (and (<= 0.0 %s) (<= %s %s)) (<= (%s %s) (%s %s)))", v, v, u, w.rsqrt, v, w.rsqrt, u),
					fmt.Sprintf("(=> (and (<= 0.0 %s) (<= %s %s)) (<= (%s %s) (%s %s)))", u, u, v, w.rsqrt, u, w.rsqrt, v))
			}
		}
	}
	return facts
}

// linearRound reports whether the real t rounds is linear in its
// operands' values.
func linearRound(t *App) bool {
	switch t.Op {
	case "f*":
		_, c0 := t.Args[0].(FloatC)
		_, c1 := t.Args[1].(FloatC)
		return c0 || c1
	case "f/":
		_, c1 := t.Args[1].(FloatC)
		return c1
	}
	return true // + - to_float to_f32
}

// roundArg is the real a float operation rounds, in SMT.
func roundArg(t *App) string {
	if t.Op == "to_float" || t.Op == "to_f32" {
		if t.Args[0].Sort() != SInt {
			return "(tgf_val " + t.Args[0].SMT() + ")" // to_f32 of a float
		}
		return "(to_real " + t.Args[0].SMT() + ")"
	}
	x, y := "(tgf_val "+t.Args[0].SMT()+")", "(tgf_val "+t.Args[1].SMT()+")"
	op := map[string]string{"f+": "+", "f-": "-", "f*": "*", "f/": "/"}[t.Op]
	return "(" + op + " " + x + " " + y + ")"
}

// floatValue renders a TgF model value: nan, inf, -inf, or the number
// (the nearest double, with '~' in front when the model's real is not
// itself a double). ok is false for anything else.
func floatValue(s *sexp) (string, bool) {
	if s.list == nil {
		if s.atom == "tgf_nan" {
			return "nan", true
		}
		return "", false
	}
	if len(s.list) != 2 || s.list[0].list != nil {
		return "", false
	}
	switch s.list[0].atom {
	case "tgf_inf":
		switch s.list[1].atom {
		case "true":
			return "inf", true
		case "false":
			return "-inf", true
		}
	case "tgf_num":
		r, ok := realValue(s.list[1])
		if !ok {
			return "", false
		}
		f, exact := r.Float64()
		out := FormatFloat(f)
		if !exact {
			out = "~" + out
		}
		return out, true
	}
	return "", false
}

// f32Value renders an f32 variable's model value (as floatValue gave
// it): the shortest decimal of the f32, with '~' in front when the
// model's real is not itself an f32 (nearest f32 of the shown double).
func f32Value(s string) string {
	approx := strings.HasPrefix(s, "~")
	v, err := strconv.ParseFloat(strings.TrimPrefix(s, "~"), 64)
	if err != nil || math.IsNaN(v) || math.IsInf(v, 0) {
		return s
	}
	f := float32(v)
	if float64(f) != v {
		approx = true
	}
	out := FormatF32(float64(f))
	if approx {
		out = "~" + out
	}
	return out
}

// realValue reads an SMT Real: 1.5, (- 2.0), (/ 1.0 3.0), (- (/ 1.0 3.0)).
func realValue(s *sexp) (*big.Rat, bool) {
	if s.list == nil {
		r, ok := new(big.Rat).SetString(s.atom)
		return r, ok
	}
	if len(s.list) == 2 && s.list[0].atom == "-" {
		r, ok := realValue(s.list[1])
		if !ok {
			return nil, false
		}
		return r.Neg(r), true
	}
	if len(s.list) == 3 && s.list[0].atom == "/" {
		a, ok1 := realValue(s.list[1])
		b, ok2 := realValue(s.list[2])
		if !ok1 || !ok2 || b.Sign() == 0 {
			return nil, false
		}
		return a.Quo(a, b), true
	}
	return nil, false
}

// ComparesFloats reports whether t holds an '==' of floats.
func ComparesFloats(t Term) bool {
	found := false
	walk(t, func(x Term) {
		if a, ok := x.(*App); ok && a.Op == "f==" {
			found = true
		}
	})
	return found
}

// HasNaN reports whether v, a value of a counterexample as Check gives
// it, is NaN or holds one ('[0: nan, others: 2.0]').
func HasNaN(v string) bool {
	return v == "nan" || strings.Contains(v, ": nan,") || strings.Contains(v, ": nan]") || strings.Contains(v, ": nan }")
}
