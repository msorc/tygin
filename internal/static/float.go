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
// of magnitude up to 2^53. So rounding errors are never assumed away,
// yet signs, bounds, clamping and small integer arithmetic go through,
// and everything is linear unless the program multiplies two unknowns.
//
// Infinities and NaN follow IEEE (inf - inf, 0 * inf, 0 / 0, inf / inf
// are NaN; x / 0 for x != 0 is an infinity whose sign the model does not
// know, since it depends on the sign of the zero). sqrt is NaN below 0
// and otherwise some value tgf_rsqrt(v) with its own facts (0 and 1 are
// fixed, monotone, between 1 and v, never negative); floor, ceil, round,
// fabs, negation and to_int are exact. pow, exp, log, sin, ... (whose C
// results are not correctly rounded) give fresh values.

// SFloat is the sort of a float value.
const SFloat Sort = 100

// FloatC is a float literal: exactly the double V, as C reads it.
type FloatC struct {
	V    float64
	Text string // as written, for messages ("" prints V)
}

func (FloatC) Sort() Sort { return SFloat }
func (c FloatC) String() string {
	if c.Text != "" {
		return c.Text
	}
	return FormatFloat(c.V)
}
func (c FloatC) SMT() string { return floatSMT(c.V) }

// Float is the literal v (text is its spelling, or "").
func Float(v float64, text string) Term { return FloatC{v, text} }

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
	"f+": SFloat, "f-": SFloat, "f*": SFloat, "f/": SFloat, "fneg": SFloat,
	"sqrt": SFloat, "fabs": SFloat, "floor": SFloat, "ceil": SFloat, "round": SFloat,
	"to_float": SFloat, "to_int": SInt,
	"f<": SBool, "f<=": SBool, "f>": SBool, "f>=": SBool, "f==": SBool,
	"is_nan": SBool, "is_finite": SBool,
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
	"to_float": true, "to_int": true, "is_nan": true, "is_finite": true,
}

// FBin builds x op y for op one of + - * / < <= > >= == != on floats.
// For "/", dz is the sign an infinite quotient by zero takes (a fresh
// bool at run time; FloatDivZero in a static expression). Literals fold
// exactly (Go's float64 arithmetic is IEEE round-to-nearest-even).
func FBin(op string, x, y, dz Term) Term {
	a, aok := x.(FloatC)
	b, bok := y.(FloatC)
	if aok && bok {
		switch op {
		case "+":
			return FloatC{V: float64(a.V + b.V)}
		case "-":
			return FloatC{V: float64(a.V - b.V)}
		case "*":
			return FloatC{V: float64(a.V * b.V)}
		case "/":
			if b.V != 0 {
				return FloatC{V: float64(a.V / b.V)}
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

// FloatDivZero is the sign of x / y when y is a zero, in a static
// expression: some fixed bool for x and y (the program's own divisions
// use a fresh one each, since the sign of a zero is not in the model).
func FloatDivZero(x, y Term) Term {
	return &UF{Name: "tgf_dz", Display: "sign_of_div_by_zero", ArgSorts: []Sort{SFloat, SFloat}, Ret: SBool, Args: []Term{x, y}}
}

// FCall applies a float function of FloatCalls (or "fneg").
func FCall(op string, x Term) Term {
	if c, ok := x.(FloatC); ok {
		switch op {
		case "fneg":
			return FloatC{V: -c.V}
		case "fabs":
			return FloatC{V: math.Abs(c.V)}
		case "floor":
			return FloatC{V: math.Floor(c.V)}
		case "ceil":
			return FloatC{V: math.Ceil(c.V)}
		case "round":
			return FloatC{V: math.Round(c.V)} // half away from zero, as C
		case "sqrt":
			return FloatC{V: math.Sqrt(c.V)} // correctly rounded, as C
		case "is_nan":
			return BoolC{math.IsNaN(c.V)}
		case "is_finite":
			return BoolC{!math.IsNaN(c.V) && !math.IsInf(c.V, 0)}
		}
	}
	if c, ok := x.(IntC); ok && op == "to_float" {
		return FloatC{V: float64(c.V)} // round to nearest even, as C's (double)
	}
	return &App{Op: op, Args: []Term{x}}
}

// floatSMTApp spells a float operator application.
func (a *App) floatSMT() string {
	arg := func(i int) string { return a.Args[i].SMT() }
	val := func(i int) string { return "(tgf_val " + arg(i) + ")" }
	switch a.Op {
	case "f+":
		return fmt.Sprintf("(tgf_add %s %s (tgf_round (+ %s %s)))", arg(0), arg(1), val(0), val(1))
	case "f-":
		return fmt.Sprintf("(tgf_add %s (tgf_neg %s) (tgf_round (- %s %s)))", arg(0), arg(1), val(0), val(1))
	case "f*":
		return fmt.Sprintf("(tgf_mul %s %s (tgf_round (* %s %s)))", arg(0), arg(1), val(0), val(1))
	case "f/":
		return fmt.Sprintf("(tgf_div %s %s (tgf_round (/ %s %s)) %s)", arg(0), arg(1), val(0), val(1), arg(2))
	case "fneg":
		return "(tgf_neg " + arg(0) + ")"
	case "sqrt":
		return fmt.Sprintf("(tgf_sqrt %s (tgf_rsqrt %s))", arg(0), val(0))
	case "to_float":
		return "(tgf_round (to_real " + arg(0) + "))"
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
	case "f+", "f-", "f*", "f/", "f<", "f<=", "f>", "f>=", "f==":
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
)

// floatPrelude declares the float sort and its operations.
var floatPrelude = []string{
	"(declare-datatypes () ((TgF (tgf_num (tgf_val Real)) (tgf_inf (tgf_pos Bool)) (tgf_nan))))",
	"(declare-fun tgf_round (Real) TgF)",
	"(declare-fun tgf_rsqrt (Real) Real)",
	"(define-fun tgf_close ((a Real) (v Real)) Bool (let ((e (+ (* (ite (>= a 0.0) a (- a)) " + realSMT(new(big.Rat).SetFloat64(math.Ldexp(1, -53))) + ") " + realSMT(new(big.Rat).SetFloat64(math.Ldexp(1, -1074))) + "))) (and (<= (- v a) e) (<= (- a v) e))))",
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

// roundLimit bounds the pairs of rounding facts per query: beyond it,
// applications are related only to the doubles the query names.
const roundLimit = 24

// floatSupport lists what a query over ts (and its free variables vars)
// needs for floats: the prelude, and the facts about each tgf_round and
// tgf_rsqrt application and each float variable.
func floatSupport(ts []Term, vars map[string]*Var) (decls, facts []string) {
	uses := false
	rounds := map[string]bool{} // arguments of tgf_round, in SMT: true when linear
	sqrts := map[string]bool{}
	doubles := map[string]bool{"(tgf_num 0.0)": true, "(tgf_num 1.0)": true} // terms whose values are doubles
	var visit func(t Term, bound map[string]bool)
	visit = func(t Term, bound map[string]bool) {
		if t.Sort() == SFloat {
			uses = true
		}
		switch t := t.(type) {
		case FloatC:
			doubles[t.SMT()] = true
		case *Var:
			if t.S == SFloat && !bound[t.ID] {
				doubles[t.ID] = true
			}
		case *App:
			if IsFloatOp(t.Op) {
				uses = true
				if !mentions(t, bound) {
					switch t.Op {
					case "f+", "f-", "f*", "f/", "to_float":
						rounds[roundArg(t)] = rounds[roundArg(t)] || linearRound(t)
					case "sqrt":
						sqrts["(tgf_val "+t.Args[0].SMT()+")"] = true
					}
				}
			}
			for _, a := range t.Args {
				visit(a, bound)
			}
		case *UF:
			if t.Ret == SFloat {
				uses = true
			}
			for _, a := range t.Args {
				if a.Sort() == SFloat {
					uses = true
				}
				visit(a, bound)
			}
		case *Quant:
			inner := map[string]bool{}
			for k := range bound {
				inner[k] = true
			}
			for _, v := range t.Vars {
				inner[v.ID] = true
			}
			visit(t.Body, inner)
		}
	}
	for _, t := range ts {
		visit(t, map[string]bool{})
	}
	for _, v := range vars {
		if v.S == SFloat {
			uses = true
		}
	}
	if !uses {
		return nil, nil
	}
	decls = floatPrelude
	isNum := func(x string) string { return "((_ is tgf_num) " + x + ")" }
	// Every float value is a double: a number is at most the largest.
	ds := sortedKeys(doubles)
	for _, d := range ds {
		if strings.HasPrefix(d, "(") {
			continue
		}
		facts = append(facts, "(tgf_double "+d+")")
	}
	rs := sortedKeys(rounds)
	for _, a := range rs {
		r := "(tgf_round " + a + ")"
		facts = append(facts,
			fmt.Sprintf("(not ((_ is tgf_nan) %s))", r),
			fmt.Sprintf("(= %s (and (< (- %s) %s) (< %s %s)))", isNum(r), overflowAt, a, a, overflowAt),
			fmt.Sprintf("(=> ((_ is tgf_inf) %s) (= (tgf_pos %s) (> %s 0.0)))", r, r, a),
			"(tgf_double "+r+")")
		if rounds[a] {
			// Exact on small integers, and the error of a finite result
			// is at most half an ulp: |a| * 2^-53 for normal numbers and
			// 2^-1075 below them. Only for a linear a (+, -, to_float, a
			// product or quotient by a literal): over a product of two
			// unknowns these facts make Z3's nonlinear arithmetic slow
			// (a chain of 30 such products went from 10 s to timeouts).
			facts = append(facts,
				fmt.Sprintf("(=> (and (is_int %s) (<= (- %s) %s) (<= %s %s)) (= %s (tgf_num %s)))", a, exactIntMax, a, a, exactIntMax, r, a),
				fmt.Sprintf("(=> %s (tgf_close %s (tgf_val %s)))", isNum(r), a, r))
		}
		// A fixed point at every double the query names.
		for _, d := range ds {
			facts = append(facts,
				fmt.Sprintf("(=> (and %s (<= %s (tgf_val %s))) (tgf_le %s %s))", isNum(d), a, d, r, d),
				fmt.Sprintf("(=> (and %s (>= %s (tgf_val %s))) (tgf_le %s %s))", isNum(d), a, d, d, r))
		}
	}
	// Monotone: a <= b ==> round(a) <= round(b); and each rounded value
	// is a double, so a fixed point for the others. Between linear
	// applications only (pairs of products of unknowns made a chain of
	// 30 of them time out), and at most roundLimit of them.
	var lin []string
	for _, a := range rs {
		if rounds[a] && len(lin) < roundLimit {
			lin = append(lin, a)
		}
	}
	for i, a := range lin {
		for _, b := range lin[i+1:] {
			ra, rb := "(tgf_round "+a+")", "(tgf_round "+b+")"
			facts = append(facts,
				fmt.Sprintf("(=> (<= %s %s) (tgf_le %s %s))", a, b, ra, rb),
				fmt.Sprintf("(=> (<= %s %s) (tgf_le %s %s))", b, a, rb, ra),
				fmt.Sprintf("(=> (and %s (<= %s (tgf_val %s))) (tgf_le %s %s))", isNum(rb), a, rb, ra, rb),
				fmt.Sprintf("(=> (and %s (>= %s (tgf_val %s))) (tgf_le %s %s))", isNum(rb), a, rb, rb, ra),
				fmt.Sprintf("(=> (and %s (<= %s (tgf_val %s))) (tgf_le %s %s))", isNum(ra), b, ra, rb, ra),
				fmt.Sprintf("(=> (and %s (>= %s (tgf_val %s))) (tgf_le %s %s))", isNum(ra), b, ra, ra, rb))
		}
	}
	ss := sortedKeys(sqrts)
	for i, v := range ss {
		s := "(tgf_rsqrt " + v + ")"
		facts = append(facts,
			fmt.Sprintf("(=> (>= %s 0.0) (and (<= 0.0 %s) (<= %s %s)))", v, s, s, "13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096.0"), // 2^512
			fmt.Sprintf("(=> (= %s 0.0) (= %s 0.0))", v, s),
			fmt.Sprintf("(=> (= %s 1.0) (= %s 1.0))", v, s),
			fmt.Sprintf("(=> (>= %s 1.0) (and (<= 1.0 %s) (<= %s %s)))", v, s, s, v),
			fmt.Sprintf("(=> (and (<= 0.0 %s) (<= %s 1.0)) (and (<= %s %s) (<= %s 1.0)))", v, v, v, s, s))
		if i < roundLimit {
			for _, w := range ss[i+1:] {
				facts = append(facts,
					fmt.Sprintf("(=> (and (<= 0.0 %s) (<= %s %s)) (<= (tgf_rsqrt %s) (tgf_rsqrt %s)))", v, v, w, v, w),
					fmt.Sprintf("(=> (and (<= 0.0 %s) (<= %s %s)) (<= (tgf_rsqrt %s) (tgf_rsqrt %s)))", w, w, v, w, v))
			}
		}
	}
	return decls, facts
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
	return true // + - to_float
}

// roundArg is the real a float operation rounds, in SMT.
func roundArg(t *App) string {
	if t.Op == "to_float" {
		return "(to_real " + t.Args[0].SMT() + ")"
	}
	x, y := "(tgf_val "+t.Args[0].SMT()+")", "(tgf_val "+t.Args[1].SMT()+")"
	op := map[string]string{"f+": "+", "f-": "-", "f*": "*", "f/": "/"}[t.Op]
	return "(" + op + " " + x + " " + y + ")"
}

func sortedKeys(m map[string]bool) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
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
