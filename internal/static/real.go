package static

import (
	"math"
	"math/big"
)

// Real numbers (check/real.go): values of specifications only, of sort
// SReal, an SMT Real. They are what a float contract needs to speak of
// the exact result its rounded one stands for:
//
//   - real(x) of an int is the same number, and of a float its exact
//     value (of NaN or an infinity some fixed, unknown real: a contract
//     that means something says is_finite(x));
//   - + - * neg and the comparisons are the int operators at this sort
//     (App.Sort), never rounded;
//   - a constant is exact (RealC).
//
// A query with reals gets more facts about rounding than others
// (floatSupport): the error of a product of unknowns, and that a sum is
// off by a relative error alone.

// SReal is the sort of a real number.
const SReal Sort = 102

// RealC is a real constant: the rational R, spelled "p/q" or "p".
type RealC struct {
	R    string
	Text string // as written, for messages ("" prints R)
}

func (RealC) Sort() Sort { return SReal }

func (c RealC) rat() *big.Rat {
	r, ok := new(big.Rat).SetString(c.R)
	if !ok {
		panic("static: bad real constant " + c.R)
	}
	return r
}

func (c RealC) SMT() string { return realSMT(c.rat()) }

func (c RealC) String() string {
	if c.Text != "" {
		return c.Text
	}
	return realText(c.rat())
}

// realText prints a rational like a float literal, with '~' in front
// when that is not its exact value.
func realText(r *big.Rat) string {
	f, _ := r.Float64()
	if math.IsInf(f, 0) {
		return r.FloatString(1)
	}
	s := FormatFloat(f)
	if back, ok := new(big.Rat).SetString(s); !ok || back.Cmp(r) != 0 {
		if new(big.Rat).SetFloat64(f).Cmp(r) != 0 {
			return "~" + s
		}
	}
	return s
}

func realOf(r *big.Rat) Term { return RealC{R: r.RatString()} }

// Real is the real number that t, an int or a float, stands for.
func Real(t Term) Term {
	if v, ok := ConstBig(t); ok {
		return realOf(new(big.Rat).SetInt(v))
	}
	if c, ok := t.(FloatC); ok && !math.IsNaN(c.V) && !math.IsInf(c.V, 0) {
		return RealC{R: new(big.Rat).SetFloat64(c.V).RatString(), Text: c.Text}
	}
	return &App{Op: "real", Args: []Term{t}}
}

// realSMTApp spells real(x).
func (a *App) realSMTApp() string {
	if a.Args[0].Sort() == SInt {
		return "(to_real " + a.Args[0].SMT() + ")"
	}
	return "(tgf_val " + a.Args[0].SMT() + ")"
}

// realFold computes op on two constants (nil when it does not fold).
func realFold(op string, l, r Term) Term {
	a, ok1 := l.(RealC)
	b, ok2 := r.(RealC)
	if !ok1 || !ok2 {
		return nil
	}
	x, y := a.rat(), b.rat()
	switch op {
	case "+":
		return realOf(x.Add(x, y))
	case "-":
		return realOf(x.Sub(x, y))
	case "*":
		return realOf(x.Mul(x, y))
	}
	c := x.Cmp(y)
	switch op {
	case "<":
		return BoolC{c < 0}
	case "<=":
		return BoolC{c <= 0}
	case ">":
		return BoolC{c > 0}
	case ">=":
		return BoolC{c >= 0}
	case "=":
		return BoolC{c == 0}
	case "distinct":
		return BoolC{c != 0}
	}
	return nil
}
