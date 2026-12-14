package static

import (
	"math"
	"math/big"
	"math/rand"
	"testing"
)

func TestRealFoldAndPrint(t *testing.T) {
	lit := func(v float64) Term { return Real(Float(v, "")) }
	x := &Var{ID: "x", Display: "x", S: SReal}
	f := &Var{ID: "f", Display: "f", S: SFloat}
	for _, c := range []struct {
		t    Term
		want string
	}{
		{Real(Int(3)), "3.0"},
		{Real(Float(0.1, "0.1")), "0.1"},
		{Bin("*", lit(1.5), lit(-2)), "-3.0"},
		{Bin("<", lit(1), lit(2)), "true"},
		{Eq(Bin("*", lit(0.1), lit(10)), lit(1)), "false"}, // exact: 0.1 is a double
		{Eq(Bin("*", lit(0.5), lit(10)), lit(5)), "true"},
		{Bin("-", Real(f), Bin("-", x, lit(2))), "real(f) - (x - 2.0)"},
		{Bin("*", Neg(x), Bin("+", x, x)), "-x * (x + x)"},
	} {
		if got := c.t.String(); got != c.want {
			t.Errorf("printed %q, want %q", got, c.want)
		}
	}
	for _, v := range []Term{Real(Float(math.NaN(), "")), Real(Float(math.Inf(1), ""))} {
		if _, ok := v.(RealC); ok {
			t.Errorf("%v has an exact value", v)
		}
	}
}

// TestRealSolver checks what the facts about rounding give a goal about
// exact values, and that they do not give too much.
func TestRealSolver(t *testing.T) {
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	for _, w := range []struct {
		sort Sort
		ulp  float64
		to   func(float64) Term
	}{
		{SFloat, 0x1p-53, func(v float64) Term { return Float(v, "") }},
		{SF32, 0x1p-24, func(v float64) Term { return F32(float32(v), "") }},
	} {
		x, y := &Var{ID: "x", Display: "x", S: w.sort}, &Var{ID: "y", Display: "y", S: w.sort}
		lit := func(v float64) Term { return Real(Float(v, "")) }
		inRange := func(v Term) Term {
			return And(FBin("<=", w.to(-1000), v, nil), FBin("<=", v, w.to(1000), nil))
		}
		near := func(op string, e float64) Term {
			d := Bin("-", Real(FBin(op, x, y, nil)), Bin(op, Real(x), Real(y)))
			return And(Bin("<=", lit(-e), d), Bin("<=", d, lit(e)))
		}
		hyps := []Term{inRange(x), inRange(y)}
		for _, c := range []struct {
			name  string
			goal  Term
			valid bool
		}{
			{"sum", near("+", 2000*w.ulp), true},
			{"difference", near("-", 2000*w.ulp), true},
			{"product", near("*", 1.0001e6*w.ulp), true},
			{"sum too tight", near("+", 1000*w.ulp), false},
			{"sum is not exact", near("+", 0), false},
		} {
			r, _, err := s.Check([]*Var{x, y}, hyps, c.goal)
			if err != nil {
				t.Fatalf("%s: %v", c.name, err)
			}
			if (r == Valid) != c.valid {
				t.Errorf("%v %s: got %v, want valid=%v", w.sort, c.name, r, c.valid)
			}
		}
	}
}

// TestSumErrorIsRelative samples the fact behind tgf_close_sum: a finite
// sum of two floats is off by at most |a + b| * 2^-53, with no absolute
// error (2^-24 for f32s), subnormal values included.
func TestSumErrorIsRelative(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	check := func(a, b, sum, ulp float64) {
		if math.IsInf(sum, 0) || math.IsNaN(sum) {
			return
		}
		exact := new(big.Rat).Add(new(big.Rat).SetFloat64(a), new(big.Rat).SetFloat64(b))
		err := new(big.Rat).Sub(new(big.Rat).SetFloat64(sum), exact)
		bound := new(big.Rat).Mul(exact.Abs(exact), new(big.Rat).SetFloat64(ulp))
		if err.Abs(err).Cmp(bound) > 0 {
			t.Fatalf("%v + %v = %v is off by more than the bound", a, b, sum)
		}
	}
	for i := 0; i < 40000; i++ {
		a, b := rng.Uint64(), rng.Uint64()
		if i%2 == 0 { // exponents close to each other, or both tiny
			b = a&^(1<<52-1)&^(1<<63) + uint64(rng.Intn(4))<<52 | b&(1<<52-1) | b&(1<<63)
		}
		if i%4 == 0 {
			a, b = a&(1<<54-1)|a&(1<<63), b&(1<<54-1)|b&(1<<63)
		}
		x, y := math.Float64frombits(a), math.Float64frombits(b)
		if !math.IsNaN(x) && !math.IsNaN(y) && !math.IsInf(x, 0) && !math.IsInf(y, 0) {
			check(x, y, x+y, 0x1p-53)
		}
		m, n := uint32(a>>32), uint32(b>>32)
		if i%4 == 0 {
			m, n = uint32(a)&(1<<25-1)|uint32(a)&(1<<31), uint32(b)&(1<<25-1)|uint32(b)&(1<<31)
		}
		u, v := math.Float32frombits(m), math.Float32frombits(n)
		if u == u && v == v && !math.IsInf(float64(u), 0) && !math.IsInf(float64(v), 0) {
			check(float64(u), float64(v), float64(u+v), 0x1p-24)
		}
	}
}
