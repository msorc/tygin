package static

import (
	"fmt"
	"math"
	"testing"
)

// divSpecials are the dividends and divisors of the tests below: both
// zeros, subnormals, the extremes, infinities and NaN of each width.
func divSpecials(w32 bool) []float64 {
	neg0 := math.Copysign(0, -1)
	vs := []float64{0, neg0, 1, -1, 0.1, -3, math.Inf(1), math.Inf(-1), math.NaN()}
	if w32 {
		return append(vs, float64(float32(0.1)), math.SmallestNonzeroFloat32, -math.SmallestNonzeroFloat32, 0x1p-126, math.MaxFloat32, -math.MaxFloat32)
	}
	return append(vs, math.SmallestNonzeroFloat64, -math.SmallestNonzeroFloat64, 0x1p-1022, math.MaxFloat64, -math.MaxFloat64)
}

// hwDiv divides on the hardware, in the width asked for.
func hwDiv(a, b float64, w32 bool) float64 {
	if w32 {
		return float64(float32(a) / float32(b))
	}
	return a / b
}

// TestLitZeroDivSound compares the quotient by a zero of known sign with
// the hardware's, for every special dividend: folded literals give it
// exactly, and for a dividend the solver sees as a variable the model
// proves it, and proves no other value.
func TestLitZeroDivSound(t *testing.T) {
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	same := func(a, b float64) bool { return a == b || a != a && b != b }
	for _, w32 := range []bool{false, true} {
		sort, lit := SFloat, func(v float64) Term { return Float(v, "") }
		if w32 {
			sort, lit = SF32, func(v float64) Term { return F32(float32(v), "") }
		}
		is := func(x Term, v float64) Term {
			if v != v {
				return FCall("is_nan", x)
			}
			return Eq(x, lit(v))
		}
		for _, neg := range []bool{false, true} {
			zero := 0.0
			if neg {
				zero = math.Copysign(0, -1)
			}
			for i, a := range divSpecials(w32) {
				if w32 {
					a = float64(float32(a))
				}
				want := hwDiv(a, zero, w32)
				name := fmt.Sprintf("%v / %v (f32 %v)", a, zero, w32)
				got, ok := FBin("/", lit(a), lit(zero), LitZeroDiv(lit(a), neg)).(FloatC)
				if !ok || !same(got.V, want) || got.W32 != w32 {
					t.Errorf("%s folds to %v, the hardware gives %v", name, got, want)
				}
				x := &Var{ID: fmt.Sprintf("x%d", i), S: sort}
				q := FBin("/", x, lit(zero), LitZeroDiv(x, neg))
				hyps := []Term{is(x, a)}
				for _, v := range []float64{math.Inf(1), math.Inf(-1), math.NaN()} {
					r, _, err := s.Check([]*Var{x}, hyps, is(q, v))
					if err != nil {
						t.Fatal(err)
					}
					if (r == Valid) != same(v, want) {
						t.Errorf("%s is %v: got %v, the hardware gives %v", name, v, r, want)
					}
				}
			}
		}
	}
}

// TestUnknownZeroDiv checks that a divisor whose zero has no known sign
// keeps both infinities possible, also when its term is a literal: the
// terms of 0.0 and -0.0 are the same value.
func TestUnknownZeroDiv(t *testing.T) {
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	for _, lit := range []func(float64) Term{
		func(v float64) Term { return Float(v, "") },
		func(v float64) Term { return F32(float32(v), "") },
	} {
		one := lit(1)
		y := &Var{ID: "y", S: one.Sort()}
		dz := &Var{ID: "dz", S: SBool}
		for _, zero := range []float64{0, math.Copysign(0, -1)} {
			z := lit(zero)
			for _, q := range []Term{
				FBin("/", one, z, dz), FBin("/", one, z, FloatDivZero(one, z)),
				FBin("/", one, y, dz), FBin("/", one, y, FloatDivZero(one, y)),
			} {
				for _, goal := range []Term{FBin("<", lit(0), q, nil), FBin("<", q, lit(0), nil)} {
					r, _, err := s.Check([]*Var{y, dz}, []Term{Eq(y, z)}, goal)
					if err != nil {
						t.Fatal(err)
					}
					if r == Valid {
						t.Errorf("proved %s for a zero of unknown sign", goal)
					}
				}
			}
		}
	}
}
