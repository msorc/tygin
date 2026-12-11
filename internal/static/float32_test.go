package static

import (
	"fmt"
	"math"
	"math/rand"
	"testing"
)

func TestF32FoldAndPrint(t *testing.T) {
	a, b := F32(0.1, ""), F32(0.2, "")
	if got := FBin("+", a, b, nil).(FloatC); !got.W32 || float32(got.V) != float32(0.1)+float32(0.2) {
		t.Errorf("0.1f32 + 0.2f32 folds to %v", got)
	}
	if got := FCall("to_f32", Int(16777217)).(FloatC); got.V != 16777216 || !got.W32 {
		t.Errorf("to_f32(16777217) folds to %v", got)
	}
	if got := FCall("to_float", F32(0.1, "")).(FloatC); got.W32 || got.V != float64(float32(0.1)) {
		t.Errorf("to_float(0.1f32) folds to %v", got)
	}
	if got := FCall("sqrt", F32(2, "")).(FloatC); float32(got.V) != float32(math.Sqrt(2)) {
		t.Errorf("sqrt(2.0f32) folds to %v", got)
	}
	if s := F32(0.1, "").String(); s != "0.1f32" {
		t.Errorf("0.1f32 prints as %q", s)
	}
	x := &Var{ID: "x", Display: "x", S: SF32}
	if s := FBin("<=", FBin("*", x, F32(2, "2.0f32"), nil), F32(1, ""), nil).String(); s != "x * 2.0f32 <= 1.0f32" {
		t.Errorf("printed %q", s)
	}
	if FBin("+", x, x, nil).Sort() != SF32 || FCall("to_float", x).Sort() != SFloat || FCall("sqrt", x).Sort() != SF32 {
		t.Errorf("wrong sorts of f32 operations")
	}
	for in, want := range map[string]string{
		"0.10000000149011612": "0.1",
		"~0.1":                "~0.1",
		"0.1":                 "~0.1", // a double that is no f32
		"16777216.0":          "16777216.0",
		"nan":                 "nan",
		"-inf":                "-inf",
	} {
		if got := f32Value(in); got != want {
			t.Errorf("f32Value(%s) = %q, want %q", in, got, want)
		}
	}
}

// TestF32ModelSound checks the f32 model against real binary32
// arithmetic (Go's float32 is IEEE single precision, round to nearest
// even, as C's float on x86-64 and arm64): for sampled operands, the
// facts the model gives must allow the result the hardware computes. A
// batch of equations x_i op y_i == r_i is asked at once; "valid" for
// its negation would mean the model rules the real results out.
func TestF32ModelSound(t *testing.T) {
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	rng := rand.New(rand.NewSource(1))
	special := []float32{0, 1, -1, 0.5, 0.1, 3, 16777216, 16777215, -16777217, math.MaxFloat32, -math.MaxFloat32,
		math.SmallestNonzeroFloat32, 1.1754944e-38, 3.4e38, 1e-40, 7, 1e10, float32(math.Inf(1))}
	sample := func() float32 {
		switch rng.Intn(4) {
		case 0:
			return special[rng.Intn(len(special))]
		case 1:
			return float32(rng.Intn(40000000) - 20000000) // ints around 2^24
		case 2:
			return float32(rng.NormFloat64() * 1000)
		}
		return math.Float32frombits(rng.Uint32()) // any bit pattern, NaN included
	}
	lit := func(v float32) Term { return F32(v, "") }
	eq := func(a Term, want float32) Term {
		if want != want {
			return FCall("is_nan", a)
		}
		return Eq(a, lit(want)) // structural: tgf_num(r) or tgf_inf(sign)
	}
	ops := []string{"+", "-", "*", "/", "sqrt", "to_f32", "to_f32i", "to_float"}
	for batch := 0; batch < 12; batch++ {
		var vars []*Var
		var hyps, goals []Term
		var what []string
		for k := 0; k < 12; k++ {
			op := ops[rng.Intn(len(ops))]
			x := &Var{ID: fmt.Sprintf("x%d_%d", batch, k), S: SF32}
			y := &Var{ID: fmt.Sprintf("y%d_%d", batch, k), S: SF32}
			a, b := sample(), sample()
			vars = append(vars, x, y)
			hyps = append(hyps, eq(x, a), eq(y, b))
			var term Term
			var want float32
			switch op {
			case "sqrt":
				term, want = FCall("sqrt", x), float32(math.Sqrt(float64(a)))
			case "to_f32": // from a double near a
				d := float64(a) * (1 + rng.NormFloat64()*1e-7)
				dv := &Var{ID: fmt.Sprintf("d%d_%d", batch, k), S: SFloat}
				vars = append(vars, dv)
				hyps = append(hyps, Eq(dv, Float(d, "")))
				if math.IsNaN(d) {
					hyps[len(hyps)-1] = FCall("is_nan", dv)
				}
				term, want = FCall("to_f32", dv), float32(d)
			case "to_f32i":
				n := int64(rng.Intn(1<<26)) - 1<<25
				if rng.Intn(3) == 0 {
					n = rng.Int63() - 1<<62
				}
				iv := &Var{ID: fmt.Sprintf("i%d_%d", batch, k), S: SInt}
				vars = append(vars, iv)
				hyps = append(hyps, Eq(iv, Int(n)))
				term, want = FCall("to_f32", iv), float32(n)
			case "to_float":
				term = FCall("to_float", x)
				goals = append(goals, eqDouble(term, float64(a)))
				what = append(what, fmt.Sprintf("to_float(%v)", a))
				continue
			default:
				var r float32
				switch op {
				case "+":
					r = a + b
				case "-":
					r = a - b
				case "*":
					r = a * b
				case "/":
					if b == 0 { // the sign of an infinite quotient is not modelled
						b = 2
						hyps[len(hyps)-1] = eq(y, b)
					}
					r = a / b
				}
				term, want = FBin(op, x, y, &Var{ID: "dz", S: SBool}), r
			}
			goals = append(goals, eq(term, want))
			what = append(what, fmt.Sprintf("%s(%v, %v) = %v", op, a, b, want))
		}
		r, _, err := s.Check(vars, hyps, Not(And(goals...)))
		if err != nil {
			t.Fatal(err)
		}
		if r == Valid {
			// Find the culprit for the message.
			for i, g := range goals {
				if r1, _, _ := s.Check(vars, hyps, Not(g)); r1 == Valid {
					t.Errorf("the f32 model rules out the hardware's %s", what[i])
				}
			}
			t.Errorf("batch %d: the model rules out real f32 results", batch)
		}
	}
}

// eqDouble is a == v for a double v (NaN: is_nan).
func eqDouble(a Term, v float64) Term {
	if math.IsNaN(v) {
		return FCall("is_nan", a)
	}
	return Eq(a, Float(v, ""))
}

// TestF32Solver checks proofs and refutations over f32s.
func TestF32Solver(t *testing.T) {
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	x := &Var{ID: "x", Display: "x", S: SF32}
	y := &Var{ID: "y", Display: "y", S: SF32}
	i := &Var{ID: "i", Display: "i", S: SInt}
	zero, one := F32(0, ""), F32(1, "")
	le := func(a, b Term) Term { return FBin("<=", a, b, nil) }
	for _, c := range []struct {
		name  string
		hyps  []Term
		goal  Term
		valid bool
		cex   string
	}{
		{"sum of non-negatives", []Term{le(zero, x), le(zero, y)}, le(zero, FBin("+", x, y, nil)), true, ""},
		{"product in the unit square", []Term{le(zero, x), le(x, one), le(zero, y), le(y, one)}, le(FBin("*", x, y, nil), one), true, ""},
		{"x == x fails for NaN", nil, FBin("==", x, x, nil), false, "nan"},
		{"small integers are exact", []Term{Bin("<=", Int(0), i), Bin("<=", i, Int(1000))},
			FBin("==", FBin("+", FCall("to_f32", i), one, nil), FCall("to_f32", Bin("+", i, Int(1))), nil), true, ""},
		{"integers above 2^24 are not exact", []Term{Bin("<=", Int(16777216), i), Bin("<=", i, Int(16777300))},
			FBin("==", FCall("to_float", FCall("to_f32", i)), FCall("to_float", i), nil), false, ""},
		{"to_float of an f32 is exact", []Term{le(zero, x)}, le(Float(0, ""), FCall("to_float", x)), true, ""},
		{"widening and narrowing back", []Term{FCall("is_finite", x)}, FBin("==", FCall("to_f32", FCall("to_float", x)), x, nil), true, ""},
		{"to_int of a bounded f32", []Term{le(zero, x), FBin("<", x, F32(10, ""), nil)},
			And(Bin("<=", Int(0), FCall("to_int", x)), Bin("<", FCall("to_int", x), Int(10))), true, ""},
		{"x - 1 may be negative", []Term{le(zero, x), le(x, F32(0.5, ""))}, le(zero, FBin("-", x, one, nil)), false, ""},
		{"f32 overflows sooner than a double", []Term{le(F32(2e38, ""), x)}, FCall("is_finite", FBin("+", x, x, nil)), false, ""},
		{"sqrt of non-negative", []Term{le(zero, x)}, le(zero, FCall("sqrt", x)), true, ""},
	} {
		r, m, err := s.Check([]*Var{x, y, i}, c.hyps, c.goal)
		if err != nil {
			t.Fatalf("%s: %v", c.name, err)
		}
		if (r == Valid) != c.valid {
			t.Errorf("%s: got %v, want valid=%v", c.name, r, c.valid)
			continue
		}
		if c.cex != "" && m["x"] != c.cex {
			t.Errorf("%s: counterexample x = %q, want %q", c.name, m["x"], c.cex)
		}
	}
}
