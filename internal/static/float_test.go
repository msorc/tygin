package static

import (
	"math"
	"testing"
)

func TestFloatFoldAndPrint(t *testing.T) {
	if got := FBin("+", Float(0.1, "0.1"), Float(0.2, "0.2"), nil); got.(FloatC).V != 0.30000000000000004 {
		t.Errorf("0.1 + 0.2 folds to %v", got)
	}
	if got := FBin("==", Float(math.NaN(), ""), Float(math.NaN(), ""), nil); got != Bool(false) {
		t.Errorf("nan == nan folds to %v", got)
	}
	x := &Var{ID: "x", Display: "x", S: SFloat}
	y := &Var{ID: "y", Display: "y", S: SFloat}
	for _, c := range []struct {
		t    Term
		want string
	}{
		{FBin("<=", FBin("+", x, y, nil), Float(1, "1.0"), nil), "x + y <= 1.0"},
		{FBin("*", FBin("+", x, y, nil), y, nil), "(x + y) * y"},
		{FBin("!=", x, y, nil), "!(x == y)"},
		{FCall("fneg", FCall("sqrt", x)), "-sqrt(x)"},
		{FCall("to_int", FBin("/", x, y, &Var{ID: "d", S: SBool})), "to_int(x / y)"},
	} {
		if got := c.t.String(); got != c.want {
			t.Errorf("printed %q, want %q", got, c.want)
		}
	}
	for v, want := range map[float64]string{1: "1.0", -2.5: "-2.5", 1e300: "1e+300", math.Inf(-1): "-inf"} {
		if got := FormatFloat(v); got != want {
			t.Errorf("FormatFloat(%v) = %q, want %q", v, got, want)
		}
	}
}

func TestFloatModelValues(t *testing.T) {
	for in, want := range map[string]string{
		"(tgf_num 1.5)":                "1.5",
		"(tgf_num (- 2.0))":            "-2.0",
		"(tgf_num (/ 1.0 3.0))":        "~0.3333333333333333",
		"(tgf_num (- (/ 1.0 4.0)))":    "-0.25",
		"tgf_nan":                      "nan",
		"(tgf_inf true)":               "inf",
		"(tgf_inf false)":              "-inf",
		"(tgf_num 0.0)":                "0.0",
		"(tgf_num 9007199254740993.0)": "~9.007199254740992e+15",
	} {
		if got := prettyValue(in); got != want {
			t.Errorf("prettyValue(%s) = %q, want %q", in, got, want)
		}
	}
}

// TestFloatSolver checks proofs and refutations over the float model,
// with the counterexample of a refutation.
func TestFloatSolver(t *testing.T) {
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	x := &Var{ID: "x", Display: "x", S: SFloat}
	y := &Var{ID: "y", Display: "y", S: SFloat}
	i := &Var{ID: "i", Display: "i", S: SInt}
	zero, one := Float(0, ""), Float(1, "")
	le := func(a, b Term) Term { return FBin("<=", a, b, nil) }
	for _, c := range []struct {
		name  string
		hyps  []Term
		goal  Term
		valid bool
		cex   string // the value of x in the counterexample
	}{
		{"sum of non-negatives", []Term{le(zero, x), le(zero, y)}, le(zero, FBin("+", x, y, nil)), true, ""},
		{"product in the unit square", []Term{le(zero, x), le(x, one), le(zero, y), le(y, one)}, le(FBin("*", x, y, nil), one), true, ""},
		{"x == x fails for NaN", nil, FBin("==", x, x, nil), false, "nan"},
		{"sqrt of non-negative", []Term{le(zero, x)}, le(zero, FCall("sqrt", x)), true, ""},
		{"small integers are exact", []Term{Bin("<=", Int(0), i), Bin("<=", i, Int(1000))},
			FBin("==", FBin("+", FCall("to_float", i), one, nil), FCall("to_float", Bin("+", i, Int(1))), nil), true, ""},
		{"to_int of a bounded float", []Term{le(zero, x), FBin("<", x, Float(10, ""), nil)},
			And(Bin("<=", Int(0), FCall("to_int", x)), Bin("<", FCall("to_int", x), Int(10))), true, ""},
		{"x - 1.0 may be negative", []Term{le(zero, x), le(x, Float(0.5, ""))}, le(zero, FBin("-", x, one, nil)), false, ""},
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
