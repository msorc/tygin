package static

import (
	"strings"
	"testing"
)

func TestFloatArraySorts(t *testing.T) {
	for _, s := range []Sort{SFloat, SF32} {
		a := ArrayOf(s)
		if !a.IsArray() || !a.IsFloatArray() || ElemOf(a) != s || a.smt() != "(Array Int TgF)" {
			t.Errorf("contents of %s: sort %s, solver sort %s", s, a, a.smt())
		}
		if z := segZero(a); z.Sort() != s {
			t.Errorf("a slice of %s ends in a %s", a, z.Sort())
		}
	}
	if SArrInt.IsFloatArray() || SArr2Int.IsFloatArray() {
		t.Error("an int array is no float array")
	}
}

func TestHasNaN(t *testing.T) {
	for v, want := range map[string]bool{
		"nan": true, "[0: nan, others: 2.0]": true, "[others: nan]": true, "[1: 2.0, 4: nan]": true,
		"2.0": false, "[0: 1.0, others: inf]": false, "Banana": false,
	} {
		if got := HasNaN(v); got != want {
			t.Errorf("HasNaN(%q) = %v", v, got)
		}
	}
}

// openGoal opens only what the rounding facts need.
func TestOpenGoal(t *testing.T) {
	a := &Var{ID: "a", S: SArrFloat}
	k := &Var{ID: "k", S: SInt}
	all := func(body Term) Term { return &Quant{All: true, Vars: []*Var{k}, Body: body} }
	plain := all(FBin("<=", Float(0, ""), Select(a, k), nil))
	if vs, g := openGoal([]*Var{a}, plain); g != plain || len(vs) != 1 {
		t.Errorf("a goal without rounding changed to %s", g)
	}
	x := Select(a, k)
	vs, g := openGoal([]*Var{a}, all(FBin("==", FBin("+", x, x, nil), x, nil)))
	if strings.Contains(g.SMT(), "forall") || len(vs) != 2 {
		t.Errorf("a goal with rounding is %s over %d vars", g.SMT(), len(vs))
	}
}

func TestFloatArraySolver(t *testing.T) {
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	zero, one := Float(0, ""), Float(1, "")
	a := &Var{ID: "a", Display: "a", S: SArrFloat}
	b := &Var{ID: "b", Display: "b", S: SArrF32}
	i := &Var{ID: "i", Display: "i", S: SInt}
	j := &Var{ID: "j", Display: "j", S: SInt}
	k := &Var{ID: "k", S: SInt}
	nonneg := &Quant{All: true, Vars: []*Var{k}, Body: FBin("<=", zero, Select(a, k), nil)}
	sum := &Quant{All: true, Vars: []*Var{k}, Body: FBin("<=", zero, FBin("+", Select(a, k), one, nil), nil)}
	finite := func(x Term) Term { return Not(FCall("is_nan", x)) }
	for _, c := range []struct {
		name string
		vars []*Var
		hyps []Term
		goal Term
		want Result
	}{
		{"a store is read back, NaN too", []*Var{a, i}, nil, Eq(Select(Store(a, i, Select(a, j)), i), Select(a, j)), Valid},
		{"== of an element with itself fails for NaN", []*Var{a, i}, nil, FBin("==", Select(a, i), Select(a, i), nil), Invalid},
		{"and holds without", []*Var{a, i}, []Term{finite(Select(a, i))}, FBin("==", Select(a, i), Select(a, i), nil), Valid},
		{"another slot keeps its value", []*Var{a, i, j}, []Term{Bin("distinct", i, j)}, Eq(Select(Store(a, i, one), j), Select(a, j)), Valid},
		{"a fact about all reaches one", []*Var{a, i}, []Term{nonneg}, FBin("<=", zero, Select(a, i), nil), Valid},
		{"rounding under a forall", []*Var{a}, []Term{nonneg}, sum, Valid},
		// Only an f32's magnitude is bounded by the largest f32.
		{"an f32 element is of its width", []*Var{b, i}, []Term{FCall("is_finite", Select(b, i))},
			FBin("<=", FCall("to_float", Select(b, i)), Float(3.5e38, ""), nil), Valid},
	} {
		got, _, err := s.Check(c.vars, c.hyps, c.goal)
		if err != nil || got != c.want {
			t.Errorf("%s: %v, want %v (%v)", c.name, got, c.want, err)
		}
	}
	_, m, err := s.Check([]*Var{a}, []Term{Eq(a, Store(a, Int(1), Float(2.5, "")))}, FBin("==", Select(a, Int(1)), one, nil))
	if err != nil || !strings.Contains(m["a"], "2.5") {
		t.Errorf("counterexample a = %q (%v)", m["a"], err)
	}
}
