package static

import (
	"strings"
	"testing"
)

func TestStructSorts(t *testing.T) {
	fields := []StructField{{Name: "n", Sort: SInt}, {Name: "on", Sort: SBool}, {Name: "pos.x", Sort: SF32}}
	s := StructSort("part", fields)
	if StructSort("part", fields) != s {
		t.Error("the same struct has two sorts")
	}
	if StructSort("part", fields[:2]) == s || StructSort("other", fields) == s {
		t.Error("two structs share a sort")
	}
	a := ArrayOf(s)
	if !s.IsStruct() || s.IsArray() || s.IsStructArray() || !a.IsStructArray() || !a.IsArray() || a.IsStruct() || ElemOf(a) != s {
		t.Errorf("%s and its contents %s", s, a)
	}
	if a.String() != "arr(part)" {
		t.Errorf("contents print as %s", a)
	}
	x := &Var{ID: "x", Display: "x", S: SF32}
	v := Struct(s, []Term{Int(1), Bool(true), x})
	if Field(v, 2) != Term(x) {
		t.Errorf("field of a constructor is %s", Field(v, 2))
	}
	arr := &Var{ID: "a", Display: "a", S: a}
	f := Field(Select(arr, Int(0)), 2)
	if f.Sort() != SF32 || f.String() != "a[0].pos.x" || v.String() != "part { n: 1, on: true, pos.x: x }" {
		t.Errorf("printed %s (%s), %s", f, f.Sort(), v)
	}
	got := Subst(Eq(Select(arr, Int(0)), v), map[string]Term{"x": F32(2, "")})
	if got.String() != "same_value(a[0], part { n: 1, on: true, pos.x: 2.0f32 })" {
		t.Errorf("substituted: %s", got)
	}
}

func TestStructArraySolver(t *testing.T) {
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	pt := StructSort("pt", []StructField{{Name: "n", Sort: SInt}, {Name: "x", Sort: SFloat}})
	a := &Var{ID: "a", Display: "a", S: ArrayOf(pt)}
	i := &Var{ID: "i", Display: "i", S: SInt}
	j := &Var{ID: "j", Display: "j", S: SInt}
	k := &Var{ID: "k", S: SInt}
	one := Float(1, "")
	el := func(i Term) Term { return Select(a, i) }
	set := Store(a, i, Struct(pt, []Term{Field(el(i), 0), one}))
	for _, c := range []struct {
		name string
		hyps []Term
		goal Term
		want Result
	}{
		{"the field written", nil, FBin("==", Field(Select(set, i), 1), one, nil), Valid},
		{"another field stays", nil, Eq(Field(Select(set, i), 0), Field(el(i), 0)), Valid},
		{"another element stays", []Term{Bin("distinct", i, j)}, Eq(Select(set, j), el(j)), Valid},
		{"which may be the same one", nil, Eq(Select(set, j), el(j)), Invalid},
		{"equal fields make equal structs", []Term{Eq(Field(el(i), 0), Field(el(j), 0)), Eq(Field(el(i), 1), Field(el(j), 1))}, Eq(el(i), el(j)), Valid},
		{"a forall about a field", []Term{&Quant{All: true, Vars: []*Var{k}, Body: FBin("<=", Field(el(k), 1), one, nil)}},
			FBin("<=", FBin("-", Field(el(i), 1), one, nil), Float(0, ""), nil), Valid},
		{"a slice", nil, Eq(Select(Seg(a, i, Bin("+", i, Int(2))), Int(1)), el(Bin("+", i, Int(1)))), Valid},
	} {
		got, _, err := s.Check([]*Var{a, i, j}, c.hyps, c.goal)
		if err != nil || got != c.want {
			t.Errorf("%s: %v, want %v (%v)", c.name, got, c.want, err)
		}
	}
	_, m, err := s.Check([]*Var{a}, []Term{Eq(Field(el(Int(1)), 1), Float(2.5, ""))}, FBin("==", Field(el(Int(1)), 1), one, nil))
	if err != nil || !strings.Contains(m["a"], "pt { n: ") || !strings.Contains(m["a"], "x: 2.5 }") {
		t.Errorf("counterexample a = %q (%v)", m["a"], err)
	}
}
