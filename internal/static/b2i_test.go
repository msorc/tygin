package static

import "testing"

// Bools read as ints: reads of converted contents are converted reads,
// the reading is injective, and a failing proof over an uninterpreted
// function of converted contents still gets a model (Z3's array map,
// not a lambda).
func TestB2IAnswers(t *testing.T) {
	t.Setenv("TYGIN_CACHE", "off")
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	a := &Var{ID: "a", S: SArrBool}
	b := &Var{ID: "b", S: SArrBool}
	i := &Var{ID: "i", S: SInt}
	k := &Var{ID: "k", S: SBool}
	vars := []*Var{a, b, i, k}
	if r, _, _ := s.Check(vars, []Term{Select(a, i)}, Eq(Select(B2I(a), i), Int(1))); r != Valid {
		t.Errorf("a[i] ==> b2i(a)[i] == 1: got %v, want Valid", r)
	}
	if r, _, _ := s.Check(vars, []Term{Eq(B2I(k), B2I(Select(a, i)))}, Eq(k, Select(a, i))); r != Valid {
		t.Errorf("b2i is injective: got %v, want Valid", r)
	}
	dom := func(x Term) Term {
		return &UF{Name: "dom", Display: "dom", ArgSorts: []Sort{SArrInt}, Ret: SBool, Args: []Term{x}}
	}
	if r, _, _ := s.Check(vars, []Term{Eq(a, b)}, Eq(dom(B2I(a)), dom(B2I(b)))); r != Valid {
		t.Errorf("equal contents, equal views: got %v, want Valid", r)
	}
	if r, m, _ := s.Check(vars, nil, Eq(dom(B2I(a)), dom(B2I(b)))); r != Invalid || m == nil {
		t.Errorf("a failing proof over a converted array: got %v (model %v), want Invalid with a model", r, m != nil)
	}
	if got := B2I(Bool(true)); got != Int(1) {
		t.Errorf("B2I(true) = %v, want 1", got)
	}
	if got := Select(B2I(a), i).String(); got != "?a[?i]" { // printed as its argument
		t.Errorf("printed as %q, want ?a[?i]", got)
	}
}
