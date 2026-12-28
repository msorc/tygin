package static

import "testing"

func TestStringPrecedence(t *testing.T) {
	n := &Var{ID: "n1", Display: "n", S: SInt}
	i := &Var{ID: "i1", Display: "i", S: SInt}
	b := &Var{ID: "b1", Display: "b", S: SBool}
	cases := []struct {
		t    Term
		want string
	}{
		{TruncDiv(Bin("*", Int(3), n), Int(4)), "3 * n / 4"},
		{TruncMod(Bin("+", n, Int(1)), Int(3)), "(n + 1) % 3"},
		{Bin("-", n, Bin("-", i, Int(1))), "n - (i - 1)"},
		{Bin("-", Bin("-", n, i), Int(1)), "n - i - 1"},
		{And(Bin("<=", Int(0), i), Bin("<", i, n)), "0 <= i && i < n"},
		{Or(And(b, b), b), "b && b || b"},
		{And(Or(b, b), b), "(b || b) && b"},
		{Implies(Implies(b, b), b), "(b ==> b) ==> b"},
		{Implies(b, Implies(b, b)), "b ==> b ==> b"},
		{Eq(n, Ite(b, i, n)), "n == (if b { i } else { n })"},
		{Not(Bin("<", i, n)), "!(i < n)"},
		{Neg(Bin("+", i, n)), "-(i + n)"},
		{Bin("*", Int(-1), n), "-1 * n"},
		{Eq(Bin("distinct", n, Int(0)), Bool(true)), "n != 0"},
		{Eq(b, Bool(false)), "!b"},
		{Eq(b, &Var{ID: "c1", Display: "c", S: SBool}), "b == c"},
		{Eq(b, Bin("<", i, n)), "b <==> i < n"},
		{Eq(Bin("=", i, n), And(b, b)), "i == n <==> b && b"},
		{Implies(b, Eq(b, Bin("<", i, n))), "b ==> (b <==> i < n)"},
		{Eq(b, Eq(b, Bin("<", i, n))), "b <==> (b <==> i < n)"},
	}
	for _, c := range cases {
		if got := c.t.String(); got != c.want {
			t.Errorf("got %q, want %q", got, c.want)
		}
	}
}

func TestTruncSMT(t *testing.T) {
	a := &Var{ID: "a", Display: "a", S: SInt}
	b := &Var{ID: "b", Display: "b", S: SInt}
	// The solver sees C's truncating division over SMT's Euclidean div.
	if got, want := TruncDiv(a, b).SMT(), "(ite (>= a 0) (div a b) (- (div (- a) b)))"; got != want {
		t.Errorf("div: got %s, want %s", got, want)
	}
	if got, want := TruncMod(a, b).SMT(), "(- a (* b (ite (>= a 0) (div a b) (- (div (- a) b)))))"; got != want {
		t.Errorf("mod: got %s, want %s", got, want)
	}
	if got := TruncDiv(Int(-7), Int(2)); got != Int(-3) {
		t.Errorf("-7 / 2 folded to %s", got)
	}
	if got := TruncMod(Int(-7), Int(2)); got != Int(-1) {
		t.Errorf("-7 %% 2 folded to %s", got)
	}
	if got := Subst(TruncDiv(a, b), map[string]Term{"a": Int(9), "b": Int(2)}); got != Int(4) {
		t.Errorf("9 / 2 after Subst is %s", got)
	}
}

func TestEval(t *testing.T) {
	n := &Var{ID: "n", S: SInt}
	i := &Var{ID: "i", S: SInt}
	m := map[string]string{"n": "2", "i": "-7"}
	cases := []struct {
		t    Term
		want int64
	}{
		{Bin("-", n, i), 9},
		{TruncDiv(i, n), -3},
		{TruncMod(i, n), -1},
		{Bin("div", i, n), -4},
		{Bin("mod", i, n), 1},
		{Ite(Bin("<", i, n), Int(1), Int(0)), 1},
	}
	for _, c := range cases {
		got, ok := Eval(c.t, m)
		if !ok || got != c.want {
			t.Errorf("%s = %d (%v), want %d", c.t, got, ok, c.want)
		}
	}
	if _, ok := Eval(Bin("+", n, &Var{ID: "x", S: SInt}), m); ok {
		t.Error("a var missing from the model should not evaluate")
	}
}

func TestPrettyLet(t *testing.T) {
	v := "(let ((a!1 (store ((as const (Array Int Int)) 14) 1 5))) (store a!1 (- 1) 3))"
	if got, want := prettyValue(v), "[-1: 3, 1: 5, others: 14]"; got != want {
		t.Errorf("got %s, want %s", got, want)
	}
}

// The contents of an array of rows: each row without its length (-1).
func TestPrettyRows(t *testing.T) {
	v := "(store ((as const (Array Int (Array Int Int))) ((as const (Array Int Int)) 0)) 2 (store (store ((as const (Array Int Int)) 7) (- 1) 3) 0 5))"
	if got, want := prettyValue(v), "[2: [0: 5, others: 7], others: [others: 0]]"; got != want {
		t.Errorf("got %s, want %s", got, want)
	}
}
