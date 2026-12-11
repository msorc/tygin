package static

import (
	"strings"
	"testing"
)

// borderline is the postcondition query of examples/ghosts.tgn's
// clamp_reverse when its reversal invariant was one quantifier over both
// ends ('a[k] == mid[n-1-k] && a[n-1-k] == mid[k]'). In Z3's incremental
// mode it is proved or times out depending on the solver's state, so a
// process that had solved other queries before answered differently from
// a fresh one.
const borderline = `(declare-fun spec_mset ((Array Int Int) Int) (Array Int Int))
(declare-const v0 Int)
(declare-const v1 Int)
(declare-const v3 (Array Int Int))
(declare-const v4 (Array Int Int))
(declare-const v6 (Array Int Int))
(declare-const v7 Int)
(declare-const v8 Int)
(declare-const v9 (Array Int Int))
(declare-const v12 (Array Int Int))
(assert (>= v0 0))
(assert (and (<= 0 v1) (<= v1 (ite (<= 0 v0) v0 0))))
(assert (forall ((v2 Int)) (=> (and (<= 0 v2) (< v2 v1)) (and (>= (select v3 v2) 0) (or (= (select v3 v2) (select v4 v2)) (= (select v3 v2) 0))))))
(assert (forall ((v5 Int)) (=> (and (<= v1 v5) (< v5 v0)) (= (select v3 v5) (select v4 v5)))))
(assert (= v1 (ite (<= 0 v0) v0 0)))
(assert (= v6 v3))
(assert (= v7 0))
(assert (and (and (<= 0 v8) (<= v8 (ite (>= v0 0) (div v0 2) (- (div (- v0) 2))))) (= (spec_mset v9 v0) (spec_mset v6 v0))))
(assert (forall ((v10 Int)) (=> (and (<= 0 v10) (< v10 v8)) (and (= (select v9 v10) (select v6 (- (- v0 1) v10))) (= (select v9 (- (- v0 1) v10)) (select v6 v10))))))
(assert (forall ((v11 Int)) (=> (and (<= v8 v11) (< v11 (- v0 v8))) (= (select v9 v11) (select v6 v11)))))
(assert (not (< v8 (ite (>= v0 0) (div v0 2) (- (div (- v0) 2))))))
(assert (= v12 v9))
(assert (not (forall ((v13 Int)) (=> (and (<= 0 v13) (< v13 v0)) (>= (select v12 v13) 0)))))
`

// warmups are small queries (proved and refuted) that leave state
// behind in a process that does not reset between queries.
var warmups = []string{
	"(declare-const x Int)\n(assert (> x 0))\n(assert (not (> x 0)))\n",
	"(declare-const x Int)\n(assert (> x 0))\n",
	"(declare-const a (Array Int Int))\n(declare-const n Int)\n(assert (forall ((k Int)) (=> (and (<= 0 k) (< k n)) (>= (select a k) 0))))\n(assert (> n 3))\n(assert (not (>= (select a 2) 0)))\n",
}

func answer(text string) string {
	first, _, _ := strings.Cut(text, "\n")
	return strings.TrimSpace(first)
}

// A query the solver cannot finish in time answers Timeout, both from
// a pooled process and from the one-shot fallback, so the checker can
// say "ran out of time" rather than "gave up".
func TestTimeoutAnswer(t *testing.T) {
	t.Setenv("TYGIN_CACHE", "off")
	for _, oneShot := range []bool{false, true} {
		s, err := NewSolver()
		if err != nil {
			t.Skip(err)
		}
		s.TimeoutMs = 300
		s.OneShot = oneShot
		x := &Var{ID: "x", S: SInt}
		y := &Var{ID: "y", S: SInt}
		z := &Var{ID: "z", S: SInt}
		cube := func(v Term) Term { return Bin("*", v, Bin("*", v, v)) }
		hyps := []Term{Bin(">", x, Int(0)), Bin(">", y, Int(0)), Bin(">", z, Int(0))}
		goal := Not(Eq(Bin("+", cube(x), cube(y)), cube(z)))
		r, _, err := s.Check([]*Var{x, y, z}, hyps, goal)
		s.Close()
		if err != nil {
			t.Fatal(err)
		}
		if r != Timeout {
			t.Errorf("one-shot %v: got %v, want Timeout", oneShot, r)
		}
	}
}

// Slices are total lambdas: a failing slice proof gets a model (not
// 'unknown'), and a write into the array is a write into the slice.
func TestSegAnswers(t *testing.T) {
	t.Setenv("TYGIN_CACHE", "off")
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	a := &Var{ID: "a", S: SArrInt}
	i := &Var{ID: "i", S: SInt}
	j := &Var{ID: "j", S: SInt}
	p := &Var{ID: "p", S: SInt}
	vars := []*Var{a, i, j, p}
	in := []Term{Bin("<=", Int(0), i), Bin("<=", i, p), Bin("<", p, j)}
	// Element 0 of a[i..j] is a[i] (valid) but not a[0] (refuted).
	if r, _, _ := s.Check(vars, in, Eq(Select(Seg(a, i, j), Int(0)), Select(a, i))); r != Valid {
		t.Errorf("a[i..j][0] == a[i]: got %v, want Valid", r)
	}
	if r, _, _ := s.Check(vars, in, Eq(Select(Seg(a, i, j), Int(0)), Select(a, Int(0)))); r != Invalid {
		t.Errorf("a[i..j][0] == a[0]: got %v, want Invalid", r)
	}
	// A store at p inside the slice is a store at p - i into it.
	got := Seg(Store(a, p, Int(7)), i, j)
	want := Store(Seg(a, i, j), Bin("-", p, i), Int(7))
	if r, _, _ := s.Check(vars, in, Eq(got, want)); r != Valid {
		t.Errorf("slice of a store: got %v, want Valid", r)
	}
	// Refuting an equality of whole arrays needs a model of the lambda,
	// which Z3 may not build: then it gives up at once (not a timeout).
	if r, _, _ := s.Check(vars, in[:2], Eq(got, want)); r == Valid || r == Timeout {
		t.Errorf("slice of a store anywhere: got %v, want Invalid or Unknown", r)
	}
}

// A pooled process must answer a query as a fresh one does, whatever it
// solved before: otherwise a borderline proof passes or fails depending
// on how parallel checking spread the queries over processes.
func TestAnswerIndependentOfHistory(t *testing.T) {
	if testing.Short() {
		t.Skip("runs the solver into its timeout")
	}
	mk := func() *Solver {
		t.Setenv("TYGIN_CACHE", "off")
		t.Setenv("TYGIN_SMT_ONESHOT", "")
		s, err := NewSolver()
		if err != nil {
			t.Skip(err)
		}
		s.TimeoutMs = 1500
		t.Cleanup(s.Close)
		return s
	}
	fresh := answer(mk().ask(borderline))
	for i := range warmups {
		s := mk()
		for _, w := range warmups[:i+1] {
			if a := answer(s.ask(w)); a != "sat" && a != "unsat" {
				t.Fatalf("warm-up query answered %q", a)
			}
		}
		if got := answer(s.ask(borderline)); got != fresh {
			t.Errorf("after %d warm-up queries the answer is %q, from a fresh process %q", i+1, got, fresh)
		}
	}
	// The one-shot fallback asks in the same (incremental) mode.
	s := mk()
	s.OneShot = true
	if got := answer(s.ask(borderline)); got != fresh {
		t.Errorf("one-shot answer %q, pooled %q", got, fresh)
	}
}
