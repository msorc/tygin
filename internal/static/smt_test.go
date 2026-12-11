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
