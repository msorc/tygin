package static

import (
	"testing"
	"time"
)

// TestCheap: a goal too hard for the work limit is given up in a small,
// fixed amount of work, and the answer is kept on disk, unlike one that
// depends on the clock. An ordinary goal is proved.
func TestCheap(t *testing.T) {
	t.Setenv("TYGIN_CACHE", t.TempDir())
	x, y, z := &Var{ID: "x", S: SInt}, &Var{ID: "y", S: SInt}, &Var{ID: "z", S: SInt}
	vars := []*Var{x, y, z}
	cube := func(v Term) Term { return Bin("*", v, Bin("*", v, v)) }
	hyps := []Term{Bin(">", x, Int(0)), Bin(">", y, Int(0)), Bin(">", z, Int(0))}
	hard := Not(Eq(Bin("+", cube(x), cube(y)), cube(z)))
	for run, asked := range []int{2, 0} {
		s, err := NewSolver()
		if err != nil {
			t.Skip(err)
		}
		start := time.Now()
		if r, err := s.Cheap(vars, hyps, hard); err != nil || r != Unknown {
			t.Fatalf("run %d: hard goal: %v, %v", run, r, err)
		}
		if d := time.Since(start); d > time.Duration(s.TimeoutMs)*time.Millisecond/2 {
			t.Errorf("run %d: gave up after %v", run, d)
		}
		if r, err := s.Cheap(vars, hyps, Bin(">", Bin("+", x, y), Int(1))); err != nil || r != Valid {
			t.Fatalf("run %d: easy goal: %v, %v", run, r, err)
		}
		if s.Queries() != asked {
			t.Errorf("run %d: asked the solver %d times, want %d", run, s.Queries(), asked)
		}
		// The process is used again: the limit must not outlive its query.
		if r, _, err := s.Check(vars, hyps, Bin(">", Bin("+", x, z), Int(1))); err != nil || r != Valid {
			t.Fatalf("run %d: after a limited query: %v, %v", run, r, err)
		}
		s.Close()
	}
}
