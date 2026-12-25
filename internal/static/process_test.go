package static

import (
	"context"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

func fakeSolver(t *testing.T, body string) *Solver {
	t.Helper()
	if runtime.GOOS == "windows" {
		t.Skip("the solver is a shell script")
	}
	path := filepath.Join(t.TempDir(), "solver")
	if err := os.WriteFile(path, []byte("#!/bin/sh\n"+body+"\n"), 0755); err != nil {
		t.Fatal(err)
	}
	t.Setenv("TYGIN_SMT", path)
	t.Setenv("TYGIN_CACHE", "off")
	s, err := NewSolver()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(s.Close)
	return s
}

// A query whose context ends is stopped at once and answers
// "canceled", not "timeout": nothing was decided about the goal.
func TestSolverCanceled(t *testing.T) {
	for _, oneShot := range []bool{false, true} {
		s := fakeSolver(t, "exec sleep 4")
		s.OneShot = oneShot
		ctx, cancel := context.WithTimeout(context.Background(), 100*time.Millisecond)
		start := time.Now()
		got := s.askContext(ctx, strings.Repeat(" ", 1<<20))
		cancel()
		if got != "canceled" || time.Since(start) > 2*time.Second || len(s.idle) != 0 || len(s.slots) != 0 {
			t.Fatalf("oneShot=%t: %q after %v, %d idle, %d slots", oneShot, got, time.Since(start), len(s.idle), len(s.slots))
		}
	}
}

func TestRetryTransientAnswer(t *testing.T) {
	for _, result := range []string{"timeout", "unknown"} {
		t.Run(result, func(t *testing.T) {
			marker := filepath.Join(t.TempDir(), "asked")
			t.Setenv("ASKED", marker)
			s := fakeSolver(t, `cat >/dev/null
if test -f "$ASKED"; then echo unsat; else touch "$ASKED"; echo `+result+`; fi`)
			s.OneShot = true
			s.RetryFailures = true
			for i, want := range []Result{Timeout, Valid, Valid} {
				if i == 0 && result == "unknown" {
					want = Unknown
				}
				if got, _, err := s.answer("", nil, limit{}); err != nil || got != want {
					t.Fatalf("attempt %d: %v, %v", i, got, err)
				}
			}
			if s.Queries() != 2 {
				t.Fatalf("got %d queries, want 2", s.Queries())
			}
		})
		// A one-off run keeps the failure: asking again would cost
		// another full timeout for the same answer.
		t.Run(result+"/kept", func(t *testing.T) {
			marker := filepath.Join(t.TempDir(), "asked")
			t.Setenv("ASKED", marker)
			s := fakeSolver(t, `cat >/dev/null
if test -f "$ASKED"; then echo unsat; else touch "$ASKED"; echo `+result+`; fi`)
			s.OneShot = true
			want := Timeout
			if result == "unknown" {
				want = Unknown
			}
			for i := 0; i < 2; i++ {
				if got, _, err := s.answer("", nil, limit{}); err != nil || got != want {
					t.Fatalf("attempt %d: %v, %v", i, got, err)
				}
			}
			if s.Queries() != 1 {
				t.Fatalf("got %d queries, want 1", s.Queries())
			}
		})
	}
}

// A query past its own deadline (the solver's context still live) is
// stopped and answers "timeout", leaving no process or slot behind.
func TestSolverDeadline(t *testing.T) {
	for _, oneShot := range []bool{false, true} {
		s := fakeSolver(t, "exec sleep 4")
		s.OneShot = oneShot
		s.TimeoutMs = 0
		s.slack = 100 * time.Millisecond
		start := time.Now()
		got := s.ask(strings.Repeat(" ", 1<<20))
		if got != "timeout" || time.Since(start) > 2*time.Second || len(s.idle) != 0 || len(s.slots) != 0 {
			t.Fatalf("oneShot=%t: %q after %v, %d idle, %d slots", oneShot, got, time.Since(start), len(s.idle), len(s.slots))
		}
	}
}

// A canceled query is neither counted nor cached: asked again on a live
// solver, it goes to the solver.
func TestCanceledNotCached(t *testing.T) {
	s := fakeSolver(t, "cat >/dev/null; echo unsat")
	s.OneShot = true
	live := s.ctx
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	s.ctx = ctx
	if got, _, err := s.answer("", nil, limit{}); err != nil || got != Canceled {
		t.Fatalf("canceled: %v, %v", got, err)
	}
	s.ctx = live
	if got, _, err := s.answer("", nil, limit{}); err != nil || got != Valid {
		t.Fatalf("after cancel: %v, %v", got, err)
	}
	if s.Queries() != 1 {
		t.Fatalf("got %d queries, want 1", s.Queries())
	}
}
