package static

import (
	"strings"
	"testing"
)

func TestFindSolverEnv(t *testing.T) {
	t.Setenv("TYGIN_SMT", "/nonexistent/z3")
	if _, err := FindSolver(); err == nil || !strings.Contains(err.Error(), "TYGIN_SMT") {
		t.Fatalf("want an error naming TYGIN_SMT, got %v", err)
	}
}

func TestFindSolverNone(t *testing.T) {
	t.Setenv("TYGIN_SMT", "")
	t.Setenv("PATH", t.TempDir())
	_, err := FindSolver()
	if err == nil || !strings.Contains(err.Error(), "next to the tygin binary") || !strings.Contains(err.Error(), "pip install z3-solver") {
		t.Fatalf("want the install advice, got %v", err)
	}
}
