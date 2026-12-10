package check_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/misha/tygin/internal/check"
	"github.com/misha/tygin/internal/load"
	"github.com/misha/tygin/internal/static"
)

func run(t *testing.T, path string) []string {
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	res, perr := load.Load(path, load.Options{})
	if perr != nil {
		return []string{perr.Msg + " " + strings.Join(perr.Notes, " ")}
	}
	prog := res.Prog
	check.CheckOverflow = false
	for _, line := range strings.SplitN(string(src), "\n", 3)[:2] {
		if strings.TrimSpace(line) == "// flags: --check-overflow" {
			check.CheckOverflow = true
		}
	}
	defer func() { check.CheckOverflow = false }()
	solver, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer solver.Close()
	var msgs []string
	for _, e := range check.Check(prog, solver) {
		msgs = append(msgs, e.Msg+" "+strings.Join(e.Notes, " "))
	}
	return msgs
}

func TestExamplesVerify(t *testing.T) {
	files, _ := filepath.Glob("../../examples/*.tygin")
	for _, f := range files {
		if errs := run(t, f); len(errs) > 0 {
			t.Errorf("%s: %v", f, errs)
		}
	}
}

func TestRejected(t *testing.T) {
	files, _ := filepath.Glob("../../tests/fail/*.tygin")
	for _, f := range files {
		src, _ := os.ReadFile(f)
		want := strings.TrimPrefix(strings.SplitN(string(src), "\n", 2)[0], "// expect: ")
		errs := run(t, f)
		if len(errs) == 0 {
			t.Errorf("%s: accepted, want error %q", f, want)
		} else if !strings.Contains(strings.Join(errs, "\n"), want) {
			t.Errorf("%s: got %v, want %q", f, errs, want)
		}
	}
}

// A failed proof does not end the check of its declaration: both
// independent obligations in get are reported, in source order.
func TestMultipleErrors(t *testing.T) {
	errs := run(t, "../../tests/fail/multi_errors.tygin")
	if len(errs) != 2 {
		t.Fatalf("got %d errors, want 2: %v", len(errs), errs)
	}
	if !strings.Contains(errs[0], "array index may be out of bounds") || !strings.Contains(errs[1], "possible division by zero") {
		t.Errorf("got %v", errs)
	}
	// A refuted assertion is not assumed, so it does not hide the next.
	errs = run(t, "../../tests/fail/generic_shadow_guard.tygin")
	if len(errs) != 2 || !strings.Contains(errs[0], "a == 1") || !strings.Contains(errs[1], "b == 1") {
		t.Errorf("got %v", errs)
	}
}
