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
