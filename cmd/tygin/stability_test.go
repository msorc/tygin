package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/static"
)

// 'check -stability' reports the errors of a plain check too: a proof
// that fails under every seed is not brittle, but it is not proved.
func TestStabilityReportsFailures(t *testing.T) {
	s, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	s.Close()
	t.Setenv("TYGIN_CACHE", "off")
	for _, c := range []struct {
		name, src string
		code      int
		want      string
	}{
		{"proved", "fn f(x: int) requires x > 3 { assert x > 2; }\n", 0, ""},
		{"failing proof", "fn f(x: int) { assert x > 3; }\n", 1, "assertion may not hold"},
		{"type error", "fn f(x: int) -> bool = x\n", 1, "1 error(s)"},
	} {
		file := filepath.Join(t.TempDir(), "p.tgn")
		if err := os.WriteFile(file, []byte(c.src), 0o644); err != nil {
			t.Fatal(err)
		}
		var out strings.Builder
		if code := runStability(file, 2, false, &out, &out); code != c.code || !strings.Contains(out.String(), c.want) {
			t.Errorf("%s: exit %d, want %d with %q in:\n%s", c.name, code, c.code, c.want, out.String())
		}
	}
}
