package cgen_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/cgen"
	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
)

// TestDebugLines emits C with #line directives for examples and checks
// that they name the .tgn file with plausible lines, that the plain
// output has none, and that the debug C compiles.
func TestDebugLines(t *testing.T) {
	solver, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler")
	}
	for _, name := range []string{"loops", "lists", "threads", "text"} {
		t.Run(name, func(t *testing.T) {
			path := filepath.Join("..", "..", "examples", name+".tgn")
			res, lerr := load.Load(path, load.Options{})
			if lerr != nil {
				t.Fatal(lerr)
			}
			if errs := check.Check(res.Prog, solver); len(errs) > 0 {
				t.Fatal(errs[0])
			}
			src, _ := os.ReadFile(path)
			nlines := strings.Count(string(src), "\n") + 1
			if strings.Contains(cgen.Generate(res.Prog), "#line") {
				t.Error("plain output has #line directives")
			}
			abs, _ := filepath.Abs(path)
			csrc := cgen.GenerateDebug(res.Prog, path)
			re := regexp.MustCompile(`(?m)^#line (\d+) "(.*)"$`)
			n := 0
			for _, m := range re.FindAllStringSubmatch(csrc, -1) {
				l, _ := strconv.Atoi(m[1])
				if m[2] == "generated.c" {
					continue
				}
				n++
				if strings.ReplaceAll(m[2], `\\`, `\`) != abs || l < 1 || l > nlines {
					t.Fatalf("bad directive %q (file has %d lines)", m[0], nlines)
				}
			}
			if n < 5 {
				t.Errorf("only %d source directives", n)
			}
			dir := t.TempDir()
			cfile := filepath.Join(dir, "p.c")
			os.WriteFile(cfile, []byte(csrc), 0o644)
			out, err := exec.Command(cc, "-std=gnu11", "-w", "-g", "-O0", "-pthread", "-c", "-o", filepath.Join(dir, "p.o"), cfile).CombinedOutput()
			if err != nil {
				t.Fatalf("C compile failed: %v\n%s", err, out)
			}
		})
	}
}
