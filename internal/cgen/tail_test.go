package cgen_test

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/cgen"
	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
)

// Which functions jump to their start for a tail call (tail.go). On x86-64
// the C compiler makes loops of the others too, so only this test fails
// there when a jump is lost; tests/stdin/tail_jumps.tgn tests the results.
func TestTailJumps(t *testing.T) {
	solver, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer solver.Close()
	path := filepath.Join(t.TempDir(), "p.tgn")
	const prog = `overflow off
extern struct box { a: int, b: int, c: int }
fn mk(a: int) -> box = box { a: a, b: 1, c: 2 }
checked fn owned(a: arr(int, n), i: int) -> arr(int, m) = if i == 0 { a } else { owned(a, i - 1) }
checked fn record(p: box, i: int) -> int = if i == 0 { p.a } else { record(mk(p.b), i - 1) }
checked fn value(f: fn(int) -> int, i: int) -> int = if i == 0 { f(i) } else { value(f, i - 1) }
checked fn same(q: &box, p: box, i: int) -> int = if i == 0 { q.a + p.a } else { same(q, p, i - 1) }
checked fn frame(q: &box, p: box, i: int) -> int =
  if i == 0 { q.a + p.a } else {
    let r = mk(q.b);
    frame(r, p, i - 1)
  }
checked fn inner(p: box, i: int) -> int = if i == 0 { p.a } else { 1 + inner(p, i - 1) }
checked fn lent(a: &arr(int, n), i: int) -> int = if i == 0 { a[0] } else { lent(a, i - 1) }
checked fn number(n: int, i: int) -> int = if i == 0 { n } else { number(n + 1, i - 1) }
fn main() {
  let a = owned(arr_new(1, 0), 3);
  if len(a) > 0 { println(lent(a, 3)); }
  free(a);
  let b = mk(1);
  println(record(b, 3) + value(|x| x, 3) + same(b, b, 3) + frame(b, b, 3) + inner(b, 3) + number(1, 3));
}
`
	if err := os.WriteFile(path, []byte(prog), 0o644); err != nil {
		t.Fatal(err)
	}
	res, lerr := load.Load(path, load.Options{})
	if lerr != nil {
		t.Fatal(lerr)
	}
	if errs := check.Check(res.Prog, solver); len(errs) > 0 {
		t.Fatal(errs[0])
	}
	c := cgen.Generate(res.Prog)
	for fn, want := range map[string]bool{"owned": true, "record": true, "value": true, "same": true, "lent": true,
		"frame": false, "inner": false, "number": false} {
		body := regexp.MustCompile(`(?s)\nstatic [^\n;]*t[fl][a-z]*_(tf_)?` + fn + `\([^\n]*\) \{\n.*?\n\}`).FindString(c)
		gccOnly := strings.Contains(body, "#ifndef __clang__\ntl_again:") && strings.Contains(body, "#ifdef __clang__\ntf_"+fn+"(")
		if gccOnly != (fn == "lent") {
			t.Errorf("%s: jumps with gcc only: %v", fn, gccOnly)
		}
		if body == "" {
			t.Errorf("%s: no definition in the C", fn)
		} else if got := strings.Contains(body, "goto tl_again;"); got != want {
			t.Errorf("%s: jumps %v, want %v", fn, got, want)
		}
	}
}
