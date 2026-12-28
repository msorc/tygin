package cgen_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/cgen"
	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
)

// Which functions get leaf calls (leaf.go). What they compute is tested by
// tests/stdin/leaf_calls.tgn.
func TestLeafCalls(t *testing.T) {
	solver, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer solver.Close()
	path := filepath.Join(t.TempDir(), "p.tgn")
	const prog = `overflow off
enum tree { Nil, Node(v: int, l: tree, r: tree) }
enum list { End, Cons(v: int, next: list) }
fn sum(t: &tree) -> int = match t { Nil => 0, Node(v, l, r) => v + sum(l) + sum(r) }
fn one_call(l: &list) -> int = match l { End => 0, Cons(v, n) => v + one_call(n) }
fn loud(n: int) -> unit {
  println(n);
  if n > 0 { loud(n - 1); loud(n - 1); } else { }
}
fn no_leaf(n: int, a: &arr(int, k)) -> int = if n > 0 { no_leaf(n - 1, a) } else { no_leaf(n + 1, a) }
fn main() {
  let t = Nil;
  let l = End;
  let a = arr_new(1, 0);
  println(sum(t) + one_call(l));
  loud(1);
  if false { println(no_leaf(1, a)); }
  free(a);
  free(t);
  free(l);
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
	for fn, want := range map[string]bool{"sum": true, "one_call": false, "loud": false, "no_leaf": false} {
		if got := strings.Contains(c, "tlq_tf_"+fn+"("); got != want {
			t.Errorf("%s: leaf calls %v, want %v", fn, got, want)
		}
	}
	if strings.Contains(cgen.GenerateFile(res.Prog, path, cgen.DebugLines), "tlq_") {
		t.Error("-g has leaf calls")
	}
}
