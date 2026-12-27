package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

// TestFixedSeeds runs a few programs of every mode: enough to see that the
// generator, the compiler and the oracle still fit together. Looking for
// holes is the long run's work (main.go).
func TestFixedSeeds(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the driver is for Unix")
	}
	for _, tool := range []string{"z3", "cc"} {
		if _, err := exec.LookPath(tool); err != nil {
			t.Skip("needs ", tool)
		}
	}
	n := int64(2 * len(modes))
	if testing.Short() {
		n = int64(len(modes))
	}
	var out strings.Builder
	s, err := run(options{seed: 27, n: n, jobs: 4, each: 5 * time.Minute, out: t.TempDir(), verbose: true}, &out)
	if err != nil {
		t.Fatal(err)
	}
	if s.failures > 0 {
		t.Errorf("the compiler fails on a generated program; shrink it with 'go run ./tests/fuzz -seed N -n 1'\n%s", out.String())
	}
	// A slow machine may time out, but a program that is refused is
	// written for another language than this one.
	if bad := int64(s.classes[rejected]); bad*5 > n {
		t.Errorf("%d of %d programs are rejected: the generator is out of date\n%s", bad, n, out.String())
	}
	if s.claims == 0 {
		t.Errorf("no state was observed\n%s", out.String())
	}
}

// TestHardenedOracle builds a program whose proof rests on a false
// contract, as a hole in the checker would make one: the index is past
// the view but inside the array, so only the hardened build sees it.
func TestHardenedOracle(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the driver is for Unix")
	}
	for _, tool := range []string{"z3", "cc"} {
		if _, err := exec.LookPath(tool); err != nil {
			t.Skip("needs ", tool)
		}
	}
	dir := t.TempDir()
	bin := filepath.Join(dir, "tygin")
	if out, err := exec.Command("go", "build", "-o", bin, "github.com/msorc/tygin/cmd/tygin").CombinedOutput(); err != nil {
		t.Fatalf("building tygin: %v\n%s", err, out)
	}
	file := filepath.Join(dir, "lie.tgn")
	src := `extern fn lie(x: int) -> (r: int)
  requires x >= 0
  ensures r == 0
  = "labs"

fn at(a: &arr(int, n), i: int) -> int
  requires 0 <= i && i < n
{
  a[i]
}

fn main() {
  let a = arr_new(8, 1);
  println(at(a[0..2], lie(5)));
  free(a);
}
`
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	te := &tester{tygin: bin, dir: dir, limit: 5 * time.Minute}
	_, stderr, code, bad := te.build(file, filepath.Join(dir, "plain"))
	if bad != nil || code != 0 {
		t.Errorf("the plain build: exit %d, %v\n%s", code, bad, stderr)
	}
	_, stderr, code, bad = te.build(file, filepath.Join(dir, "hard"), "--hardened")
	if bad != nil || !provedTestFailed(stderr, code) {
		t.Errorf("the hardened build does not stop at the index: exit %d, %v\n%s", code, bad, stderr)
	}
}

// TestEdit checks the shrinker's two steps on a small tree.
func TestEdit(t *testing.T) {
	tree := []*node{text("a"), branch([]string{"{", "}"}, []*node{text("b"), text("c")}), text("d")}
	show := func(ns []*node) string {
		w := &printer{}
		w.nodes(ns)
		return strings.ReplaceAll(w.b.String(), "\n", "")
	}
	for _, c := range []struct {
		i     int
		hoist bool
		want  string
	}{{0, false, "{bc}d"}, {1, false, "ad"}, {1, true, "abcd"}, {3, false, "a{b}d"}, {4, false, "a{bc}"}} {
		got, done := edit(tree, c.i, c.hoist)
		if show(got) != c.want || !done {
			t.Errorf("edit(%d, %v) = %q, want %q", c.i, c.hoist, show(got), c.want)
		}
	}
	if show(tree) != "a{bc}d" {
		t.Error("edit changed its argument")
	}
}
