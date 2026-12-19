package check_test

import (
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// inferred checks a program and gives, for every loop with inferred
// invariants, its line and what was found; and the errors.
func inferred(t *testing.T, src string) (loops []string, errs []string) {
	t.Helper()
	prog, perr := syntax.Parse(src)
	if perr != nil {
		t.Fatal(perr)
	}
	es, info := check.CheckWithInfo(prog, sharedSolver(t))
	for _, e := range es {
		errs = append(errs, e.Msg)
	}
	for _, l := range info.Loops() {
		loops = append(loops, fmt.Sprintf("%d: %s", l.Pos.Line, strings.Join(l.Inferred, ", ")))
	}
	return loops, errs
}

func TestInferred(t *testing.T) {
	for _, c := range []struct{ name, src, want string }{
		{"counter", `fn main() {
  var c = 0;
  for i in 0..10 { if i % 3 == 0 { c = c + 1; } }
}`, "3: 0 <= c, c <= i"},
		{"rev and step", `fn f(n: nat) {
  var c = 5;
  for i in 0..n rev step 3 { c = c - 1; }
}
fn main() {}`, "3: c <= 5, 3 * (5 - c) == n - 1 - i"},
		{"two clocks", `fn f(n: nat) requires n <= 1000 {
  var i = 0;
  var c = 0;
  while i < n { i = i + 2; c = c + 3; }
}
fn main() {}`, "4: 0 <= i, 0 <= c, 2 * c == 3 * i, i <= n + 1"},
		{"entry value unknown", `fn f(n: int, k: int) -> int requires k <= 100 {
  var i = k;
  while i < n { i = i + 1; }
  i
}
fn main() {}`, ""}, // i < n: verified without
		{"or where it started", `fn f(n: int, a: &arr(int, m)) -> int requires 0 <= n && n <= m {
  var i = 3;
  while i < n { i = i + 1; }
  if i == 3 { 0 } else { a[i - 1] }
}
fn main() {}`, "3: 3 <= i, i <= n || i <= 3"},
		{"a checked fn", `checked fn f(a: &arr(int, n)) -> int {
  var i = 0;
  var s = 0;
  while i < n { s = s + a[i]; i = i + 1; }
  s
}
fn main() {}`, "4: 0 <= i, i <= n"},
		{"a written one is not repeated", `fn f(a: &arr(int, n)) -> int {
  var i = 0;
  var c = 0;
  while i < n invariant 0 <= i { if a[i] > 0 { c = c + 1; } i = i + 1; }
  c
}
fn main() {}`, "4: 0 <= c, c <= i, i <= n"},
		{"verified code is left alone", `fn main() {
  var c = 0;
  for i in 0..10 invariant 0 <= c && c <= i { c = c + 1; }
}`, ""},
	} {
		loops, errs := inferred(t, c.src)
		if len(errs) > 0 {
			t.Errorf("%s: %v", c.name, errs)
		}
		if got := strings.Join(loops, "; "); got != c.want {
			t.Errorf("%s: %q, want %q", c.name, got, c.want)
		}
	}
}

// queries checks path with s and gives the sorted hashes of its queries.
func queries(t *testing.T, s *static.Solver, path string) (hashes []string, report string) {
	t.Helper()
	res, lerr := load.Load(path, load.Options{})
	if lerr != nil {
		t.Fatalf("%s: %v", path, lerr)
	}
	var mu sync.Mutex
	s.OnQuery = func(script string) {
		h := sha256.Sum256([]byte(script))
		mu.Lock()
		hashes = append(hashes, string(h[:8]))
		mu.Unlock()
	}
	defer func() { s.OnQuery = nil }()
	errs, info := check.CheckWithInfo(res.Prog, s)
	var b strings.Builder
	for _, e := range errs {
		fmt.Fprintln(&b, e.Pos.File, e.Pos, e.Msg, strings.Join(e.AllNotes(), "\n"))
	}
	for _, l := range info.Loops() {
		fmt.Fprintln(&b, l.Pos.File, l.Pos, l.Decl, l.Inferred)
	}
	slices.Sort(hashes)
	return hashes, b.String()
}

var checkedFn = regexp.MustCompile(`(?m)^\s*(pub )?(checked|trusted)\b`)

// TestVerifiedSendNoMore: a program that verifies without inference (and
// has no runtime checks) is checked with the same queries as without.
func TestVerifiedSendNoMore(t *testing.T) {
	s, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	t.Cleanup(s.Close)
	defer check.SetInference(true)
	var files []string
	for _, p := range []string{"../../examples/*.tgn", "../../apps/*.tgn", "../../apps/*/main.tgn", "../../std/*.tgn"} {
		m, _ := filepath.Glob(p)
		files = append(files, m...)
	}
	if testing.Short() {
		files = files[:40]
	}
	same := 0
	for _, path := range files {
		check.SetInference(false)
		plain, report := queries(t, s, path)
		check.SetInference(true)
		with, found := queries(t, s, path)
		src, _ := os.ReadFile(path)
		if checkedFn.Match(src) || strings.Contains(report, "may") || found != "" && !strings.Contains(found, "no 'fn main()'") {
			continue // inference has work to do here
		}
		if !slices.Equal(plain, with) {
			t.Errorf("%s: %d queries, %d without inference", path, len(with), len(plain))
		}
		same++
	}
	if same < len(files)/2 {
		t.Errorf("only %d of %d files verify without inference", same, len(files))
	}
}

// TestInferenceDeterministic: what is inferred, the errors with their notes
// and the queries do not depend on -j or on the proof cache.
func TestInferenceDeterministic(t *testing.T) {
	files, _ := filepath.Glob("../../tests/fail/loop_*.tgn")
	files = append(files, "../../examples/loop_inference.tgn", "../../tests/stdin/loop_infer_checked.tgn", "../../tests/fail/perm_dup.tgn")
	if testing.Short() {
		files = files[len(files)-6:]
	}
	defer func(j int) { check.Jobs = j }(check.Jobs)
	t.Setenv("TYGIN_CACHE", t.TempDir())
	for _, path := range files {
		if src, _ := os.ReadFile(path); overflowFlag(src) {
			continue
		}
		var first []string
		var report string
		for i, jobs := range []int{1, 8, 1} { // an empty cache, then a full one
			s, err := static.NewSolver()
			if err != nil {
				t.Skip(err)
			}
			check.Jobs = jobs
			q, r := queries(t, s, path)
			s.Close()
			if i == 0 {
				first, report = q, r
				continue
			}
			if !slices.Equal(q, first) {
				t.Errorf("%s: the queries of run %d (-j %d) differ", path, i, jobs)
			}
			if r != report {
				t.Errorf("%s: run %d (-j %d) says\n%s\nand the first one\n%s", path, i, jobs, r, report)
			}
		}
	}
}

// TestInferredTree: the code is generated from the tree of the last pass,
// with only the runtime checks that its facts leave.
func TestInferredTree(t *testing.T) {
	src := `checked fn sum(a: &arr(int, n)) -> int {
  var s = 0;
  var i = 0;
  while i < n { s = s + a[i]; i = i + 1; }
  s
}
fn main() { let a = arr_new(2, 1); println(sum(a)); free(a); }`
	prog, perr := syntax.Parse(src)
	if perr != nil {
		t.Fatal(perr)
	}
	errs, _, entries := check.CheckAudit(prog, sharedSolver(t), func(string) bool { return false })
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	var got []string
	for _, e := range entries {
		got = append(got, e.Pos.String()+" "+e.Detail)
	}
	if len(got) != 1 || !strings.Contains(got[0], "4:") || !strings.Contains(got[0], "s + a[i]") {
		t.Errorf("runtime checks %q, want only the sum's", got)
	}
}
