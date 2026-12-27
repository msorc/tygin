package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
)

// audit runs 'tygin audit' and returns its exit status and output.
func audit(t *testing.T, args ...string) (status int, stdout, stderr string) {
	t.Helper()
	if _, err := exec.LookPath("z3"); err != nil {
		t.Skip("z3 not found")
	}
	t.Cleanup(func() { check.CheckOverflow, check.WarnOverflow, check.NoCheckOverflow = false, false, false })
	var out, errs bytes.Buffer
	status = runAudit(args, &out, &errs)
	return status, out.String(), errs.String()
}

// auditSrc writes src to a file in a new working directory.
func auditSrc(t *testing.T, src string) string {
	t.Helper()
	t.Chdir(t.TempDir())
	writeSrc(t, "p.tgn", src)
	return "p.tgn"
}

func writeSrc(t *testing.T, file, src string) {
	t.Helper()
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
}

func auditJSON(t *testing.T, args ...string) auditReport {
	t.Helper()
	status, out, errs := audit(t, append([]string{"-json"}, args...)...)
	if status != 0 {
		t.Fatalf("status %d: %s", status, errs)
	}
	var rep auditReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatal(err)
	}
	return rep
}

// The runtime entries are the places of the tl_check_* calls in the C.
func TestAuditRuntimeMatchesC(t *testing.T) {
	for _, f := range []string{"prototype", "checked"} {
		file := "../../examples/" + f + ".tgn"
		var got []string
		for _, e := range auditJSON(t, file).Entries {
			if e.Kind == check.AuditRuntime {
				got = append(got, fmt.Sprintf("%s:%d:%d", e.File, e.Line, e.Col))
			}
		}
		res, lerr := load.Load(file, load.Options{})
		if lerr != nil {
			t.Fatal(lerr)
		}
		solver, err := static.NewSolver()
		if err != nil {
			t.Fatal(err)
		}
		defer solver.Close()
		if errs := check.Check(res.Prog, solver); len(errs) > 0 {
			t.Fatal(errs[0])
		}
		var want []string
		for _, m := range regexp.MustCompile(`tl_check_\w+\("([^"]+:\d+:\d+)"`).FindAllStringSubmatch(generate(res.Prog, file, false), -1) {
			want = append(want, m[1])
		}
		slices.Sort(got)
		slices.Sort(want)
		if len(want) == 0 || !slices.Equal(got, want) {
			t.Errorf("%s: audit has runtime checks at\n%v\nthe C at\n%v", f, got, want)
		}
	}
}

const auditAll = `overflow off
import "std/math"

extern fn c_abs(x: int) -> (r: int) ensures r >= 0 = "llabs"

spec fn good(x: int) -> bool;
axiom all_good(x: int) ensures good(x);
axiom unused(x: int) ensures good(x) == good(x + 1);

trait Size {
  fn size(x: &Self) -> int;
  fn at(x: &Self, a: &arr(int, n), i: int) -> int { size(x) }
}
impl Size for int { fn size(x: &int) -> int = 1 }
impl Size for bool { fn size(x: &bool) -> int = 2 }

checked fn nth[T: type](a: &arr(T, n), i: int) -> T = a[i]

fn swap2[T: type](a: &arr(T, n))
  requires n == 2
  ensures n == 2 && a[0] == old(a)[1]
{
  let x = a[0];
  a[0] = a[1];
  a[1] = x;
}

trusted fn twice(x: int) -> (r: int)
  ensures r == 2 * x
{
  assume good(x);
  x + x
}

fn spin(n: int) -> (r: int) ensures r == n {
  var i = 0;
  while i < n { i = i + 1; }
  n
}
fn caller(n: int) -> (r: int) ensures r == n { spin(n) }
fn apply(f: fn(int) -> int) -> (r: int) ensures r >= 0 { c_abs(f(1)) }
fn even(n: nat) -> (r: bool) ensures r || !r { if n == 0 { true } else { odd(n - 1) } }
fn odd(n: nat) -> bool { if n == 0 { false } else { even(n - 1) } }
fn down(n: nat) -> (r: int) ensures r == 0 decreases n { if n == 0 { 0 } else { down(n - 1) } }

fn main() {
  all_good(3);
  let a = arr_new(2, 1);
  let b = arr_new(2, "x");
  swap2(a);
  swap2(b);
  println(nth(a, 1));
  println(nth(b, 1));
  println(at(1, a, 0) + at(true, a, 0));
  println(twice(2) + spin(2) + caller(2) + down(2));
  println(apply(|x: int| x));
  println(even(4));
  free(a);
  free(b);
}
`

func TestAuditKinds(t *testing.T) {
	file := auditSrc(t, auditAll)
	status, out, errs := audit(t, file)
	want := `p.tgn:1:1: overflow: overflow off
p.tgn:4:1: extern: extern fn c_abs(x: int) -> (r: int) ensures r >= 0 = "llabs"
p.tgn:7:1: axiom: axiom all_good(x: int) ensures good(x)
p.tgn:17:57: runtime: nth: bounds of a[i]
p.tgn:21:22: dropped: swap2: ensures a[0] == old(a)[1] (in swap2[str])
p.tgn:28:1: trusted: trusted fn twice(x: int) -> (r: int) ensures r == 2 * x
p.tgn:31:3: trusted: twice: assume good(x)
p.tgn:35:1: partial: spin: not proved to terminate (the loop on line 37 has no 'decreases')
p.tgn:40:1: partial: caller: not proved to terminate (it calls 'spin', which may not return)
p.tgn:41:1: partial: apply: not proved to terminate (line 41 calls a function value)
p.tgn:42:1: partial: even: not proved to terminate (it is recursive without 'decreases')
11 entries: 1 runtime, 2 trusted, 1 axiom, 1 extern, 1 overflow, 4 partial, 1 dropped
`
	if status != 0 || out != want {
		t.Errorf("status %d, %s\ngot:\n%s\nwant:\n%s", status, errs, out, want)
	}
	for range 3 { // whatever the parallel check does first
		if _, again, _ := audit(t, file); again != out {
			t.Fatalf("the output changed:\n%s", again)
		}
	}
}

// Copies of the same source line are one entry: instances, a trait's
// default method in two impls, a deferred call at several exits, and a
// file that two of the audited programs import.
func TestAuditCollapses(t *testing.T) {
	auditSrc(t, `import "lib.tgn"
fn main() {
  let a = arr_new(2, 1);
  println(wait(1, 2));
  println(wait(true, 2));
  println(at(Some(1), a, 1));
  println(at(Some(true), a, 1));
  println(tail(a, 1));
  let b = arr_new(2, true);
  println(per(a, 1));
  println(per(b, 1));
  free(b);
  free(a);
}
`)
	writeSrc(t, "lib.tgn", `checked
pub trait Size {
  fn size(x: &Self) -> int;
  fn wait(x: &Self, n: int) -> (r: int) ensures r == n { while size(x) > n { } n }
}
pub trait At { fn at(x: &Self, a: &arr(int, n), i: int) -> int; }
impl Size for int { fn size(x: &int) -> int = 1 }
impl Size for bool { fn size(x: &bool) -> int = 2 }
impl[T: Copy] At for option[T] { fn at(x: &option[T], a: &arr(int, n), i: int) -> int { a[i] } }
pub fn note(x: int) requires x < 9 { println(x); }
pub fn tail(a: &arr(int, n), k: int) -> int {
  for x in a {
    defer note(k);
    if x == 3 { break; }
  }
  k
}
fn count[T: type](a: &arr(T, n)) -> int { n }
pub fn per[T: type](a: &arr(T, n), k: int) -> int { k * count[T = T](a) }
`)
	status, out, errs := audit(t, "p.tgn", "lib.tgn")
	want := `lib.tgn:4:3: partial: Size.wait: not proved to terminate (the loop on line 4 has no 'decreases')
lib.tgn:9:91: runtime: option[T].at: bounds of a[i]
lib.tgn:13:11: runtime: tail: precondition of 'note': x < 9
lib.tgn:19:53: runtime: per: overflow of k * count(a)
4 entries: 3 runtime, 1 partial
`
	if status != 0 || out != want {
		t.Errorf("status %d, %s\ngot:\n%s\nwant:\n%s", status, errs, out, want)
	}
}

func TestAuditDeny(t *testing.T) {
	file := auditSrc(t, "checked fn f(a: &arr(int, n), i: int) -> int = a[i]\nfn main() { }\n")
	for _, c := range []struct {
		args   []string
		status int
		stderr string
	}{
		{[]string{file}, 0, ""},
		{[]string{"-deny", "trusted,axiom", file}, 0, ""},
		{[]string{file, "-deny", "trusted,runtime"}, 1, "1 entry denied"},
		{[]string{"-deny", "todos", file}, 2, "unknown kind 'todos'"},
		{[]string{"-deny", "overflow", "--no-check-overflow", file}, 1, "1 entry denied"},
		{[]string{"-baseline", "none.json", file}, 2, "write a baseline with"},
		{nil, 2, "usage"},
	} {
		status, _, errs := audit(t, c.args...)
		if status != c.status || !strings.Contains(errs, c.stderr) || c.stderr == "" && errs != "" {
			t.Errorf("audit %q: status %d, stderr %q; want %d, %q", c.args, status, errs, c.status, c.stderr)
		}
	}
}

func TestAuditOverflowFlags(t *testing.T) {
	file := auditSrc(t, "overflow warn\nfn main() { }\n")
	for flag, want := range map[string]string{
		"":                    "p.tgn:1:1: overflow: overflow warn\n1 entry: 1 overflow\n",
		"--check-overflow":    "no entries\n",
		"--warn-overflow":     "command line: overflow: --warn-overflow (a possible overflow is a warning in every file)\n1 entry: 1 overflow\n",
		"--no-check-overflow": "command line: overflow: --no-check-overflow (no file is checked for overflow)\n1 entry: 1 overflow\n",
	} {
		args := []string{file}
		if flag != "" {
			args = append(args, flag)
		}
		if status, out, errs := audit(t, args...); status != 0 || out != want {
			t.Errorf("%s: status %d, %s\ngot:\n%s\nwant:\n%s", flag, status, errs, out, want)
		}
	}
}

// A program with errors has no audit, not even a partial one.
func TestAuditErrors(t *testing.T) {
	file := auditSrc(t, "checked fn f(a: &arr(int, n), i: int) -> int = a[i]\nfn main() { assert 1 == 2; }\n")
	status, out, errs := audit(t, "-json", file)
	if status != 1 || out != "" || !strings.Contains(errs, "p.tgn:2:") {
		t.Errorf("status %d, stdout %q, stderr %q", status, out, errs)
	}
}

func TestAuditBaseline(t *testing.T) {
	src := `checked fn f(a: &arr(int, n), i: int) -> int { a[i] }
checked fn g(a: &arr(int, n), i: int) -> int { a[i] }
`
	file := auditSrc(t, src)
	_, base, _ := audit(t, "-json", file)
	writeSrc(t, "base.json", base)
	run := func(src string, status int, want string, args ...string) {
		t.Helper()
		writeSrc(t, file, src)
		got, out, errs := audit(t, append([]string{"-baseline", "base.json", file}, args...)...)
		if got != status || out != want {
			t.Errorf("status %d, %s\ngot:\n%s\nwant %d:\n%s", got, errs, out, status, want)
		}
	}
	run(src, 0, "0 new, 2 in the baseline\n")
	// Moved and in another order: the same.
	run(`// a comment

checked fn g(a: &arr(int, n), i: int) -> int { a[i] }

checked fn f(a: &arr(int, n), i: int) -> int {
  let unrelated = 1;
  a[i]
}
`, 0, "0 new, 2 in the baseline\n")
	// Another function has it.
	run(src+"checked fn h(a: &arr(int, n), i: int) -> int { a[i] }\n", 1,
		"p.tgn:3:50: runtime: h: bounds of a[i]\n1 new, 2 in the baseline\n")
	// The same function has it a second time (two branches: each is tested).
	twice := strings.Replace(src, "{ a[i] }", "{ if n > 5 { a[i] } else { a[i] } }", 1)
	run(twice, 1, "p.tgn:1:75: runtime: f: bounds of a[i]\n1 new, 2 in the baseline\n")
	run(twice, 0, "p.tgn:1:75: runtime: f: bounds of a[i]\n1 new, 2 in the baseline\n", "-deny", "trusted")
	run(twice, 1, "p.tgn:1:75: runtime: f: bounds of a[i]\n1 new, 2 in the baseline\n", "-deny", "runtime")
	// One is gone.
	run(strings.SplitAfter(src, "\n")[0], 0, "0 new, 1 in the baseline, 1 of the baseline gone\n")

	// With -json every entry is there, so the output is the next baseline.
	writeSrc(t, file, twice)
	status, out, _ := audit(t, "-json", "-baseline", "base.json", file)
	if status != 1 || strings.Count(out, `"new": true`) != 1 || strings.Count(out, `"kind"`) != 3 {
		t.Errorf("status %d:\n%s", status, out)
	}
	writeSrc(t, "base.json", out)
	run(twice, 0, "0 new, 3 in the baseline\n")
}

// However the file is named, its entries are the same.
func TestAuditPaths(t *testing.T) {
	file := auditSrc(t, "checked fn f(a: &arr(int, n), i: int) -> int = a[i]\n")
	abs, err := filepath.Abs(file)
	if err != nil {
		t.Fatal(err)
	}
	if es := auditJSON(t, file, abs, "./"+file).Entries; len(es) != 1 || es[0].File != "p.tgn" || es[0].Function != "f" {
		t.Errorf("got %+v", es)
	}
}

// An abort is an entry of its own, that a '?' the compiler rewrites is not.
func TestAuditAbort(t *testing.T) {
	file := auditSrc(t, `fn f(n: int) -> int = if n > 3 { abort("too many") } else { n }
fn g(n: int) -> result[int, int] { let x = 1 + Err(n)?; Ok(x) }
fn main() { println(f(1)); match g(1) { Ok(x) => println(x), Err(e) => println(e) } }
`)
	es := auditJSON(t, file).Entries
	if len(es) != 1 || es[0].Kind != "abort" || es[0].Function != "f" || es[0].Detail != `abort("too many")` {
		t.Errorf("got %+v", es)
	}
	if status, _, _ := audit(t, "-deny", "runtime,abort", file); status != 1 {
		t.Errorf("-deny abort: status %d", status)
	}
}

// A todo is an entry wherever its function is, once for all instances.
func TestAuditTodo(t *testing.T) {
	file := auditSrc(t, `fn pick[T: Copy](a: T, b: T) -> T = todo("which")
fn unused(a: arr(int, n)) -> int { todo("sum") }
checked fn leave(n: int) -> int { exit(n) }
fn main() { println(pick(1, 2)); println(pick(true, false)); println(leave(3)); }
`)
	var got []string
	for _, e := range auditJSON(t, file).Entries {
		got = append(got, fmt.Sprintf("%d:%d %s %s %s", e.Line, e.Col, e.Kind, e.Function, e.Detail))
	}
	want := []string{`1:37 todo pick todo("which")`, `2:36 todo unused todo("sum")`, `3:40 runtime leave exit needs a status in 0..255`}
	if !slices.Equal(got, want) {
		t.Errorf("got %q\nwant %q", got, want)
	}
	if status, _, _ := audit(t, "-deny", "todo", file); status != 1 {
		t.Errorf("-deny todo: status %d", status)
	}
}
