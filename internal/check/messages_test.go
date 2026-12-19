package check_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestNotes checks whole notes of diagnostics: the fix they state as
// code, with the program's names, and how goals and values are printed.
func TestNotes(t *testing.T) {
	for _, c := range []struct {
		name, src string
		want, not []string
	}{
		{"temporary", `
fn size(t: &text) -> int = len(t)
fn f(tmp: int) -> int = size(int_to_text(5))`,
			[]string{`write 'let tmp2 = int_to_text(5);' before this statement, use 'tmp2' here, and 'free(tmp2);' after its last use`}, nil},
		{"a text of a str, only borrowed", `
fn size(t: &text) -> int = len(t)
fn f() -> int = size(text_of("x"))`,
			[]string{`a str is lent as it is where a text is borrowed: pass "x"`}, []string{"let tmp"}},
		{"str for an owned text", `
fn eat(t: text) { free(t); }
fn f() { eat("x"); }`,
			[]string{`a text that is passed by value needs an owner: text_of("x") makes one`}, nil},
		{"moved parameter", `
fn f(t: &text) -> text = t
fn g(a: &arr(int, n)) -> arr(int, n) = a`,
			[]string{"for an owned copy write slice(t, 0, len(t))", "declare 't: text' without the '&'", "declare 'a: arr(int, n)' without the '&'"}, nil},
		{"index held by a field", `
type ring(n, c) requires 0 <= n && n <= c { buf: arr(int, c), count: int(n) }
fn f(r: &ring(n, c)) -> int = r.n
fn g(r: &ring(n, c)) -> int = r.c`,
			[]string{"at run time write r.count, which equals r.n", "at run time write len(r.buf), which equals r.c"}, nil},
		{"index given by a function", `
type vecs(n) { a: (arr(int, n), int) }
fn vecs_len(v: &vecs(n)) -> int(n) = len(v.a.0)
fn f(v: &vecs(n)) -> int = v.n`,
			[]string{"at run time write vecs_len(v), which equals v.n"}, nil},
		{"index in no field", `
type two(a, b) { x: int(a) }
impl two { fn mk() -> two(3, 4) { let t = two { x: 3 }; t } }`,
			[]string{"two[b = ...] { ... }", "let a field carry it"}, nil},
		{"array without a length", `
fn f(a: &arr(int, n), b: &arr(int)) -> int = 3`,
			[]string{"write arr(int, m): a new name stands for whatever length the caller's array has"}, nil},
		{"measure counts up", `
fn f(n: int) { var i = 0; while i < n decreases i { i = i + 1; } }`,
			[]string{"a measure that works here: 'decreases n - i'"}, nil},
		{"measure of a bound with a sum", `
fn f(n: int, k: int) requires 0 <= k && k < 9 { var i = n; while i >= k + 1 decreases n { i -= 1; } }`,
			[]string{"a measure that works here: 'decreases i - (k + 1) + 1'"}, nil},
		{"no measure suggested where it would not work", `
fn f(a: &arr(int, n)) { var i = 0; while i < n invariant 0 <= i decreases n - i { if a[i] > 0 { i = i + 1; } } }`,
			[]string{"cannot show this loop terminates"}, []string{"a measure that works"}},
		{"spec fn call", `
spec fn pos(a: arr(int), n: int) -> bool = forall k :: 0 <= k && k < n ==> a[k] > 0
fn f(a: &arr(int, n)) { assert pos(a, n); }`,
			[]string{"cannot prove: pos(a, n)", "that is: forall k :: 0 <= k && k < n ==> a[k] > 0"}, nil},
		{"spec fn call with a slice", `
spec fn pos(s: seq(int)) -> bool = forall k :: 0 <= k && k < len(s) ==> s[k] > 0
fn f(a: &arr(int, n)) requires n > 2 { assert pos(a[1..n]); }`,
			[]string{"cannot prove: pos(a[1..n])"}, nil},
		{"versions", `
type bag(n) { xs: arr(int, n) }
impl bag {
  fn more(b: bag(n)) -> bag(n + 1) { let bag { xs } = b; bag { xs: arr_push(xs, 1) } }
  fn bag_new() -> (b: bag(m)) { bag { xs: arr_new(2, 0) } }
}
fn f() {
  var b = bag_new();
  var x = 0;
  while x < 9 invariant x <= 9 decreases 9 - x {
    ghost let s = x + 2;
    if x > 3 { b = more(b); } else { free(b); b = bag_new(); }
    x = x + 1;
    assert b.n > 3;
    assert x == s - 1;
    assert x == s;
  }
  free(b);
}`,
			[]string{"(if x > 3 { b.n#1 + 1 } else { b.n#2 }) > 3",
				"'b.n' stands for more than one value here: b.n#1 is the value when an iteration of the loop on line 9 starts, b.n#2 is the value after line 11",
				"b.n#1 = ", "b.n#2 = ", "cannot prove: x == s counterexample: s = "}, nil},
		{"long goal", `
spec fn s0(x: int) -> int = if x > 1 { x * 3 } else { x - 7 }
fn f(x: int) { assert ` + strings.Repeat("(x * 3 - 1 > x || x > 100000000) && ", 60) + `x > 3; }`,
			[]string{"[cut here: "}, nil},
	} {
		path := filepath.Join(t.TempDir(), "p.tgn")
		if err := os.WriteFile(path, []byte(strings.TrimPrefix(c.src, "\n")+"\nfn main() {}\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		got := strings.Join(run(t, path), "\n")
		for _, w := range c.want {
			if !strings.Contains(got, w) {
				t.Errorf("%s: no %q in\n%s", c.name, w, got)
			}
		}
		for _, w := range c.not {
			if strings.Contains(got, w) {
				t.Errorf("%s: unexpected %q in\n%s", c.name, w, got)
			}
		}
	}
}
