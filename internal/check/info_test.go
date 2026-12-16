package check_test

import (
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

func TestInfo(t *testing.T) {
	src := `fn f(a: &arr(int, n), k: nat) -> int requires k < n {
  let j = k + 1;
  var s = a[k];
  s
}
fn pick[T: type](x: T, y: T) -> T = x
fn main() {
  let a = arr_new(4, 0);
  println(f(a, 2));
  println(pick(1, 2));
  println(pick(true, false));
  free(a);
}
fn sum(a: &arr(int, n)) -> int {
  var i = 0;
  var s = 0;
  while i < n invariant 0 <= i && i <= n decreases n - i {
    s = s + a[i];
    i = i + 1;
  }
  s
}
fn total(a: &arr(int, n)) -> int {
  var s = 0;
  for i in 0..n {
    s = s + a[i];
  }
  s
}
fn half(x: float) -> float {
  let h = x / 2.0;
  h
}
fn twice(o: option[int]) -> option[int] {
  let v = o?;
  Some(v + v)
}
fn snap(a: &arr(int, n)) requires n > 0 {
  ghost let s = a;
  a[0] = 1;
  assert s[0] == old(a)[0];
}
`
	prog, perr := syntax.Parse(src)
	if perr != nil {
		t.Fatal(perr)
	}
	prog.Overflow = "off" // the sums are unbounded; this test is about hover info
	solver, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer solver.Close()
	errs, info := check.CheckWithInfo(prog, solver)
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	at := func(line, col int) string {
		var parts []string
		for _, e := range info.At(diag.Pos{Line: line, Col: col}) {
			parts = append(parts, e.String()+" "+strings.Join(e.Facts, "; "))
		}
		return strings.Join(parts, " | ")
	}
	for _, c := range []struct {
		line, col int
		want      string
	}{
		{1, 6, "a: &arr(int, n)"},   // a parameter
		{1, 23, "k: int(k) k >= 0"}, // nat: a fact
		{2, 7, "j: int(k + 1)"},     // the inferred index of a let
		{3, 7, "s: int("},           // a var
		{3, 11, "a: &arr(int, n)"},  // a use
		{3, 13, "k: int(k) k >= 0"}, // a use with facts from 'requires'
		{6, 18, "x: int(x)"},        // each instance of a generic
		{6, 18, "x: bool(x)"},
		{8, 7, "a: arr(int, 4)"},
		{30, 9, "x: float"},
		{31, 7, "h: float"},
		{35, 7, "v: int"}, // bound from the Ok value of 'o?'
		{36, 8, "v: int"},
		{39, 13, "ghost s: arr(int)"}, // a ghost, at its binding
		{41, 10, "ghost s: arr(int)"}, // and at a use
	} {
		if got := at(c.line, c.col); !strings.Contains(got, c.want) {
			t.Errorf("%d:%d: got %q, want %q", c.line, c.col, got, c.want)
		}
	}
	if got := at(3, 13); !strings.Contains(got, "k < n") {
		t.Errorf("facts at 3:13: %q, want k < n", got)
	}
	// In a loop body: the invariant and the condition, about the
	// havocked value of i.
	if got := at(18, 15); !strings.Contains(got, "0 <= i") || !strings.Contains(got, "i < n") {
		t.Errorf("facts in the loop at 18:15: %q", got)
	}
	// A 'for' counter: its range, at the binding and at a use.
	for _, p := range [][2]int{{25, 7}, {26, 15}} {
		if got := at(p[0], p[1]); !strings.Contains(got, "i: int(i)") || !strings.Contains(got, "0 <= i") || !strings.Contains(got, "i < n") {
			t.Errorf("facts of the for counter at %d:%d: %q", p[0], p[1], got)
		}
	}
	var names []string
	for _, b := range info.Bindings("") {
		names = append(names, b.Name)
	}
	if got := strings.Join(names, " "); !strings.HasPrefix(got, "a k j s") || strings.Contains(got, "?") {
		t.Errorf("bindings: %q", got) // names made for 'e?' are not shown
	}
	// Check records nothing and costs nothing.
	prog2, _ := syntax.Parse(src)
	prog2.Overflow = "off"
	if errs := check.Check(prog2, solver); len(errs) > 0 {
		t.Fatal(errs)
	}
}

// The hidden counter of 'for x in a' ('index of x') never shows in hover.
func TestInfoForIn(t *testing.T) {
	src := "fn total(a: &arr(int, n)) -> int {\n  var s = 0;\n  for x in a {\n    s = s + x;\n  }\n  s\n}\nfn main() {\n}\n"
	prog, perr := syntax.Parse(src)
	if perr != nil {
		t.Fatal(perr)
	}
	prog.Overflow = "off" // the sums are unbounded; this test is about hover info
	solver, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer solver.Close()
	errs, info := check.CheckWithInfo(prog, solver)
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	for _, p := range [][2]int{{3, 7}, {4, 13}} {
		es := info.At(diag.Pos{Line: p[0], Col: p[1]})
		if len(es) == 0 {
			t.Errorf("%v: no entry", p)
		}
		for _, e := range es {
			if got := e.String() + strings.Join(e.Facts, ";"); strings.Contains(got, "index of") || !strings.HasPrefix(got, "x: int") {
				t.Errorf("%v: %q", p, got)
			}
		}
	}
}

func TestInfoFixed(t *testing.T) {
	src := `fn f(b: u8, a: &arr(i16, n)) -> int requires n > 0 {
  let x = a[0];
  b + x
}
fn main() {
  let a = arr_new[T = i16](2, 7);
  println(f(3, a));
  free(a);
}
`
	prog, perr := syntax.Parse(src)
	if perr != nil {
		t.Fatal(perr)
	}
	solver, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer solver.Close()
	errs, info := check.CheckWithInfo(prog, solver)
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	for _, c := range []struct {
		line, col int
		want      string
	}{
		{1, 6, "b >= 0 && b <= 255"}, // u8: its range is a fact
		{1, 13, "a: &arr(i16, n)"},
		{6, 7, "a: arr(i16, 2)"},
	} {
		var parts []string
		for _, e := range info.At(diag.Pos{Line: c.line, Col: c.col}) {
			parts = append(parts, e.String()+" "+strings.Join(e.Facts, "; "))
		}
		if got := strings.Join(parts, " | "); !strings.Contains(got, c.want) {
			t.Errorf("%d:%d: got %q, want %q", c.line, c.col, got, c.want)
		}
	}
}
