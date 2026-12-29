package mutate

import (
	"slices"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/syntax"
)

const src = `import "std/log"

lemma note(x: int) requires x > 3 {}

pub fn step(a: &arr(int, n), x: int) -> (r: int)
  requires 0 < n
  ensures r >= x
{
  ghost let g = x + 1;
  var y = x;
  a[0] = y;  // keep: a + b;
  y += 0x1F;
  while y < 10 invariant y >= x + 0 decreases 10 - y {
    y = y + 1;
  }
  assert y > 4;
  note(y);
  println(y - 1);
  let t = f"é {y - x}";
  free(t);
  helper(y)
}

fn helper(x: int) -> int = x - 1_000  // the rest

/* and more */
fn only_tests(x: int) -> int = x + 1

test fn t() { expect_eq(only_tests(1), 2); }

fn main() { println(1 + 1); }
`

// 'if a <= b { a } else { b }' gives the same with '<': no change to try.
func TestPick(t *testing.T) {
	for cond, want := range map[string]int{
		"if x <= r.n { x } else { r.n }": 0,
		"if x > r.n { r.n } else { x }":  0,
		"if x <= r.n { r.n } else { 0 }": 1,
		"if x <= r.n { x } else { r.m }": 1,
		"if x == r.n { x } else { r.n }": 1,
	} {
		src := "fn f(x: int, r: &p) -> int {\n  let y = " + cond + ";\n  y\n}\n"
		prog, err := syntax.ParseFile("", src)
		if err != nil {
			t.Fatal(err)
		}
		got := 0
		for _, f := range Fns(src, prog, []*syntax.Program{prog}) {
			for _, c := range f.Changes {
				if strings.ContainsAny(c.New, "<>=") {
					got++
				}
			}
		}
		if got != want {
			t.Errorf("%s: %d changes, want %d", cond, got, want)
		}
	}
}

func TestFns(t *testing.T) {
	prog, err := syntax.ParseFile("", src)
	if err != nil {
		t.Fatal(err)
	}
	var got []string
	for _, f := range Fns(src, prog, []*syntax.Program{prog}) {
		got = append(got, f.Name+":")
		for _, c := range slices.Concat(f.Bodies, f.Changes) {
			if _, err := syntax.ParseFile("", c.Apply(src)); err != nil {
				t.Errorf("%s: %s does not parse: %s", f.Name, c.New, err.Msg)
			}
			switch {
			case c.Body:
				got = append(got, "body "+c.New)
			case c.New == "":
				got = append(got, "without "+c.Before)
			default:
				got = append(got, c.After)
			}
		}
		if f.Name == "helper" {
			if s := f.Bodies[0].Apply(src); !strings.Contains(s, "-> int = 0  // the rest\n\n/* and") {
				t.Errorf("a body after '=' ends at the wrong place:\n%s", s)
			}
		}
	}
	want := []string{"step:", "body { 0 }", "body { -1 }", "body { x }",
		"without a[0] = y;", "a[1] = y;  // keep: a + b;",
		"without y += 0x1F;", "y -= 0x1F;", "y += 32;",
		"while y <= 10 invariant y >= x + 0 decreases 10 - y {",
		"without y = y + 1;", "y = y - 1;", "y = y + 2;",
		`let t = f"é {y + x}";`,
		"helper:", "body 0", "body -1", "body x",
		"fn helper(x: int) -> int = x + 1_000  // the rest", "fn helper(x: int) -> int = x - 1001  // the rest"}
	if !slices.Equal(got, want) {
		t.Errorf("got\n%s\nwant\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
}
