package mutate

import (
	"fmt"
	"testing"

	"github.com/msorc/tygin/internal/syntax"
)

func TestGaps(t *testing.T) {
	const body = "\n{\n  if n > 3 { helper(n) } else { (n + 1) * 2 }\n}\n"
	const both = " [helper(n) (n + 1) * 2]"
	for _, c := range []struct{ fn, want string }{
		{"(r: int) ensures r == -1 ==> n > 3 ensures r >= 0 ==> n <= 3" + body, "r=-2" + both},
		{"(r: int) ensures n > 3 <==> r == -1 ensures 0 <= r ==> n <= 3" + body, "r=-2" + both},
		{"int ensures (result < 0 ==> n > 3) && (result > 0 ==> n <= 3)" + body, "result=0" + both},
		// The other case is plain, or nothing is left out.
		{"(r: int) ensures r >= 0 ==> n <= 3" + body, ""},
		{"(r: int) ensures r >= 0 ==> n <= 3 ensures r >= 0 && n > 1 ==> n < 4" + body, ""},
		{"(r: int) ensures r == -1 ==> n > 3 ensures r != -1 ==> n <= 3" + body, ""},
		{"(r: int) ensures n > 3 ==> r == -1 ensures n <= 3 ==> r == n" + body, ""},
		{"(r: int) ensures r == -1 ==> n > 3 ensures !(r < 0) ==> n <= 3 ensures r < -1 || n < 0 ==> n > 9" + body, ""},
		{"(r: int) ensures r == n ==> n > 3 ensures r >= 0 ==> n <= 3" + body, ""},
		{"(r: bool) ensures r == true ==> n > 3 ensures r == false ==> n <= 3 = n > 3", ""},
		// Of several results, and where the body ends in other ways.
		{"(t: text, r: int) ensures r == -1 ==> n > 3 ensures r >= 0 ==> n <= 3 { let t = f\"a\"; match g(n) { None => (t, -1), Some(k) => (f(t, 1), k), } }", "r=-2 [-1 k]"},
		{"(r: int) ensures r == -1 ==> n > 3 ensures r >= 0 ==> n <= 3 = n - 1  // rest", "r=-2 [n - 1]"},
	} {
		src := "fn f(n: int) -> " + c.fn + "\nfn helper(n: int) -> int = n"
		prog, err := syntax.ParseFile("", src)
		if err != nil {
			t.Fatalf("%s: %s", c.fn, err.Msg)
		}
		got := ""
		for _, g := range Fns(src, prog, []*syntax.Program{prog})[0].Gaps {
			var old []string
			for _, ch := range g.Changes {
				old = append(old, src[ch.From:ch.To])
				if _, err := syntax.ParseFile("", ch.Apply(src)); err != nil {
					t.Errorf("%s does not parse: %s", ch.Apply(src), err.Msg)
				}
			}
			s := fmt.Sprint(old)
			got += fmt.Sprintf("%s=%d %s", g.Result, g.Value, s)
		}
		if got != c.want {
			t.Errorf("%s\ngot  %q\nwant %q", c.fn, got, c.want)
		}
	}
}
