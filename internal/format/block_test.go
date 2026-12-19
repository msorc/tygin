package format_test

import (
	"fmt"
	"math/rand"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/syntax"
)

// genBlock writes a literal between """ quotes in the source form a
// person might: any indentation of the closing quotes, lines of different
// depth, empty lines, lines of spaces only, trailing spaces, escapes,
// quotes and joined lines.
func genBlock(r *rand.Rand, f bool) string {
	indentOf := func() string {
		switch r.Intn(4) {
		case 0:
			return ""
		case 1:
			return "\t"
		}
		return strings.Repeat(" ", 1+r.Intn(6))
	}
	ind := indentOf()
	words := []string{"SELECT", "a", `"q"`, `""`, `\t`, `\\`, `\"`, `\"""`, "x  ", "{{", "}}", "{n}", "{n + 1:3}", "é", "//", "/*", "\\n", " "}
	var b strings.Builder
	if f {
		b.WriteString("f")
	}
	b.WriteString(`"""`)
	if r.Intn(5) == 0 {
		b.WriteString("  ") // spaces after the opening quotes
	}
	b.WriteString("\n")
	n := r.Intn(6)
	for i := 0; i < n; i++ {
		switch r.Intn(7) {
		case 0:
			// empty
		case 1:
			b.WriteString(strings.Repeat(" ", r.Intn(len(ind)+4))) // spaces only, short or long
			if len(ind) > 0 && ind[0] == '\t' {
				b.Reset()
				return genBlock(r, f)
			}
		default:
			b.WriteString(ind)
			b.WriteString(strings.Repeat(" ", r.Intn(4)))
			for k := 0; k <= r.Intn(4); k++ {
				w := words[r.Intn(len(words))]
				if !f && strings.ContainsAny(w, "{}") {
					w = "a"
				}
				if r.Intn(6) == 0 && i+1 < n {
					w = ""
				}
				b.WriteString(w)
				if k < 3 {
					b.WriteString(" ")
				}
			}
			if r.Intn(5) == 0 {
				b.WriteString(`\`) // a join
			}
			if r.Intn(5) == 0 {
				b.WriteString(`\\`)
			}
		}
		if r.Intn(8) == 0 {
			b.WriteString("\r")
		}
		b.WriteString("\n")
	}
	b.WriteString(ind + `"""`)
	return b.String()
}

// TestBlockFormat formats generated programs with literals in many places:
// the values never change and a second pass changes nothing.
func TestBlockFormat(t *testing.T) {
	r := rand.New(rand.NewSource(7))
	ctxs := []string{
		"  let s = %s;\n",
		"  println(%s);\n",
		"  if n > 0 {\n      let s = %s;\n      println(s);\n  }\n",
		"  let t = pair(1, %s, f(%s));\n",
		"  let m = match n { _ => %s };\n",
		"  let u = 1 + len(%s) + 2;\n",
		"  let c = obj.call(\"a\", %s, 3)?.more(%s).more(\"b\");\n",
		"  while n < 3 {\n  let s = h(%s);  // after\n  }\n",
		"  let v = %s; // trailing\n  let w = 2;\n",
		"        let s = text_of(%s);\n        free(s);\n",
		"  call(a, b, c, d, e, g_long_name_one, g_long_name_two, g_long_name_three, %s, x);\n",
	}
	for it := 0; it < 600; it++ {
		ctx := ctxs[r.Intn(len(ctxs))]
		lits := make([]any, strings.Count(ctx, "%s"))
		for i := range lits {
			lits[i] = genBlock(r, r.Intn(3) == 0)
		}
		src := "const K = " + genBlock(r, false) + "\n\nfn main() {\n  let n = 1;\n" + fmt.Sprintf(ctx, lits...) + "}\n"
		before, err := syntax.ParseFile("g.tgn", src)
		if err != nil {
			t.Fatalf("generated source does not parse: %s\n%s", err.Msg, src)
		}
		out := format.Program(before)
		after, err := syntax.ParseFile("g.tgn", out)
		if err != nil {
			t.Fatalf("formatted source does not parse: %s\n--- source\n%s\n--- formatted\n%s", err.Msg, src, out)
		}
		if a, b := dumpProg(before), dumpProg(after); a != b {
			t.Fatalf("the formatter changed a value\n--- source\n%s\n--- formatted\n%s", src, out)
		}
		if again := format.Program(after); again != out {
			t.Fatalf("not idempotent\n--- once\n%s\n--- twice\n%s", out, again)
		}
	}
}

func TestBlockFormatForms(t *testing.T) {
	src := "const A = \"\"\"{\"a\": 1}\"\"\"\n\nfn main() {\n        let s = \"\"\"\n      one  \n        two\n\n         \n      \"\"\";\n  println(s); // c\n  let t = f\"\"\"\n  x {1 + 2}\n  \"\"\"; // d\n}\n"
	want := "const A = \"\"\"{\"a\": 1}\"\"\"\n\nfn main() {\n  let s = \"\"\"\n    one  \n      two\n\n       \n    \"\"\";\n  println(s);  // c\n  let t = f\"\"\"\n    x {1 + 2}\n    \"\"\";  // d\n}\n"
	got, err := format.Source("g.tgn", src)
	if err != nil {
		t.Fatal(err.Msg)
	}
	if got != want {
		t.Errorf("got:\n%s\nwant:\n%s", got, want)
	}
}
