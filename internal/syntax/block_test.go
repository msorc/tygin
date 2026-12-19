package syntax

import (
	"strings"
	"testing"
)

// strOf lexes src and returns the text of its first string token.
func strOf(t *testing.T, src string) (Token, string) {
	t.Helper()
	toks, _, err := LexFile("t.tgn", src)
	if err != nil {
		t.Fatalf("%q: %s", src, err.Msg)
	}
	return toks[0], toks[0].Text
}

func TestBlockValues(t *testing.T) {
	q := func(n int) string { return strings.Repeat(`"`, n) }
	cases := []struct{ src, want string }{
		{`"""abc"""`, "abc"},
		{`""`, ""},
		{`""""""`, ""},
		{q(3) + `a"b""c` + q(3), `a"b""c`},
		{q(3) + `say "hi` + q(4), `say "hi"`},
		{q(3) + `x` + q(5), `x""`},
		{q(3) + `"` + q(5), `"""`},
		{q(3) + `a\"""b` + q(3), `a"""b`},
		{q(3) + `a\\` + q(3), `a\`},
		{q(3) + `\"` + q(3), `"`},
		{"\"\"\"\n  a\n  b\n  \"\"\"", "a\nb"},
		{"\"\"\"\n  a\n  b\n\n  \"\"\"", "a\nb\n"},
		{"\"\"\"\n  a\n    b\n  \"\"\"", "a\n  b"},
		{"\"\"\"\n\"\"\"", ""},
		{"\"\"\"\n\n\"\"\"", ""},
		{"\"\"\"\n\n\n\"\"\"", "\n"},
		{"\"\"\"\r\n  a\r\n  b\r\n  \"\"\"", "a\nb"},
		{"\"\"\"\n\ta\n\t\tb\n\t\"\"\"", "a\n\tb"},
		{"\"\"\"\n  a\n \n  b\n  \"\"\"", "a\n\nb"},        // a short line of spaces is empty
		{"\"\"\"\n  a\n     \n  b\n  \"\"\"", "a\n   \nb"}, // a longer one keeps the rest
		{"\"\"\"\n  a  \n  \"\"\"", "a  "},
		{"\"\"\"\n  a\\\n  b\n  \"\"\"", "ab"},
		{"\"\"\"\n  a\\\\\n  b\n  \"\"\"", "a\\\nb"},
		{"\"\"\"\n  a\\\\\\\n  b\n  \"\"\"", "a\\b"},
		{"\"\"\"\n  a\\\n  \"\"\"", "a"},
		{"\"\"\"\n  \\tx\n  \"\"\"", "\tx"},       // an escape is not indentation
		{"\"\"\"\n  \\n\n  \"\"\"", "\n"},         // nor a line break
		{"\"\"\"\n  \"\"\\\"x\n  \"\"\"", `"""x`}, // quotes at the start of a line
		{"\"\"\"\n  a \"b\" \"\"c\n  \"\"\"", `a "b" ""c`},
		{"\"\"\"\n\"\"\\\"\n\"\"\"", `"""`},
		{"\"\"\"\n  \"\"\"", ""},
		{"\"\"\"\n  a\n\"\"\"", "  a"},
	}
	for _, c := range cases {
		if _, got := strOf(t, c.src); got != c.want {
			t.Errorf("%q: got %q, want %q", c.src, got, c.want)
		}
	}
	// Runs of 3 to 6 quotes after a text: the last three close.
	for n := 3; n <= 6; n++ {
		src := q(3) + "a" + q(n)
		if _, got := strOf(t, src); got != "a"+q(n-3) {
			t.Errorf("%d quotes: got %q", n, got)
		}
	}
	// Empty texts.
	for _, src := range []string{`""`, `""""""`, "\"\"\"\n\"\"\"", "\"\"\"\n  \"\"\""} {
		if _, got := strOf(t, src); got != "" {
			t.Errorf("%q: got %q", src, got)
		}
	}
}

func TestBlockErrors(t *testing.T) {
	cases := []struct {
		src       string
		msg       string
		line, col int
	}{
		{"\"\"\"\n  a\n", "unterminated", 1, 1},
		{"x\n\"\"\"abc", "unterminated", 2, 1},
		{"\"\"\"\n  a\n b\n  \"\"\"", "not indented", 3, 2},
		{"\"\"\"\n  a\n\tb\n  \"\"\"", "not indented", 3, 1},
		{"\"\"\"abc\n  d\n  \"\"\"", "after the opening quotes", 1, 4},
		{"\"\"\"\n  d\n  e \"\"\"", "before the closing quotes", 3, 3},
		{"\"\"\"\n  a\\q\n  \"\"\"", "unknown escape", 2, 4},
		{"\"\"\"\n  a\n  b \\x\n  \"\"\"", "unknown escape", 3, 5},
		{"\"\"\"\n  a\n  \"\"\"\n  \"\"\"\"", "unterminated", 4, 3},
		{"f\"\"\"\n  a {b\n  c}\n  \"\"\"", "unterminated '{'", 2, 5},
		{"f\"\"\"\n  a\n  a } b\n  \"\"\"", "single '}'", 0, 0},
		{"\"\"\"a\x00b\"\"\"", "zero byte", 1, 1},
	}
	for _, c := range cases {
		_, _, err := LexFile("t.tgn", c.src)
		if err == nil {
			// errors found only by the parser
			_, perr := ParseFile("t.tgn", "fn main() { let s = "+c.src+"; }")
			if perr == nil || !strings.Contains(perr.Msg, c.msg) {
				t.Errorf("%q: want error %q, got %v", c.src, c.msg, perr)
			}
			continue
		}
		if !strings.Contains(err.Msg, c.msg) {
			t.Errorf("%q: got %q, want %q", c.src, err.Msg, c.msg)
		}
		if c.line != 0 && (err.Pos.Line != c.line || err.Pos.Col != c.col) {
			t.Errorf("%q: at %d:%d, want %d:%d", c.src, err.Pos.Line, err.Pos.Col, c.line, c.col)
		}
	}
}

func TestBlockPositions(t *testing.T) {
	src := "let a = \"\"\"\n  x\n  y\n  \"\"\"; // c\nlet b = 1;\n"
	toks, comments, err := LexFile("t.tgn", src)
	if err != nil {
		t.Fatal(err.Msg)
	}
	var s, b Token
	for _, tk := range toks {
		if tk.Kind == StrLit {
			s = tk
		}
		if tk.Text == "b" {
			b = tk
		}
	}
	if s.Pos.Line != 1 || s.Pos.Col != 9 || s.End.Line != 4 || s.End.Col != 5 {
		t.Errorf("literal %v..%v", s.Pos, s.End)
	}
	if b.Pos.Line != 5 || b.Pos.Col != 5 {
		t.Errorf("token after the block at %v", b.Pos)
	}
	if len(comments) != 1 || !comments[0].Trailing || comments[0].Pos.Line != 4 || comments[0].Pos.Col != 8 {
		t.Errorf("comment %+v", comments)
	}
}

func TestBlockFmtPositions(t *testing.T) {
	src := "fn main() {\n  let t = f\"\"\"\n    a {x}\n    \\\n    b {y + zed}\n    \"\"\";\n}\n"
	prog, err := ParseFile("t.tgn", src)
	if err != nil {
		t.Fatal(err.Msg)
	}
	var call *CallE
	for _, st := range prog.Items[0].Fn.Body.(*BlockE).Stmts {
		if l, ok := st.(*LetS); ok {
			call = l.Val.(*CallE)
		}
	}
	if call == nil || len(call.Args) != 2 {
		t.Fatalf("no f-text: %v", call)
	}
	for i, want := range [][2]int{{3, 8}, {5, 8}} {
		p := call.Args[i].Info().Pos
		if p.Line != want[0] || p.Col != want[1] {
			t.Errorf("hole %d at %d:%d, want %d:%d", i, p.Line, p.Col, want[0], want[1])
		}
	}
	// The second hole is a binary expression: its right operand.
	if r := call.Args[1].(*BinE).R.Info().Pos; r.Line != 5 || r.Col != 12 {
		t.Errorf("operand at %v", r)
	}
	// An error inside a hole on a later line.
	_, err = ParseFile("t.tgn", "fn main() {\n  let t = f\"\"\"\n  a\n  {1 + }\n  \"\"\";\n}\n")
	if err == nil || err.Pos.Line != 4 {
		t.Errorf("hole error: %v", err)
	}
	// A hole over two lines.
	_, _, err = LexFile("t.tgn", "f\"\"\"\n  {a +\n  b}\n  \"\"\"")
	if err == nil || !strings.Contains(err.Msg, "unterminated '{'") || err.Pos.Line != 2 {
		t.Errorf("two-line hole: %v", err)
	}
}
