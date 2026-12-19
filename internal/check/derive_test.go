package check_test

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestDerivePositions checks that errors about a derive are in the program's
// text: at the field, the rule or the derive, without names of generated
// functions.
func TestDerivePositions(t *testing.T) {
	solver := sharedSolver(t)
	for _, c := range []struct {
		name, src string
		line, col int
		want      string
	}{
		{"field", "type a {\n  x: int,\n  s: str,\n}\nderive Json for a;", 4, 3, "a 'str' lives for the whole run"},
		{"option", "type a { x: int }\nderive Json for a { y as \"z\" }", 3, 21, "no field 'y'"},
		{"rule", "type a(n)\n  requires exists k :: 0 <= k && k < n && xs[k] == 0\n{ xs: arr(int, n) }\nderive Json for a;", 3, 12, "a test that something exists"},
		{"payload", "enum a { V(x: int), W(f: fn(int) -> int) }\nderive Json for a;", 2, 23, "function"},
		{"index", "type a(n) { x: int }\nderive Json for a;", 2, 8, "no field gives its index 'n'"},
		{"no Json", "type b { x: int }\ntype a { x: vec[b] }\nderive Json for a;", 3, 10, "'b' has no Json"},
		{"measure", "type b { x: int, m: option[a] }\nimpl b { fn mk(x: int) -> b = b { x: x, m: None } }\nimpl Json for b {\n  fn to_json(x: &b) -> json = JNull\n  fn from_json(v: &json) -> result[b, decode_error] {\n    let y = from_json[Self = a](v)?;\n    free(y);\n    Ok(mk(1))\n  }\n}\ntype a { y: option[b] }\nderive Json for a;", 6, 3, "decreases"},
	} {
		t.Run(c.name, func(t *testing.T) {
			file := filepath.Join(t.TempDir(), "p.tgn")
			src := "import \"std/json\" import \"std/vec\"\n" + c.src + "\n"
			if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
				t.Fatal(err)
			}
			var all []string
			found := false
			for _, e := range diagsWith(t, file, solver) {
				m := fmt.Sprintf("%s:%d:%d: %s %s", e.Pos.File, e.Pos.Line, e.Pos.Col, e.Msg, strings.Join(e.Notes, " "))
				all = append(all, m)
				if e.Pos.Line == c.line && e.Pos.Col == c.col && strings.Contains(m, c.want) {
					found = true
				}
				if strings.Contains(m, "__") || strings.Contains(m, "$") || strings.Contains(m, "_read") {
					t.Errorf("a generated name: %s", m)
				}
			}
			if !found {
				t.Errorf("want %d:%d %q, got\n%s", c.line, c.col, c.want, strings.Join(all, "\n"))
			}
		})
	}
}
