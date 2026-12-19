package lsp

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/check"
)

func TestApplyChange(t *testing.T) {
	// 'é' is 2 bytes and 1 UTF-16 unit; '𝄞' is 4 bytes and 2 units.
	text := "let s = \"é𝄞\"; foo\nbar\n"
	r := func(l1, c1, l2, c2 int) *lspRange { return &lspRange{lspPos{l1, c1}, lspPos{l2, c2}} }
	for _, c := range []struct {
		ch   change
		want string
	}{
		{change{r(0, 15, 0, 18), "baz"}, "let s = \"é𝄞\"; baz\nbar\n"},
		{change{r(0, 10, 0, 12), "x"}, "let s = \"éx\"; foo\nbar\n"},
		{change{r(0, 18, 1, 0), " "}, "let s = \"é𝄞\"; foo bar\n"},
		{change{r(2, 0, 2, 0), "end"}, "let s = \"é𝄞\"; foo\nbar\nend"},
		{change{r(1, 99, 1, 99), "!"}, "let s = \"é𝄞\"; foo\nbar!\n"},
		{change{nil, "all new"}, "all new"},
	} {
		if got := applyChange(text, c.ch); got != c.want {
			t.Errorf("%+v: got %q, want %q", c.ch, got, c.want)
		}
	}
}

func items(v any) map[string]string {
	out := map[string]string{}
	for _, it := range get(v, "items").([]any) {
		m := it.(map[string]any)
		d, _ := m["detail"].(string)
		out[m["label"].(string)] = d
	}
	return out
}

// TestServerQualified edits a document incrementally, then hovers over
// locals and qualified names and asks for completions.
func TestServerQualified(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil && os.Getenv("TYGIN_SMT") == "" {
		t.Skip("z3 not found")
	}
	dir := t.TempDir()
	lib := "pub fn twice(x: int) -> (r: int) ensures r == x + x = x + x\n" +
		"pub type pt(v) { pub x: int(v), pub y: int }\n" +
		"impl pt {\n  pub fn mk(v: int) -> pt(v) = pt { x: v, y: 0 }\n  pub fn drop(p: pt(v)) {\n    let pt { x } = p;\n  }\n}\n" +
		"pub enum color { Red, Green }\n"
	if err := os.WriteFile(filepath.Join(dir, "m.tgn"), []byte(lib), 0o644); err != nil {
		t.Fatal(err)
	}
	c, _ := startServer(t)
	res := c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	if get(res, "capabilities", "textDocumentSync", "change") != float64(2) || get(res, "capabilities", "completionProvider") == nil {
		t.Fatalf("capabilities: %v", res)
	}
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	text := "import \"m\" as m\n\nfn main() {\n  let n = 4;\n  println(n);\n}\n"
	c.notify("textDocument/didOpen", map[string]any{"textDocument": map[string]any{
		"uri": uri, "languageId": "tygin", "version": 1, "text": text,
	}})
	if ds := c.diagnosticsAt(uri, 1); len(ds) != 0 {
		t.Fatalf("diagnostics: %v", ds)
	}
	// Two range edits in one notification: replace 'println(n);' and add
	// a line after 'let n = 4;'.
	rng := func(l1, c1, l2, c2 int) map[string]any {
		return map[string]any{"start": pos(l1, c1), "end": pos(l2, c2)}
	}
	c.notify("textDocument/didChange", map[string]any{
		"textDocument": map[string]any{"uri": uri, "version": 2},
		"contentChanges": []any{
			map[string]any{"range": rng(4, 2, 4, 13), "text": "let p = m.mk(m.twice(n));\n  println(p.x);\n  m.drop(p);"},
			map[string]any{"range": rng(3, 12, 3, 12), "text": "\n  let k = n + 1;"},
		},
	})
	// The text is now:
	//   import "m" as m
	//
	//   fn main() {
	//     let n = 4;
	//     let k = n + 1;
	//     let p = m.mk(m.twice(n));
	//     println(p.x);
	//     m.drop(p);
	//   }
	if ds := c.diagnosticsAt(uri, 2); len(ds) != 0 {
		t.Fatalf("diagnostics after edits: %v", ds)
	}

	hover := func(line, char int) string {
		h := c.call("textDocument/hover", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(line, char)})
		v, _ := get(h, "contents", "value").(string)
		return v
	}
	if v := hover(4, 6); !strings.Contains(v, "k: int(n + 1)") {
		t.Errorf("hover on k: %q", v)
	}
	if v := hover(5, 6); !strings.Contains(v, "p: m.pt(") {
		t.Errorf("hover on p: %q", v)
	}
	if v := hover(5, 17); !strings.Contains(v, "fn m.twice(x: int) -> (r: int)") || !strings.Contains(v, "m.tgn") {
		t.Errorf("hover on m.twice: %q", v)
	}
	if v := hover(5, 10); !strings.Contains(v, "import \"") || !strings.Contains(v, "as m") {
		t.Errorf("hover on the import name: %q", v)
	}
	def := c.call("textDocument/definition", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(5, 17)})
	if get(def, "uri") != pathToURI(filepath.Join(dir, "m.tgn")) || get(def, "range", "start", "character") != float64(7) {
		t.Errorf("definition of m.twice: %v", def)
	}
	def = c.call("textDocument/definition", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(6, 10)})
	if get(def, "uri") != uri || get(def, "range", "start", "line") != float64(5) {
		t.Errorf("definition of local p: %v", def)
	}

	complete := func(line, char int) map[string]string {
		return items(c.call("textDocument/completion", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(line, char)}))
	}
	got := complete(6, 2)
	for _, w := range []string{"n", "k", "p", "m", "main", "println", "let", "while"} {
		if _, ok := got[w]; !ok {
			t.Errorf("completion at statement start lacks %q: %v", w, got)
		}
	}
	if got["k"] != "int(n + 1)" {
		t.Errorf("completion detail of k: %q", got["k"])
	}
	if _, ok := got["twice"]; ok {
		t.Errorf("qualified names offered unqualified: %v", got)
	}
	got = complete(5, 12) // after 'm.'
	for _, w := range []string{"twice", "mk", "pt", "color", "Red"} {
		if _, ok := got[w]; !ok {
			t.Errorf("completion after 'm.' lacks %q: %v", w, got)
		}
	}
	if _, ok := got["let"]; ok {
		t.Errorf("keywords after 'm.': %v", got)
	}
	got = complete(6, 12) // after 'p.'
	if _, ok := got["x"]; !ok || len(got) != 2 {
		t.Errorf("completion of fields: %v", got)
	}
}

// Completion offers the file's own names and the pub names of the files
// it imports: not their private helpers, nor the files they import.
func TestCompletionVisibility(t *testing.T) {
	needZ3(t)
	dir := t.TempDir()
	for name, src := range map[string]string{
		"lib.tgn":  "import \"base\"\npub fn api() -> int = helper() + base_fn()\nfn helper() -> int = 1\n",
		"base.tgn": "pub fn base_fn() -> int = 2\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	text := "import \"lib\"\n\nfn main() {\n  println(api());\n}\n"
	c.open(uri, text)
	got := items(c.call("textDocument/completion", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(3, 2)}))
	if _, ok := got["api"]; !ok {
		t.Errorf("completion lacks the imported pub fn 'api': %v", got)
	}
	for _, n := range []string{"helper", "base_fn"} {
		if _, ok := got[n]; ok {
			t.Errorf("completion offers %q, which main.tgn cannot see", n)
		}
	}
}

// TestLoopHover: hover on a loop's keyword lists what the checker inferred.
func TestLoopHover(t *testing.T) {
	needZ3(t)
	check.NoCheckOverflow = false
	defer func() { check.NoCheckOverflow = true }()
	src := "fn f(a: &arr(int, n)) -> int {\n  var c = 0;\n  for x in a {\n    if x > 3 { c = c + 1; }\n  }\n  for i in 0..3 {}\n  c\n}\nfn main() {}\n"
	uri := pathToURI(filepath.Join(t.TempDir(), "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, src)
	if ds := c.diagnostics(uri); len(ds) != 0 {
		t.Fatalf("diagnostics: %v", ds)
	}
	hover := func(line, char int) any {
		h := c.call("textDocument/hover", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(line, char)})
		if h == nil {
			return nil
		}
		return get(h, "contents", "value")
	}
	if v := hover(2, 3); v != "inferred: `0 <= c`, `c <= (index of x)`" {
		t.Errorf("hover on the first loop: %v", v)
	}
	if v := hover(5, 3); v != nil {
		t.Errorf("hover on a loop with nothing inferred: %v", v)
	}
}
