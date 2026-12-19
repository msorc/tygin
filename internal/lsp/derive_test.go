package lsp

import (
	"path/filepath"
	"strings"
	"testing"
)

const deriveProg = `import "std/json"
enum State { Open, Paid }
type order { id: int, max_qty: int, state: State }
derive Json for State { Paid as "paid" }
derive Json for order { max_qty as "maxQty", strict }
type box[T: type] { item: T }
derive[T: Json] Json for box[T];
fn top(o: &order) -> int = o.max_qty
fn main() {}
`

// The names in a 'derive' are those of the type, its fields and variants, and
// a rename that changes the JSON says so.
func TestDerive(t *testing.T) {
	needZ3(t)
	uri := pathToURI(filepath.Join(t.TempDir(), "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, deriveProg)
	if ds := c.diagnosticsAt(uri, 1); len(ds) != 0 {
		t.Fatalf("diagnostics: %v", ds)
	}
	eq := func(what string, got []string, want string) {
		t.Helper()
		if g := strings.Join(got, " "); g != want {
			t.Errorf("%s: got %s, want %s", what, g, want)
		}
	}
	eq("field", c.refs(uri, at(t, deriveProg, "max_qty", 0, 1), true), "main.tgn:2:22 main.tgn:4:24 main.tgn:7:29")
	eq("variant", c.refs(uri, at(t, deriveProg, "Paid", 1, 1), true), "main.tgn:1:19 main.tgn:3:24")
	eq("type", c.refs(uri, at(t, deriveProg, "order", 0, 1), true), "main.tgn:2:5 main.tgn:4:16 main.tgn:7:11")
	eq("type parameter", c.refs(uri, at(t, deriveProg, "T", 2, 0), true), "main.tgn:6:29 main.tgn:6:7")

	hover := func(p map[string]any) string {
		t.Helper()
		res := c.call("textDocument/hover", tdp(uri, p))
		if res == nil {
			return ""
		}
		return get(res, "contents", "value").(string)
	}
	if h := hover(at(t, deriveProg, "derive", 1, 2)); !strings.Contains(h, "impl Json for order {\n  fn to_json(x: &order) -> json\n  fn from_json(v: &json) -> result[order, decode_error]\n}") {
		t.Errorf("hover on derive: %s", h)
	}
	if h := hover(at(t, deriveProg, "id: int", 0, 0)); strings.Contains(h, "from_json") || strings.Contains(h, "id: int(") {
		t.Errorf("hover on a field shows a local of the generated code: %s", h)
	}

	rename := func(p map[string]any, name string) (string, []string) {
		t.Helper()
		c.notes = nil
		res := c.call("textDocument/rename", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": p, "newName": name})
		var shown []string
		for _, n := range c.notes {
			if n["method"] == "window/showMessage" {
				shown = append(shown, get(n, "params", "message").(string))
			}
		}
		return applyEdits(t, deriveProg, get(res, "changes", uri)), shown
	}
	out, shown := rename(at(t, deriveProg, "max_qty", 0, 1), "most")
	if out != strings.ReplaceAll(deriveProg, "max_qty", "most") || len(shown) != 0 {
		t.Errorf("rename of a field with a name in JSON: %v\n%s", shown, out)
	}
	if _, shown := rename(at(t, deriveProg, "id: int", 0, 0), "number"); len(shown) != 1 || !strings.Contains(shown[0], `'number as "id"'`) {
		t.Errorf("rename of a field without one: %v", shown)
	}
	if _, shown := rename(at(t, deriveProg, "Open", 0, 0), "Unpaid"); len(shown) != 1 {
		t.Errorf("rename of a variant without one: %v", shown)
	}
	if _, shown := rename(at(t, deriveProg, "top", 0, 0), "most"); len(shown) != 0 {
		t.Errorf("rename of a function: %v", shown)
	}
}
