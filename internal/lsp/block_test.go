package lsp

import (
	"path/filepath"
	"strings"
	"testing"
)

const blockProg = `fn main() {
  let count = 3;
  let t = f"""
    first {count}
    second: {count + 1}, {{braces}}
      third {count:5}
    """;
  println(t);
  free(t);
  println(count);
}
`

// The holes of an f""" over several lines are found, renamed and shown
// at their own lines.
func TestBlockHoles(t *testing.T) {
	needZ3(t)
	dir := t.TempDir()
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, blockProg)
	if ds := c.diagnosticsAt(uri, 1); len(ds) != 0 {
		t.Fatalf("diagnostics: %v", ds)
	}

	got := c.refs(uri, at(t, blockProg, "count", 0, 1), true)
	want := []string{"main.tgn:1:6", "main.tgn:3:11", "main.tgn:4:13", "main.tgn:5:13", "main.tgn:9:10"}
	if strings.Join(got, " ") != strings.Join(want, " ") {
		t.Errorf("references: got %v, want %v", got, want)
	}
	// From a hole on a later line.
	got = c.refs(uri, at(t, blockProg, "count + 1", 0, 1), false)
	if len(got) != 4 {
		t.Errorf("references from a hole: %v", got)
	}
	res := c.call("textDocument/rename", map[string]any{"textDocument": map[string]any{"uri": uri},
		"position": at(t, blockProg, "count:5", 0, 2), "newName": "total"})
	out := applyEdits(t, blockProg, get(res, "changes", uri))
	if w := strings.ReplaceAll(blockProg, "count", "total"); out != w {
		t.Errorf("rename:\n%s", out)
	}
	hover := func(p map[string]any) string {
		h := c.call("textDocument/hover", tdp(uri, p))
		if h == nil {
			return ""
		}
		v, _ := get(h, "contents", "value").(string)
		return v
	}
	for _, needle := range []string{"count + 1", "count:5", "count}", "println(count"} {
		off := 1
		if strings.HasPrefix(needle, "println") {
			off = 9
		}
		if v := hover(at(t, blockProg, needle, 0, off)); !strings.Contains(v, "count: int") {
			t.Errorf("hover on count in %q: %q", needle, v)
		}
	}
}
