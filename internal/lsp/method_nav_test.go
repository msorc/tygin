package lsp

import (
	"path/filepath"
	"strings"
	"testing"
)

const methodNav = `type button { on: fn(int) -> int, size: int }
impl button {
  fn mk(f: fn(int) -> int) -> button = button { on: f, size: 2 }
}
fn twice(x: int) -> int = x + x
fn size(b: &button) -> int = b.size
fn main() {
  let b = mk(twice);
  println(b.on(1) + b.size() + b.size + 3.twice().twice());
  free(b);
}
`

// Method calls: 'f' in x.f(args) is the function f unless f is a field
// of function type; a field read x.f stays a field.
func TestMethodReferences(t *testing.T) {
	needZ3(t)
	dir := t.TempDir()
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, methodNav)
	eq := func(what string, got []string, want ...string) {
		t.Helper()
		if strings.Join(got, " ") != strings.Join(want, " ") {
			t.Errorf("%s: got %v, want %v", what, got, want)
		}
	}
	eq("twice", c.refs(uri, at(t, methodNav, "twice", 0, 1), true), "main.tgn:4:3", "main.tgn:7:13", "main.tgn:8:42", "main.tgn:8:50")
	eq("fn size", c.refs(uri, at(t, methodNav, "size(b", 0, 1), true), "main.tgn:5:3", "main.tgn:8:22")
	eq("field size", c.refs(uri, at(t, methodNav, "size: int", 0, 1), true), "main.tgn:0:34", "main.tgn:2:55", "main.tgn:5:31", "main.tgn:8:33")
	eq("field on", c.refs(uri, at(t, methodNav, "on:", 0, 0), true), "main.tgn:0:14", "main.tgn:2:48", "main.tgn:8:12")
	res := c.call("textDocument/rename", map[string]any{"textDocument": map[string]any{"uri": uri},
		"position": at(t, methodNav, "twice", 1, 1), "newName": "dbl"})
	if out := applyEdits(t, methodNav, get(res, "changes", uri)); out != strings.ReplaceAll(methodNav, "twice", "dbl") {
		t.Errorf("after rename:\n%s", out)
	}
	def := c.call("textDocument/definition", tdp(uri, at(t, methodNav, "twice()", 0, 1)))
	if l := get(def, "range", "start", "line"); l != float64(4) {
		t.Errorf("definition of twice in 3.twice(): line %v, want 4", l)
	}
	hov := c.call("textDocument/hover", tdp(uri, at(t, methodNav, "twice()", 0, 1)))
	if v, _ := get(hov, "contents", "value").(string); !strings.Contains(v, "fn twice(x: int) -> int") {
		t.Errorf("hover of twice in 3.twice(): %q", v)
	}
}

const methodNavOwn = `type job { run: own fn(int) -> int }
impl job {
  fn mk(f: own fn(int) -> int) -> job = job { run: f }
}
fn main() {
  let a = arr_new(2, 1);
  let j = mk(|x: int| -> int { len(a) });
  println(j.run(1));
  free(j);
}
`

// A field of a linear function type ('own fn') makes x.f(args) a field
// call too.
func TestMethodReferencesOwnField(t *testing.T) {
	needZ3(t)
	dir := t.TempDir()
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, methodNavOwn)
	got := c.refs(uri, at(t, methodNavOwn, "run:", 0, 0), true)
	want := []string{"main.tgn:0:11", "main.tgn:2:46", "main.tgn:7:12"}
	if strings.Join(got, " ") != strings.Join(want, " ") {
		t.Errorf("field run: got %v, want %v", got, want)
	}
}

const sharedNav = `overflow off
type p { x: int }
type q { x: int }
impl p {
  fn p_new() -> p = p { x: 1 }
  fn get(v: &p) -> int = v.x
}
impl q {
  fn q_new() -> q = q { x: 2 }
  fn get(v: &q) -> int = v.x + 1
}
fn main() {
  let a = p_new();
  let b = q_new();
  println(a.get() + get(b));
  free(a);
  free(b);
}
`

// A method name two types share: definition and hover follow the one
// the check picked for each call.
func TestSharedMethodNav(t *testing.T) {
	needZ3(t)
	dir := t.TempDir()
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, sharedNav)
	if ds := c.diagnostics(uri); len(ds) > 0 {
		t.Fatalf("diagnostics: %v", ds)
	}
	for _, tc := range []struct {
		at   string
		line float64
		hov  string
	}{{"get() +", 5, "fn get(v: &p)"}, {"get(b)", 9, "fn get(v: &q)"}} {
		def := c.call("textDocument/definition", tdp(uri, at(t, sharedNav, tc.at, 0, 1)))
		if l := get(def, "range", "start", "line"); l != tc.line {
			t.Errorf("definition of %s: line %v, want %v", tc.at, l, tc.line)
		}
		hov := c.call("textDocument/hover", tdp(uri, at(t, sharedNav, tc.at, 0, 1)))
		if v, _ := get(hov, "contents", "value").(string); !strings.Contains(v, tc.hov) {
			t.Errorf("hover of %s: %q", tc.at, v)
		}
	}
}

// A shared method name is not renamed: one name, several declarations.
func TestSharedMethodRename(t *testing.T) {
	needZ3(t)
	dir := t.TempDir()
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, sharedNav)
	_, msg := c.callRaw("textDocument/prepareRename", tdp(uri, at(t, sharedNav, "get(b)", 0, 1)))
	if !strings.Contains(msg, "several types or traits share") {
		t.Errorf("prepareRename of a shared method: %q", msg)
	}
}
