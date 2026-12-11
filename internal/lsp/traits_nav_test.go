package lsp

import (
	"path/filepath"
	"strings"
	"testing"
)

const traitNav = `trait Base { fn base(x: &Self) -> int }
trait Shape: Base {
  fn area(s: &Self) -> int
  fn total(s: &Self) -> int = area(s) + base(s)
}
enum box[T: type] { Empty, Full(v: T) }
impl[T: Shape] Base for box[T] {
  fn base(b: &box[T]) -> int = match b { Empty => 0, Full(v) => base(v) }
}
fn main() {}
`

// Supertraits, default bodies and generic impls: a supertrait name is a
// use of the trait, and an impl's type parameter is bound in its block.
func TestTraitReferences(t *testing.T) {
	needZ3(t)
	dir := t.TempDir()
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, traitNav)
	eq := func(what string, got []string, want ...string) {
		t.Helper()
		if strings.Join(got, " ") != strings.Join(want, " ") {
			t.Errorf("%s: got %v, want %v", what, got, want)
		}
	}
	eq("Base", c.refs(uri, at(t, traitNav, "Base", 0, 1), true), "main.tgn:0:6", "main.tgn:1:13", "main.tgn:6:15")
	eq("Shape", c.refs(uri, at(t, traitNav, "Shape", 0, 1), true), "main.tgn:1:6", "main.tgn:6:8")
	eq("impl's T", c.refs(uri, at(t, traitNav, "T: Shape", 0, 0), true), "main.tgn:6:28", "main.tgn:6:5", "main.tgn:7:18")
	eq("enum's T", c.refs(uri, at(t, traitNav, "T: type", 0, 0), true), "main.tgn:5:35", "main.tgn:5:9")
	eq("area", c.refs(uri, at(t, traitNav, "area", 0, 1), true), "main.tgn:2:5", "main.tgn:3:30")
	eq("base", c.refs(uri, at(t, traitNav, "base", 0, 1), true), "main.tgn:0:16", "main.tgn:3:40", "main.tgn:7:5", "main.tgn:7:64")
}
