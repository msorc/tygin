package lsp

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/pkg"
)

// oneVersion is a pkg.Source with one package version.
type oneVersion map[string]string

func (oneVersion) Versions(string) ([]string, error) { return []string{"v1.0.0"}, nil }

func (o oneVersion) Fetch(p, v, dst string) (string, error) {
	for name, text := range o {
		f := filepath.Join(dst, name)
		os.MkdirAll(filepath.Dir(f), 0o755)
		if err := os.WriteFile(f, []byte(text), 0o644); err != nil {
			return "", err
		}
	}
	return "abc", nil
}

// Definitions lead into the module cache; package names cannot be
// renamed.
func TestPackageNavigation(t *testing.T) {
	dir := t.TempDir()
	cache := filepath.Join(dir, "cache")
	t.Setenv("TYGIN_PKG", cache)
	mf := filepath.Join(dir, "app", pkg.ManifestName)
	os.MkdirAll(filepath.Dir(mf), 0o755)
	os.WriteFile(mf, []byte("package example.com/me/app\n"), 0o644)
	src := oneVersion{"ints.tgn": "pub fn twice(x: int) -> int = x + x\n"}
	if err := pkg.Get(mf, []string{"example.com/u/lib"}, pkg.Env{Cache: cache, Source: src}); err != nil {
		t.Fatal(err)
	}
	main := filepath.Join(dir, "app", "main.tgn")
	text := "import \"example.com/u/lib/ints\" as ints\nfn main() { println(ints.twice(2)); }\n"
	os.WriteFile(main, []byte(text), 0o644)
	c, _ := startServer(t)
	c.call("initialize", map[string]any{})
	uri := pathToURI(main)
	c.open(uri, text)
	if ds := c.diagnostics(uri); len(ds) != 0 {
		t.Fatalf("diagnostics: %v", ds)
	}
	cached := filepath.Join(pkg.ModDir(cache, "example.com/u/lib", "v1.0.0"), "ints.tgn")
	def := c.call("textDocument/definition", tdp(uri, at(t, text, "twice", 0, 1)))
	if get(def, "uri") != pathToURI(cached) || get(def, "range", "start", "character") != float64(7) {
		t.Errorf("definition: %v", def)
	}
	def = c.call("textDocument/definition", tdp(uri, at(t, text, "ints.twice", 0, 1)))
	if get(def, "uri") != pathToURI(cached) {
		t.Errorf("definition of the import: %v", def)
	}
	_, msg := c.callRaw("textDocument/rename", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": at(t, text, "twice", 0, 1), "newName": "double"})
	if !strings.Contains(msg, "package example.com/u/lib@v1.0.0, which cannot be edited") {
		t.Errorf("rename: %q", msg)
	}
}
