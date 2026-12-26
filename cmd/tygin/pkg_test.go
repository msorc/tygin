package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/pkg"
	"github.com/msorc/tygin/internal/static"
)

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

// Debug builds point #line directives of package files at the module
// cache, not at their display names.
func TestPackageLineDirectives(t *testing.T) {
	dir := t.TempDir()
	cache := filepath.Join(dir, "cache")
	t.Setenv("TYGIN_PKG", cache)
	mf := filepath.Join(dir, "app", pkg.ManifestName)
	os.MkdirAll(filepath.Dir(mf), 0o755)
	os.WriteFile(mf, []byte("package example.com/me/app\n"), 0o644)
	if err := pkg.Get(mf, []string{"example.com/u/lib"}, pkg.Env{Cache: cache, Source: oneVersion{"ints.tgn": "overflow off\npub fn twice(x: int) -> int = x + x\n"}}); err != nil {
		t.Fatal(err)
	}
	main := filepath.Join(dir, "app", "main.tgn")
	os.WriteFile(main, []byte("import \"example.com/u/lib/ints\"\nfn main() { println(twice(2)); }\n"), 0o644)
	res, err := load.Load(main, load.Options{})
	if err != nil {
		t.Fatal(res.Render(err, false))
	}
	solver, serr := static.NewSolver()
	if serr != nil {
		t.Skip("no SMT solver:", serr)
	}
	if errs := check.Check(res.Prog, solver); len(errs) > 0 {
		t.Fatal(errs[0])
	}
	setLineFix(res)
	defer func() { lineFix = nil }()
	c := generate(res.Prog, main, true)
	disk := filepath.Join(pkg.ModDir(cache, "example.com/u/lib", "v1.0.0"), "ints.tgn")
	if !strings.Contains(c, "\""+strings.ReplaceAll(disk, `\`, `\\`)+"\"\n") { // a C string
		t.Errorf("no #line to %s in:\n%s", disk, c[:min(len(c), 400)])
	}
}
