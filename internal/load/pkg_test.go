package load_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/pkg"
)

// src is a pkg.Source over in-memory files.
type src map[string]map[string]map[string]string

func (s src) Versions(p string) ([]string, error) {
	var vs []string
	for v := range s[p] {
		vs = append(vs, v)
	}
	return vs, nil
}

func (s src) Fetch(p, v, dst string) (string, error) {
	for name, text := range s[p][v] {
		fp := filepath.Join(dst, filepath.FromSlash(name))
		os.MkdirAll(filepath.Dir(fp), 0o755)
		if err := os.WriteFile(fp, []byte(text), 0o644); err != nil {
			return "", err
		}
	}
	return "c0ffee", nil
}

func put(t *testing.T, file, text string) {
	t.Helper()
	os.MkdirAll(filepath.Dir(file), 0o755)
	if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
		t.Fatal(err)
	}
}

// project sets up an app requiring example.com/u/lib v1.0.0 (fetched
// into a cache in a temp dir) and returns the app's directory.
func project(t *testing.T, main string) string {
	t.Helper()
	dir := t.TempDir()
	cache := filepath.Join(dir, "cache")
	t.Setenv("TYGIN_PKG", cache)
	s := src{"example.com/u/lib": {"v1.0.0": {
		"tygin.pkg":      "package example.com/u/lib\nversion 1.0.0\n",
		"ints.tgn":       "overflow check\nimport \"util/half\"\npub fn twice(x: int) -> int = x + x\n",
		"util/half.tgn":  "pub fn half(x: int) -> int = x / 2\n",
		"bad/escape.tgn": "import \"../../outside\"\nfn e() -> int = 1\n",
		"glue.c":         "int glue(void) { return 1; }\n",
		"linked.tgn":     "link \"glue.c\"\nfn l() -> int = 1\n",
		"broken.tgn":     "fn b( -> int = 1\n",
	}}}
	app := filepath.Join(dir, "app")
	put(t, filepath.Join(app, pkg.ManifestName), "package example.com/me/app\n")
	if err := pkg.Get(filepath.Join(app, pkg.ManifestName), []string{"example.com/u/lib"}, pkg.Env{Cache: cache, Source: s}); err != nil {
		t.Fatal(err)
	}
	put(t, filepath.Join(app, "main.tgn"), main)
	return app
}

func TestPackageImport(t *testing.T) {
	app := project(t, "import \"example.com/u/lib/ints\" as ints\nimport \"example.com/u/lib/linked\"\nimport \"example.com/me/app/sub/own\"\nfn main() { println(ints.twice(own())); }\n")
	put(t, filepath.Join(app, "sub", "own.tgn"), "pub fn own() -> int = 3\n")
	res, err := load.Load(filepath.Join(app, "main.tgn"), load.Options{})
	if err != nil {
		t.Fatal(res.Render(err, false))
	}
	var paths []string
	for _, f := range res.Files {
		paths = append(paths, f.Path)
	}
	got := strings.Join(paths, " ")
	want := "example.com/u/lib@v1.0.0/util/half.tgn example.com/u/lib@v1.0.0/ints.tgn example.com/u/lib@v1.0.0/linked.tgn " + filepath.Join(app, "sub", "own.tgn") + " " + filepath.Join(app, "main.tgn")
	if got != want {
		t.Errorf("files:\n got %s\nwant %s", got, want)
	}
	f := res.File("example.com/u/lib@v1.0.0/ints.tgn")
	if f.Package != "example.com/u/lib@v1.0.0" || !f.ReadOnly() || !strings.HasSuffix(f.Disk, filepath.Join("example.com", "u", "lib@v1.0.0", "ints.tgn")) {
		t.Errorf("file = %+v", f)
	}
	if res.Prog.OverflowFiles["example.com/u/lib@v1.0.0/ints.tgn"] != "check" {
		t.Errorf("overflow files = %v", res.Prog.OverflowFiles)
	}
	names := map[string]bool{}
	for _, d := range res.Prog.Decls {
		names[d.Name] = true
	}
	if !names["ints.twice"] || !names["half"] {
		t.Errorf("decls = %v", names)
	}
	if len(res.Prog.Links) != 1 || res.Prog.Links[0].Path != filepath.ToSlash(filepath.Join(filepath.Dir(f.Disk), "glue.c")) {
		t.Errorf("links = %+v", res.Prog.Links)
	}
}

func TestPackageErrors(t *testing.T) {
	for _, c := range []struct{ main, want string }{
		{"import \"example.com/u/lib/nope\"\nfn main() { }\n", "the package example.com/u/lib has no file nope.tgn"},
		{"import \"example.com/u/lib/bad/escape\"\nfn main() { }\n", "leaves the package example.com/u/lib"},
		{"import \"example.com/u/other/x\"\nfn main() { }\n", "'tygin pkg get example.com/u/other'"},
		{"import \"example.com/u/lib\"\nfn main() { }\n", "names the package example.com/u/lib, not a file in it"},
		{"import \"example.com/u/lib/broken\"\nfn main() { }\n", "--> example.com/u/lib@v1.0.0/broken.tgn:1:"},
	} {
		app := project(t, c.main)
		res, err := load.Load(filepath.Join(app, "main.tgn"), load.Options{})
		if err == nil {
			t.Errorf("%q loaded", c.main)
			continue
		}
		if msg := res.Render(err, false); !strings.Contains(msg, c.want) {
			t.Errorf("%q: error\n%s\nwant %q", c.main, msg, c.want)
		}
	}
}

func TestPackageHashChecked(t *testing.T) {
	app := project(t, "import \"example.com/u/lib/ints\"\nfn main() { }\n")
	f := filepath.Join(pkg.ModDir(pkg.CacheDir(), "example.com/u/lib", "v1.0.0"), "ints.tgn")
	os.Chmod(f, 0o644)
	put(t, f, "fn twice(x: int) -> int = 0\n")
	res, err := load.Load(filepath.Join(app, "main.tgn"), load.Options{})
	if err == nil || !strings.Contains(res.Render(err, false), "do not match tygin.lock") {
		t.Errorf("err = %v", err)
	}
	// a missing cache tells to fetch
	os.RemoveAll(pkg.CacheDir())
	res, err = load.Load(filepath.Join(app, "main.tgn"), load.Options{})
	if err == nil || !strings.Contains(res.Render(err, false), "run 'tygin pkg get'") {
		t.Errorf("err = %v", err)
	}
}

func TestPackageManifestErrors(t *testing.T) {
	dir := t.TempDir()
	put(t, filepath.Join(dir, "main.tgn"), "import \"example.com/u/lib/ints\"\nfn main() { }\n")
	res, err := load.Load(filepath.Join(dir, "main.tgn"), load.Options{})
	if err == nil || !strings.Contains(res.Render(err, false), "there is no tygin.pkg") {
		t.Errorf("no manifest: %v", err)
	}
	put(t, filepath.Join(dir, pkg.ManifestName), "package example.com/me/app\nrequire example.com/u/lib 1\n")
	res, err = load.Load(filepath.Join(dir, "main.tgn"), load.Options{})
	if msg := res.Render(err, false); err == nil || !strings.Contains(msg, "tygin.pkg:2:1") || !strings.Contains(msg, "require example.com/u/lib 1") {
		t.Errorf("bad manifest:\n%s", msg)
	}
	put(t, filepath.Join(dir, pkg.ManifestName), "package example.com/me/app\nrequire example.com/u/lib v1.0.0\n")
	res, err = load.Load(filepath.Join(dir, "main.tgn"), load.Options{})
	if err == nil || !strings.Contains(res.Render(err, false), "has no lock file") {
		t.Errorf("no lock: %v", err)
	}
	// a relative directory whose name has a dot still works without a manifest entry
	put(t, filepath.Join(dir, "v1.x", "f.tgn"), "fn f() -> int = 1\n")
	put(t, filepath.Join(dir, "main.tgn"), "import \"v1.x/f\"\nfn main() { }\n")
	if res, err := load.Load(filepath.Join(dir, "main.tgn"), load.Options{}); err != nil {
		t.Error(res.Render(err, false))
	}
}
