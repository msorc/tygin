package load_test

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/misha/tygin/internal/load"
	"github.com/misha/tygin/internal/syntax"
)

// memFS serves files from a map, keyed by slash paths.
func memFS(files map[string]string) load.Options {
	return load.Options{ReadFile: func(path string) ([]byte, error) {
		if s, ok := files[filepath.ToSlash(filepath.Clean(path))]; ok {
			return []byte(s), nil
		}
		return nil, &os.PathError{Op: "open", Path: path, Err: os.ErrNotExist}
	}}
}

func TestDiamondLoadsOnce(t *testing.T) {
	opt := memFS(map[string]string{
		"app.tgn":        "import \"lib/a\"\nimport \"lib/b\"\nfn main() { println(a() + b()); }\n",
		"lib/a.tgn":      "import \"base\"\nfn a() -> int = base()\n",
		"lib/b.tgn":      "import \"base.tgn\"\nfn b() -> int = base()\n",
		"lib/base.tgn":   "fn base() -> int = 1\n",
		"lib/unused.tgn": "fn base() -> int = 2\n",
	})
	res, err := load.Load("app.tgn", opt)
	if err != nil {
		t.Fatal(err)
	}
	var paths []string
	for _, f := range res.Files {
		paths = append(paths, filepath.ToSlash(f.Path))
	}
	if got, want := strings.Join(paths, " "), "lib/base.tgn lib/a.tgn lib/b.tgn app.tgn"; got != want {
		t.Errorf("files: got %q, want %q", got, want)
	}
	var names []string
	for _, d := range res.Prog.Decls {
		names = append(names, d.Name+"@"+d.Pos.File)
	}
	if got, want := strings.Join(names, " "), "base@lib/base.tgn a@lib/a.tgn b@lib/b.tgn main@"; got != want {
		t.Errorf("decls: got %q, want %q", got, want)
	}
	if v := res.File("lib/a.tgn").Via; v.Line != 1 || v.File != "" {
		t.Errorf("lib/a.tgn reached via %v, want the root's line 1", v)
	}
	if v := res.File("lib/base.tgn").Via; v.Line != 1 {
		t.Errorf("lib/base.tgn reached via %v, want the root's line 1", v)
	}
}

// A file sees the constants of the files it imports, not of those that
// import it: the N of size's type stays an implicit index.
func TestConstScope(t *testing.T) {
	opt := memFS(map[string]string{
		"app.tgn":      "import \"lib/a\"\nimport \"lib/b\" as b\nconst N = BASE + b.STEP\nfn main() {}\n",
		"lib/a.tgn":    "import \"base\"\nfn size(a: &arr(int, N)) -> int = BASE\n",
		"lib/b.tgn":    "const STEP = 2\nconst TWICE = STEP * 2\n",
		"lib/base.tgn": "const BASE = 1\n",
	})
	res, err := load.Load("app.tgn", opt)
	if err != nil {
		t.Fatal(err)
	}
	for file, want := range map[string]string{
		"": "BASE N b.STEP b.TWICE", "lib/a.tgn": "BASE", "lib/b.tgn": "b.STEP b.TWICE", "lib/base.tgn": "BASE",
	} {
		var names []string
		for n := range res.Prog.ConstScope[file] {
			names = append(names, n)
		}
		sort.Strings(names)
		if got := strings.Join(names, " "); got != want {
			t.Errorf("constants of %q: got %q, want %q", file, got, want)
		}
	}
}

// 'link' files are relative to the file that names them; libraries are
// kept as named, and each link is listed once.
func TestLinks(t *testing.T) {
	// C files are looked up on disk.
	dir := t.TempDir()
	for name, src := range map[string]string{
		"app.tgn":    "import \"lib/c\" as c\nlink \"m\"\nfn main() { }\n",
		"lib/c.tgn":  "link \"glue.c\"\nlink \"m\"\nextern type h drop \"h_free\"\nextern fn mk() -> h = \"h_new\"\n",
		"lib/glue.c": "",
		"bad.tgn":    "link \"nope.c\"\nfn main() { }\n",
	} {
		p := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	opt := load.Options{}
	res, err := load.Load(filepath.Join(dir, "app.tgn"), opt)
	if err != nil {
		t.Fatal(err)
	}
	var links []string
	for _, ln := range res.Prog.Links {
		links = append(links, filepath.ToSlash(strings.TrimPrefix(ln.Path, dir)))
	}
	if got, want := strings.Join(links, " "), "/lib/glue.c m"; got != want {
		t.Errorf("links: got %q, want %q", got, want)
	}
	if x := res.Prog.Externs; len(x) != 1 || x[0].Name != "c.h" || x[0].Drop != "h_free" {
		t.Errorf("extern types: %+v", x)
	}
	for _, d := range res.Prog.Decls {
		if d.Extern && (d.Name != "c.mk" || d.CSym != "h_new") {
			t.Errorf("extern fn: %s = %q", d.Name, d.CSym)
		}
	}
	if _, err := load.Load(filepath.Join(dir, "bad.tgn"), opt); err == nil || !strings.Contains(err.Msg, "cannot find the C file") {
		t.Errorf("missing link file: %v", err)
	}
}

func TestLoadErrors(t *testing.T) {
	cases := []struct {
		name  string
		files map[string]string
		want  []string // substrings of the rendered error
	}{
		{"missing", map[string]string{
			"app.tgn": "import \"lib/nope\"\nfn main() {}\n",
		}, []string{`cannot find imported file "lib/nope"`, "lib/nope.tgn", "--> app.tgn:1:1"}},
		{"cycle", map[string]string{
			"app.tgn": "import \"a\"\nfn main() {}\n",
			"a.tgn":   "import \"b\"\n",
			"b.tgn":   "\nimport \"a\"\n",
		}, []string{"import cycle: a.tgn imports b.tgn imports a.tgn", "--> b.tgn:2:1", `2 | import "a"`}},
		{"self", map[string]string{
			"app.tgn": "import \"app\"\nfn main() {}\n",
		}, []string{"import cycle: app.tgn imports app.tgn"}},
		{"duplicate", map[string]string{
			"app.tgn": "import \"lib.tgn\"\nenum E { A, Two }\nfn main() {}\n",
			"lib.tgn": "// lib\nfn Two() -> int = 2\n",
		}, []string{"'Two' is defined twice", "--> app.tgn:2:13", "first definition at lib.tgn:2:1"}},
		{"parse error in import", map[string]string{
			"app.tgn": "import \"lib\"\nfn main() {}\n",
			"lib.tgn": "fn f( {}\n",
		}, []string{"--> lib.tgn:1:7", "1 | fn f( {}"}},
		{"late import", map[string]string{
			"app.tgn": "fn main() {}\nimport \"lib\"\n",
		}, []string{"'import' must come before all declarations"}},
	}
	for _, c := range cases {
		res, err := load.Load("app.tgn", memFS(c.files))
		if err == nil {
			t.Errorf("%s: loaded, want an error", c.name)
			continue
		}
		out := res.Render(err, false)
		for _, w := range c.want {
			if !strings.Contains(out, w) {
				t.Errorf("%s: want %q in\n%s", c.name, w, out)
			}
		}
	}
}

func TestQualified(t *testing.T) {
	opt := memFS(map[string]string{
		// b imports a under another name; c and a are both imported as u.
		"app.tgn": "import \"a\" as u\nimport \"b\"\nimport \"c\" as u2x\n" +
			"fn f() -> int = 1\nfn main() { println(u.f() + f() + g() + u2x.f()); }\n",
		"a.tgn": "enum E { A, B }\nfn f() -> int = match A { A => 1, B => 2 }\nfn h(e: E) -> E = e\n",
		"b.tgn": "import \"a\" as w\nimport \"c\" as u\nfn g() -> int = w.f() + u.f()\n",
		"c.tgn": "fn f() -> int = 3\n",
	})
	res, err := load.Load("app.tgn", opt)
	if err != nil {
		t.Fatal(res.Render(err, false))
	}
	var names []string
	for _, d := range res.Prog.Decls {
		names = append(names, d.Name)
	}
	if got, want := strings.Join(names, " "), "u.f u.h u2.f g f main"; got != want {
		t.Errorf("decls: got %q, want %q", got, want)
	}
	if got := res.Prog.Enums[0].Variants[1].Name; got != "u.B" {
		t.Errorf("variant: %q", got)
	}
	if p := res.Prog.Decls[1].Params[0].Ty.(*syntax.TNamed).Name; p != "u.E" {
		t.Errorf("parameter type: %q", p)
	}
	// main calls u.f, f, g and u2x.f, which is c's f: u2.f.
	if got := fmt.Sprint(callNames(res.Prog.Decls[5].Body)); got != "[println u.f f g u2.f]" {
		t.Errorf("calls in main: %s", got)
	}
	if got := fmt.Sprint(callNames(res.Prog.Decls[3].Body)); got != "[u.f u2.f]" {
		t.Errorf("calls in g: %s", got)
	}
}

func callNames(e syntax.Expr) []string {
	var out []string
	var walk func(e syntax.Expr)
	walk = func(e syntax.Expr) {
		switch e := e.(type) {
		case *syntax.CallE:
			out = append(out, e.Name)
			for _, a := range e.Args {
				walk(a)
			}
		case *syntax.BinE:
			walk(e.L)
			walk(e.R)
		case *syntax.BlockE:
			for _, s := range e.Stmts {
				if x, ok := s.(*syntax.ExprS); ok {
					walk(x.X)
				}
			}
			walk(e.Result)
		}
	}
	walk(e)
	return out
}

// Library files in apps/ are checked through the apps that import them.
func TestAppsWithImports(t *testing.T) {
	res, err := load.Load(filepath.Join("..", "..", "apps", "scores.tgn"), load.Options{})
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Files) != 3 {
		t.Errorf("scores.tgn: got %d files, want 3 (ints, arrays, scores)", len(res.Files))
	}
}
