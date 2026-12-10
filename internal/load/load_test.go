package load_test

import (
	"fmt"
	"os"
	"path/filepath"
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
		"app.tygin":        "import \"lib/a\"\nimport \"lib/b\"\nfn main() { println(a() + b()); }\n",
		"lib/a.tygin":      "import \"base\"\nfn a() -> int = base()\n",
		"lib/b.tygin":      "import \"base.tygin\"\nfn b() -> int = base()\n",
		"lib/base.tygin":   "fn base() -> int = 1\n",
		"lib/unused.tygin": "fn base() -> int = 2\n",
	})
	res, err := load.Load("app.tygin", opt)
	if err != nil {
		t.Fatal(err)
	}
	var paths []string
	for _, f := range res.Files {
		paths = append(paths, filepath.ToSlash(f.Path))
	}
	if got, want := strings.Join(paths, " "), "lib/base.tygin lib/a.tygin lib/b.tygin app.tygin"; got != want {
		t.Errorf("files: got %q, want %q", got, want)
	}
	var names []string
	for _, d := range res.Prog.Decls {
		names = append(names, d.Name+"@"+d.Pos.File)
	}
	if got, want := strings.Join(names, " "), "base@lib/base.tygin a@lib/a.tygin b@lib/b.tygin main@"; got != want {
		t.Errorf("decls: got %q, want %q", got, want)
	}
	if v := res.File("lib/a.tygin").Via; v.Line != 1 || v.File != "" {
		t.Errorf("lib/a.tygin reached via %v, want the root's line 1", v)
	}
	if v := res.File("lib/base.tygin").Via; v.Line != 1 {
		t.Errorf("lib/base.tygin reached via %v, want the root's line 1", v)
	}
}

func TestLoadErrors(t *testing.T) {
	cases := []struct {
		name  string
		files map[string]string
		want  []string // substrings of the rendered error
	}{
		{"missing", map[string]string{
			"app.tygin": "import \"lib/nope\"\nfn main() {}\n",
		}, []string{`cannot find imported file "lib/nope"`, "lib/nope.tygin", "--> app.tygin:1:1"}},
		{"cycle", map[string]string{
			"app.tygin": "import \"a\"\nfn main() {}\n",
			"a.tygin":   "import \"b\"\n",
			"b.tygin":   "\nimport \"a\"\n",
		}, []string{"import cycle: a.tygin imports b.tygin imports a.tygin", "--> b.tygin:2:1", `2 | import "a"`}},
		{"self", map[string]string{
			"app.tygin": "import \"app\"\nfn main() {}\n",
		}, []string{"import cycle: app.tygin imports app.tygin"}},
		{"duplicate", map[string]string{
			"app.tygin": "import \"lib.tygin\"\nenum E { A, Two }\nfn main() {}\n",
			"lib.tygin": "// lib\nfn Two() -> int = 2\n",
		}, []string{"'Two' is defined twice", "--> app.tygin:2:13", "first definition at lib.tygin:2:1"}},
		{"parse error in import", map[string]string{
			"app.tygin": "import \"lib\"\nfn main() {}\n",
			"lib.tygin": "fn f( {}\n",
		}, []string{"--> lib.tygin:1:7", "1 | fn f( {}"}},
		{"late import", map[string]string{
			"app.tygin": "fn main() {}\nimport \"lib\"\n",
		}, []string{"'import' must come before all declarations"}},
	}
	for _, c := range cases {
		res, err := load.Load("app.tygin", memFS(c.files))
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
		"app.tygin": "import \"a\" as u\nimport \"b\"\nimport \"c\" as u2x\n" +
			"fn f() -> int = 1\nfn main() { println(u.f() + f() + g() + u2x.f()); }\n",
		"a.tygin": "enum E { A, B }\nfn f() -> int = match A { A => 1, B => 2 }\nfn h(e: E) -> E = e\n",
		"b.tygin": "import \"a\" as w\nimport \"c\" as u\nfn g() -> int = w.f() + u.f()\n",
		"c.tygin": "fn f() -> int = 3\n",
	})
	res, err := load.Load("app.tygin", opt)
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
	res, err := load.Load(filepath.Join("..", "..", "apps", "scores.tygin"), load.Options{})
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Files) != 3 {
		t.Errorf("scores.tygin: got %d files, want 3 (ints, arrays, scores)", len(res.Files))
	}
}
