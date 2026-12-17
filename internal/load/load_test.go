package load_test

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/syntax"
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
		"lib/a.tgn":      "import \"base\"\npub fn a() -> int = base()\n",
		"lib/b.tgn":      "import \"base.tgn\"\npub fn b() -> int = base()\n",
		"lib/base.tgn":   "pub fn base() -> int = 1\n",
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

// A file sees its own constants and the pub ones of the files it
// imports directly, not those of the files that import it (the N of
// size's type stays an implicit index), nor private ones (HIDDEN), nor
// those of files imported by its imports (the root does not see BASE).
func TestConstScope(t *testing.T) {
	opt := memFS(map[string]string{
		"app.tgn":      "import \"lib/a\"\nimport \"lib/b\" as b\nconst N = b.STEP\nfn main() {}\n",
		"lib/a.tgn":    "import \"base\"\npub fn size(a: &arr(int, N)) -> int = BASE\n",
		"lib/b.tgn":    "pub const STEP = 2\npub const TWICE = STEP * 2\nconst HIDDEN = 3\n",
		"lib/base.tgn": "pub const BASE = 1\n",
	})
	res, err := load.Load("app.tgn", opt)
	if err != nil {
		t.Fatal(err)
	}
	for file, want := range map[string]string{
		"": "N b.STEP b.TWICE", "lib/a.tgn": "BASE", "lib/b.tgn": "b.HIDDEN b.STEP b.TWICE", "lib/base.tgn": "BASE",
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
		"lib/c.tgn":  "link \"glue.c\"\nlink \"m\"\npub extern type h drop \"h_free\"\npub extern fn mk() -> h = \"h_new\"\n",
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
			"lib.tgn": "// lib\npub fn Two() -> int = 2\n",
		}, []string{"'Two' is also declared in lib.tgn, which this file imports", "--> app.tgn:2:13", "declared at lib.tgn:2:5"}},
		{"private", map[string]string{
			"app.tgn": "import \"lib\"\nfn main() { println(h()); }\n",
			"lib.tgn": "pub fn f() -> int = h()\nfn h() -> int = 2\n",
		}, []string{"'h' is private to lib.tgn", "--> app.tgn:2:21", "mark it 'pub' at lib.tgn:2:1"}},
		{"private variant", map[string]string{
			"app.tgn": "import \"lib\"\nfn main() { let e = B; }\n",
			"lib.tgn": "enum E { A, B }\n",
		}, []string{"'B' is private to lib.tgn", "mark 'E' 'pub'"}},
		{"not imported", map[string]string{
			"app.tgn": "import \"a\"\nfn main() { println(g()); }\n",
			"a.tgn":   "import \"b\"\npub fn f() -> int = g()\n",
			"b.tgn":   "pub fn g() -> int = 2\n",
		}, []string{"'g' is declared in b.tgn, which this file does not import", "--> app.tgn:2:21", `add 'import "b"'`}},
		{"ambiguous", map[string]string{
			"app.tgn": "import \"a\"\nimport \"b\"\nfn main() { println(g()); }\n",
			"a.tgn":   "pub fn g() -> int = 1\n",
			"b.tgn":   "pub fn g() -> int = 2\n",
		}, []string{"'g' is declared in both a.tgn and b.tgn", "--> app.tgn:3:21", "import one of them with 'as'"}},
		{"private qualified", map[string]string{
			"app.tgn": "import \"a\" as m\nfn main() { println(m.g()); }\n",
			"a.tgn":   "fn g() -> int = 1\n",
		}, []string{"'g' is private to a.tgn", "--> app.tgn:2:21"}},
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
		"a.tgn": "pub enum E { A, B }\npub fn f() -> int = match A { A => 1, B => 2 }\npub fn h(e: E) -> E = e\n",
		"b.tgn": "import \"a\" as w\nimport \"c\" as u\npub fn g() -> int = w.f() + u.f()\n",
		"c.tgn": "pub fn f() -> int = 3\n",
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

// Names of files imported without 'as' keep their spelling, except a
// name two files declare: each non-root declaration of it gets a prefix
// made from its file's name, with the enum it belongs to. Files that do
// not meet do not conflict, and 'pub import' passes names on.
func TestVisibility(t *testing.T) {
	opt := memFS(map[string]string{
		"app.tgn": "import \"one\"\nimport \"facade\"\nfn helper() -> int = 0\n" +
			"fn main() { println(helper() + one() + core() + pick(V)); }\n",
		"one.tgn":    "import \"two\"\nfn helper() -> int = 1\npub fn one() -> int = helper() + two()\n",
		"two.tgn":    "enum helper_kind { V }\nfn helper() -> int = 2\npub fn two() -> int = helper()\n",
		"facade.tgn": "pub import \"core\"\n",
		"core.tgn":   "pub fn core() -> int = 3\npub enum kind { V, W }\npub fn pick(k: kind) -> int = 4\n",
	})
	res, err := load.Load("app.tgn", opt)
	if err != nil {
		t.Fatal(res.Render(err, false))
	}
	var names []string
	for _, d := range res.Prog.Decls {
		names = append(names, d.Name)
	}
	if got, want := strings.Join(names, " "), "two.helper two one.helper one core pick helper main"; got != want {
		t.Errorf("decls: got %q, want %q", got, want)
	}
	var enums []string
	for _, e := range res.Prog.Enums {
		enums = append(enums, e.Name+":"+e.Variants[0].Name)
	}
	if got, want := strings.Join(enums, " "), "two.helper_kind:two.V core.kind:core.V"; got != want {
		t.Errorf("enums: got %q, want %q", got, want)
	}
	if got := fmt.Sprint(callNames(res.Prog.Decls[7].Body)); got != "[println helper one core pick]" {
		t.Errorf("calls in main: %s", got)
	}
	if got := fmt.Sprint(callNames(res.Prog.Decls[3].Body)); got != "[one.helper two]" {
		t.Errorf("calls in one: %s", got)
	}
}

// TestSharedMethods: a method name several owners declare is spelled
// Owner.name; a call of it gets the candidates the file sees, and
// 'Owner.name(...)' names one.
func TestSharedMethods(t *testing.T) {
	opt := memFS(map[string]string{
		"app.tgn": "import \"pq\"\nimport \"tr\"\nimport \"solo\"\n" +
			"fn main() { let a = p_new(); println(get(a) + p.get(a) + only(a)); free(a); }\n",
		"pq.tgn": "pub type p { x: int }\npub type q { x: int }\n" +
			"impl p {\n  pub fn p_new() -> p = p { x: 1 }\n  pub fn get(v: &p) -> int = v.x\n}\n" +
			"impl q {\n  pub fn get(v: &q) -> int = v.x\n}\n",
		"tr.tgn":   "pub trait G {\n  fn get(x: &Self) -> int\n}\n",
		"solo.tgn": "import \"pq\"\nimpl p {\n  pub fn only(v: &p) -> int = v.x\n}\n",
	})
	res, err := load.Load("app.tgn", opt)
	if err != nil {
		t.Fatal(res.Render(err, false))
	}
	var names []string
	for _, d := range res.Prog.Decls {
		names = append(names, d.Name)
	}
	if got, want := strings.Join(names, " "), "p_new p.get q.get only main"; got != want {
		t.Errorf("decls: got %q, want %q", got, want)
	}
	if got := res.Prog.Traits[0].Methods[0].Name; got != "G.get" {
		t.Errorf("trait method: got %q, want G.get", got)
	}
	main := res.Prog.Decls[4]
	var over [][]string
	var walk func(e syntax.Expr)
	walk = func(e syntax.Expr) {
		switch e := e.(type) {
		case *syntax.CallE:
			if len(e.Overloads) > 0 {
				over = append(over, e.Overloads)
			}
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
	walk(main.Body)
	if got := fmt.Sprint(over); got != "[[p.get q.get G.get]]" {
		t.Errorf("overload sets in main: %s", got)
	}
	if got := fmt.Sprint(callNames(main.Body)); !strings.Contains(got, "get p.get only") {
		t.Errorf("calls in main: %s", got)
	}
}

// TestImplicitIndexNames: a name a library's function types use as an
// implicit index stays local to the function, also in its contracts,
// whatever top-level names its importers declare.
func TestImplicitIndexNames(t *testing.T) {
	opt := memFS(map[string]string{
		"app.tgn": "import \"lib\"\ntype p { x: int }\nfn main() { }\n",
		"lib.tgn": "pub fn first(a: &arr(int, p)) -> int\n  requires p > 0\n  ensures p >= 1\n= a[0]\n",
	})
	res, err := load.Load("app.tgn", opt)
	if err != nil {
		t.Fatal(res.Render(err, false))
	}
}
