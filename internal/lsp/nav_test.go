package lsp

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/syntax"
)

// callRaw is call that returns the error message instead of failing.
func (c *client) callRaw(method string, params any) (any, string) {
	c.nextID++
	id := c.nextID
	c.send(map[string]any{"id": id, "method": method, "params": params})
	for {
		m := c.next()
		if _, isNote := m["method"]; isNote {
			c.notes = append(c.notes, m)
			continue
		}
		if m["id"] != float64(id) {
			c.t.Fatalf("reply to %v, want %d", m["id"], id)
		}
		if e, ok := m["error"]; ok {
			return nil, e.(map[string]any)["message"].(string)
		}
		return m["result"], ""
	}
}

func (c *client) open(uri, text string) {
	c.notify("textDocument/didOpen", map[string]any{"textDocument": map[string]any{
		"uri": uri, "languageId": "tygin", "version": 1, "text": text,
	}})
}

// at finds the n-th (from 0) occurrence of needle in text as an LSP position
// at its start (plus off characters).
func at(t *testing.T, text, needle string, n, off int) map[string]any {
	t.Helper()
	i := -1
	for k := 0; k <= n; k++ {
		j := strings.Index(text[i+1:], needle)
		if j < 0 {
			t.Fatalf("%q occurs fewer than %d times", needle, n+1)
		}
		i += 1 + j
	}
	line := strings.Count(text[:i], "\n")
	col := i - (strings.LastIndex(text[:i], "\n") + 1)
	return pos(line, col+off)
}

func tdp(uri string, p map[string]any) map[string]any {
	return map[string]any{"textDocument": map[string]any{"uri": uri}, "position": p}
}

func (c *client) refs(uri string, p map[string]any, decl bool) []string {
	m := tdp(uri, p)
	m["context"] = map[string]any{"includeDeclaration": decl}
	res := c.call("textDocument/references", m)
	var out []string
	for _, l := range res.([]any) {
		out = append(out, filepath.Base(get(l, "uri").(string))+":"+
			itoa(get(l, "range", "start", "line"))+":"+itoa(get(l, "range", "start", "character")))
	}
	sort.Strings(out)
	return out
}

func itoa(v any) string {
	b, _ := json.Marshal(v)
	return string(b)
}

// applyEdits applies a WorkspaceEdit's edits for uri to text.
func applyEdits(t *testing.T, text string, edits any) string {
	t.Helper()
	b, _ := json.Marshal(edits)
	var es []textEdit
	if err := json.Unmarshal(b, &es); err != nil {
		t.Fatal(err)
	}
	sort.Slice(es, func(i, j int) bool {
		a, b := es[i].Range.Start, es[j].Range.Start
		return a.Line > b.Line || (a.Line == b.Line && a.Character > b.Character)
	})
	for _, e := range es {
		text = applyChange(text, change{Range: &e.Range, Text: e.NewText})
	}
	return text
}

const navProg = `enum shape { Circle, Square }
type pt { x: int, y: int }
impl pt {
  fn make(a: int, b: int) -> pt = pt { x: a, y: b }
  fn getx(p: &pt) -> int = p.x
}
fn area(s: shape) -> int = match s { Circle => 1, Square => 2 }
fn shadow(x: int) -> int {
  let y = x + 1;
  if y > 0 { let x = y * 2; println(x); }
  x + y
}
fn main() {
  println(area(Circle));
  println(shadow(3));
  let p = make(1, 2);
  println(getx(p));
  free(p);
}
`

func needZ3(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil && os.Getenv("TYGIN_SMT") == "" {
		t.Skip("z3 not found")
	}
}

func TestReferencesAndRename(t *testing.T) {
	needZ3(t)
	dir := t.TempDir()
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, navProg)

	eq := func(what string, got []string, want ...string) {
		t.Helper()
		if strings.Join(got, " ") != strings.Join(want, " ") {
			t.Errorf("%s: got %v, want %v", what, got, want)
		}
	}
	// a function: declaration and use
	eq("area", c.refs(uri, at(t, navProg, "area", 0, 1), true), "main.tgn:13:10", "main.tgn:6:3")
	eq("area without declaration", c.refs(uri, at(t, navProg, "area", 1, 1), false), "main.tgn:13:10")
	// a variant, from its use: declaration, the match arm, the call
	eq("Circle", c.refs(uri, at(t, navProg, "Circle", 1, 0), true), "main.tgn:0:13", "main.tgn:13:15", "main.tgn:6:37")
	// a type: its uses in impl, results and literals
	eq("pt", c.refs(uri, at(t, navProg, "type pt", 0, 5), true),
		"main.tgn:1:5", "main.tgn:2:5", "main.tgn:3:29", "main.tgn:3:34", "main.tgn:4:14")
	// a field: declaration, record literal, read
	eq("field x", c.refs(uri, at(t, navProg, "x: int", 0, 0), true), "main.tgn:1:10", "main.tgn:3:39", "main.tgn:4:29")
	// the shadowed local: the inner x and the parameter x are different symbols
	eq("outer x", c.refs(uri, at(t, navProg, "shadow(x", 0, 7), true), "main.tgn:10:2", "main.tgn:7:10", "main.tgn:8:10")
	eq("inner x", c.refs(uri, at(t, navProg, "let x", 0, 4), true), "main.tgn:9:17", "main.tgn:9:36")
	eq("inner x from a use", c.refs(uri, at(t, navProg, "println(x)", 0, 8), true), "main.tgn:9:17", "main.tgn:9:36")
	eq("local y", c.refs(uri, at(t, navProg, "let y", 0, 4), true), "main.tgn:10:6", "main.tgn:8:6", "main.tgn:9:21", "main.tgn:9:5")

	// rename a function: every use changes, and nothing else
	res := c.call("textDocument/rename", map[string]any{"textDocument": map[string]any{"uri": uri},
		"position": at(t, navProg, "area", 0, 1), "newName": "square_area"})
	out := applyEdits(t, navProg, get(res, "changes", uri))
	if want := strings.ReplaceAll(navProg, "area", "square_area"); out != want {
		t.Errorf("rename area:\n%s", out)
	}
	// rename the inner local only
	res = c.call("textDocument/rename", map[string]any{"textDocument": map[string]any{"uri": uri},
		"position": at(t, navProg, "let x", 0, 4), "newName": "z"})
	out = applyEdits(t, navProg, get(res, "changes", uri))
	if !strings.Contains(out, "let z = y * 2; println(z); }\n  x + y") || !strings.Contains(out, "fn shadow(x: int)") {
		t.Errorf("rename inner x:\n%s", out)
	}
	// rename a field: declaration, literal and read
	res = c.call("textDocument/rename", map[string]any{"textDocument": map[string]any{"uri": uri},
		"position": at(t, navProg, "p.x", 0, 2), "newName": "left"})
	out = applyEdits(t, navProg, get(res, "changes", uri))
	if !strings.Contains(out, "type pt { left: int, y: int }") || !strings.Contains(out, "pt { left: a, y: b }") || !strings.Contains(out, "p.left") {
		t.Errorf("rename field:\n%s", out)
	}

	// refusals
	refuse := func(what, method string, p map[string]any, newName, want string) {
		t.Helper()
		m := tdp(uri, p)
		if newName != "" {
			m["newName"] = newName
		}
		_, msg := c.callRaw(method, m)
		if !strings.Contains(msg, want) {
			t.Errorf("%s: error %q, want %q", what, msg, want)
		}
	}
	refuse("built-in", "textDocument/prepareRename", at(t, navProg, "println", 0, 1), "", "built-in")
	refuse("keyword", "textDocument/prepareRename", at(t, navProg, "fn shadow", 0, 0), "", "no name")
	refuse("main", "textDocument/prepareRename", at(t, navProg, "main", 0, 1), "", "entry point")
	refuse("not an identifier", "textDocument/rename", at(t, navProg, "area", 0, 1), "2fast", "not an identifier")
	refuse("keyword name", "textDocument/rename", at(t, navProg, "area", 0, 1), "match", "keyword")
	refuse("built-in name", "textDocument/rename", at(t, navProg, "area", 0, 1), "len", "built-in name")
	refuse("clash with a function", "textDocument/rename", at(t, navProg, "area", 0, 1), "shadow", "clash")
	refuse("capture", "textDocument/rename", at(t, navProg, "let y", 0, 4), "x", "clash")
	refuse("clash with a field", "textDocument/rename", at(t, navProg, "p.x", 0, 2), "y", "")
	ok := c.call("textDocument/prepareRename", tdp(uri, at(t, navProg, "area", 0, 1)))
	if get(ok, "placeholder") != "area" {
		t.Errorf("prepareRename: %v", ok)
	}
}

// A binary '|' or '&' is an operator, not a closure's parameter list or a
// borrow: the names after it are the locals they look like.
func TestReferencesBitwise(t *testing.T) {
	needZ3(t)
	const prog = `type mask { bits: int }
fn mix(flags: int, mask: int) -> int {
  let f = |x: int| x | mask;
  let g = flags & mask;
  f(g) | flags
}
fn main() { println(mix(6, 3)); }
`
	dir := t.TempDir()
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, prog)
	eq := func(what string, got []string, want ...string) {
		t.Helper()
		if strings.Join(got, " ") != strings.Join(want, " ") {
			t.Errorf("%s: got %v, want %v", what, got, want)
		}
	}
	eq("parameter after '&'", c.refs(uri, at(t, prog, "flags: int", 0, 0), true), "main.tgn:1:7", "main.tgn:3:10", "main.tgn:4:9")
	eq("parameter after '|'", c.refs(uri, at(t, prog, "mask: int", 0, 0), true), "main.tgn:1:19", "main.tgn:2:23", "main.tgn:3:18")
	eq("closure parameter", c.refs(uri, at(t, prog, "|x", 0, 1), true), "main.tgn:2:11", "main.tgn:2:19")
}

// Proof hints: a trigger's names are the quantifier's bound vars, and
// 'reveal f' names the spec fn f.
func TestReferencesProofHints(t *testing.T) {
	needZ3(t)
	const prog = `opaque spec fn sq(x: int) -> int = x * x
spec fn pos(a: arr(int), n: int) -> bool = forall i {a[i]} :: 0 <= i && i < n ==> a[i] > 0
fn main() {
  assert sq(3) == 9 by {
    reveal sq;
  }
}
`
	dir := t.TempDir()
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, prog)
	eq := func(what string, got []string, want ...string) {
		t.Helper()
		if strings.Join(got, " ") != strings.Join(want, " ") {
			t.Errorf("%s: got %v, want %v", what, got, want)
		}
	}
	eq("bound var in a trigger", c.refs(uri, at(t, prog, "i {", 0, 0), true), "main.tgn:1:50", "main.tgn:1:55", "main.tgn:1:67", "main.tgn:1:72", "main.tgn:1:84")
	eq("array in a trigger", c.refs(uri, at(t, prog, "a: arr", 0, 0), true), "main.tgn:1:12", "main.tgn:1:53", "main.tgn:1:82")
	eq("revealed spec fn", c.refs(uri, at(t, prog, "sq(x", 0, 0), true), "main.tgn:0:15", "main.tgn:3:9", "main.tgn:4:11")
}

// A parallel loop's counter is bound in its 'owns' and 'ensures' clauses;
// 'parallel' and 'owns' are no names there, but may be names elsewhere.
func TestReferencesParallel(t *testing.T) {
	needZ3(t)
	const prog = `extern fn c_abs(x: int) -> int parallel = "llabs"
fn f(a: &arr(int, n), i: int, owns: int) {
  parallel for i in 0..n owns a[i] ensures a[i] == owns {
    a[i] = owns;
  }
}
fn main() { let a = arr_new(3, c_abs(1)); f(a, 1, 2); free(a); }
`
	dir := t.TempDir()
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, prog)
	eq := func(what string, got []string, want ...string) {
		t.Helper()
		if strings.Join(got, " ") != strings.Join(want, " ") {
			t.Errorf("%s: got %v, want %v", what, got, want)
		}
	}
	eq("counter", c.refs(uri, at(t, prog, "i in", 0, 0), true), "main.tgn:2:15", "main.tgn:2:32", "main.tgn:2:45", "main.tgn:3:6")
	eq("parameter i", c.refs(uri, at(t, prog, "i: int", 0, 0), true), "main.tgn:1:22")
	eq("a parameter named owns", c.refs(uri, at(t, prog, "owns: int", 0, 0), true), "main.tgn:1:30", "main.tgn:2:51", "main.tgn:3:11")
}

// Tuple parameters and nested tuple patterns bind plain locals; the
// implicit indices inside a tuple type are the function's.
func TestReferencesTuples(t *testing.T) {
	needZ3(t)
	const prog = `fn add(p: (int(a), int(b))) -> int(a + b) {
  let (x, y) = p;
  x + y
}
fn main() {
  let ((u, v), w) = ((1, 2), 3);
  println(add((u, v)) + w);
}
`
	dir := t.TempDir()
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, prog)
	eq := func(what string, got []string, want ...string) {
		t.Helper()
		if strings.Join(got, " ") != strings.Join(want, " ") {
			t.Errorf("%s: got %v, want %v", what, got, want)
		}
	}
	eq("tuple parameter", c.refs(uri, at(t, prog, "p:", 0, 0), true), "main.tgn:0:7", "main.tgn:1:15")
	eq("index in a tuple type", c.refs(uri, at(t, prog, "a)", 0, 0), true), "main.tgn:0:15", "main.tgn:0:35")
	eq("nested pattern", c.refs(uri, at(t, prog, "v)", 0, 0), true), "main.tgn:5:11", "main.tgn:6:18")
	eq("outer pattern", c.refs(uri, at(t, prog, "w)", 0, 0), true), "main.tgn:5:15", "main.tgn:6:24")
}

func TestRenameQualifiedImport(t *testing.T) {
	needZ3(t)
	dir := t.TempDir()
	lib := "pub enum color { Red, Blue }\npub fn twice(n: int) -> int = n * 2\npub fn other(c: color) -> int = match c { Red => twice(1), Blue => 2 }\n"
	main := "import \"lib\" as m\n\nfn main() {\n  println(m.twice(3));\n  println(m.other(m.Red));\n}\n"
	libURI, mainURI := pathToURI(filepath.Join(dir, "lib.tgn")), pathToURI(filepath.Join(dir, "main.tgn"))
	if err := os.WriteFile(filepath.Join(dir, "lib.tgn"), []byte(lib), 0o644); err != nil {
		t.Fatal(err)
	}
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(mainURI, main)
	c.open(libURI, lib)

	// from the use m.twice: the declaration and the unqualified use in lib
	got := c.refs(mainURI, at(t, main, "twice", 0, 1), true)
	if want := []string{"lib.tgn:1:7", "lib.tgn:2:49", "main.tgn:3:12"}; strings.Join(got, " ") != strings.Join(want, " ") {
		t.Errorf("references of m.twice: %v, want %v", got, want)
	}
	// from the declaration in the library: the importer's use is found
	// because main.tgn is open
	got = c.refs(libURI, at(t, lib, "fn twice", 0, 4), false)
	if want := []string{"lib.tgn:2:49", "main.tgn:3:12"}; strings.Join(got, " ") != strings.Join(want, " ") {
		t.Errorf("references of twice from lib: %v, want %v", got, want)
	}
	// rename keeps the 'm.' prefix
	res := c.call("textDocument/rename", map[string]any{"textDocument": map[string]any{"uri": mainURI},
		"position": at(t, main, "twice", 0, 1), "newName": "double"})
	if out := applyEdits(t, main, get(res, "changes", mainURI)); out != strings.ReplaceAll(main, "twice", "double") {
		t.Errorf("main after rename:\n%s", out)
	}
	if out := applyEdits(t, lib, get(res, "changes", libURI)); out != strings.ReplaceAll(lib, "twice", "double") {
		t.Errorf("lib after rename:\n%s", out)
	}
	// a variant through the alias
	res = c.call("textDocument/rename", map[string]any{"textDocument": map[string]any{"uri": mainURI},
		"position": at(t, main, "m.Red", 0, 3), "newName": "Crimson"})
	if out := applyEdits(t, main, get(res, "changes", mainURI)); !strings.Contains(out, "m.other(m.Crimson)") {
		t.Errorf("variant rename in main:\n%s", out)
	}
	if out := applyEdits(t, lib, get(res, "changes", libURI)); !strings.Contains(out, "{ Crimson, Blue }") || !strings.Contains(out, "Crimson => twice(1)") {
		t.Errorf("variant rename in lib:\n%s", out)
	}
	// a clash in the library is refused
	_, msg := c.callRaw("textDocument/rename", map[string]any{"textDocument": map[string]any{"uri": mainURI},
		"position": at(t, main, "twice", 0, 1), "newName": "other"})
	if !strings.Contains(msg, "cannot rename") {
		t.Errorf("clash: %q", msg)
	}
}

// TestRenameEverywhere renames every symbol of every example to a fresh
// name: the server must accept each rename it offers (the re-resolution
// check passes), and must produce edits that parse.
func TestRenameEverywhere(t *testing.T) {
	needZ3(t)
	if testing.Short() || raceEnabled {
		t.Skip("slow (minutes, and past the test timeout under -race)")
	}
	files, _ := filepath.Glob("../../examples/*.tgn")
	more, _ := filepath.Glob("../../apps/*.tgn")
	files = append(files, more...)
	const groups = 8 // side by side, each with a server of its own
	for g := range groups {
		var mine []string
		for i := g; i < len(files); i += groups {
			mine = append(mine, files[i])
		}
		t.Run(strconv.Itoa(g), func(t *testing.T) {
			t.Parallel()
			renameEverywhere(t, mine)
		})
	}
}

// renameEverywhere renames each name of the files, one at a time.
func renameEverywhere(t *testing.T, files []string) {
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	for _, f := range files {
		b, _ := os.ReadFile(f)
		abs, _ := filepath.Abs(f)
		uri := pathToURI(abs)
		c.open(uri, string(b))
		d := &document{uri: uri, path: abs, text: string(b)}
		ws, err := NewServer(strings.NewReader(""), os.Stderr, nil).buildWorkspace(d, nil)
		if err != nil {
			t.Errorf("%s: %s", f, err.Msg)
			continue
		}
		seen := map[string]bool{}
		for _, o := range ws.files[abs].occs {
			if o.key == "" || seen[o.key] || ws.renamable(o) != "" {
				continue
			}
			seen[o.key] = true
			name := "zz_renamed"
			if ws.isConst(o.key) {
				name = "ZZ_RENAMED"
			}
			res, msg := c.callRaw("textDocument/rename", map[string]any{"textDocument": map[string]any{"uri": uri},
				"position": pos(o.pos.Line-1, o.pos.Col-1), "newName": name})
			if msg != "" {
				t.Errorf("%s:%d: renaming %s: %s", filepath.Base(f), o.pos.Line, o.name, msg)
				continue
			}
			if ch := res.(map[string]any)["changes"].(map[string]any); len(ch) == 1 {
				out := applyEdits(t, string(b), ch[uri])
				if _, perr := syntax.ParseFile("", out); perr != nil {
					t.Errorf("%s:%d: renaming %s gives unparsable text: %s", filepath.Base(f), o.pos.Line, o.name, perr.Msg)
				}
			}
		}
		c.notify("textDocument/didClose", map[string]any{"textDocument": map[string]any{"uri": uri}})
	}
}

func TestConstNavigation(t *testing.T) {
	needZ3(t)
	const src = `const WIDTH = 8
const CELLS = WIDTH * 4
fn last(a: &arr(int, CELLS)) -> int
  requires a[0] < CELLS
= a[CELLS - 1]
`
	uri := pathToURI(filepath.Join(t.TempDir(), "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, src)
	want := []string{"main.tgn:1:6", "main.tgn:2:21", "main.tgn:3:18", "main.tgn:4:4"}
	if got := c.refs(uri, at(t, src, "CELLS", 1, 1), true); strings.Join(got, " ") != strings.Join(want, " ") {
		t.Errorf("references: got %v, want %v", got, want)
	}
	def := c.call("textDocument/definition", tdp(uri, at(t, src, "WIDTH", 1, 0)))
	if get(def, "range", "start", "line") != 0.0 || get(def, "range", "start", "character") != 6.0 {
		t.Errorf("definition: %v", def)
	}
	hov := c.call("textDocument/hover", tdp(uri, at(t, src, "CELLS", 2, 1)))
	if got := get(hov, "contents", "value"); got != "```tygin\nconst CELLS = WIDTH * 4\n```" {
		t.Errorf("hover: %v", got)
	}
	m := tdp(uri, at(t, src, "CELLS", 0, 0))
	m["newName"] = "AREA"
	if out := applyEdits(t, src, get(c.call("textDocument/rename", m), "changes", uri)); out != strings.ReplaceAll(src, "CELLS", "AREA") {
		t.Errorf("rename:\n%s", out)
	}
	m["newName"] = "area"
	if _, msg := c.callRaw("textDocument/rename", m); !strings.Contains(msg, "capital letter") {
		t.Errorf("rename to a lower-case name: %q", msg)
	}
	syms := c.call("textDocument/documentSymbol", map[string]any{"textDocument": map[string]any{"uri": uri}})
	if get(syms, 0, "name") != "WIDTH" || get(syms, 0, "kind") != float64(symConstant) {
		t.Errorf("symbols: %v", syms)
	}
	if items := c.call("textDocument/completion", tdp(uri, at(t, src, "CELLS - 1", 0, 2))); !strings.Contains(fmt.Sprint(items), "WIDTH * 4") {
		t.Errorf("completion lacks the constant: %v", items)
	}
}

// The function of an 'operator' line is a reference to it.
func TestOperatorNavigation(t *testing.T) {
	needZ3(t)
	const src = `extern struct p {
  x: float,
}
fn p_add(a: p, b: p) -> p = p { x: a.x + b.x }
operator + = p_add
fn f(a: p) -> p = p_add(a, a + a)
`
	uri := pathToURI(filepath.Join(t.TempDir(), "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, src)
	want := []string{"main.tgn:3:3", "main.tgn:4:13", "main.tgn:5:18"}
	if got := c.refs(uri, at(t, src, "p_add", 1, 1), true); strings.Join(got, " ") != strings.Join(want, " ") {
		t.Errorf("references: got %v, want %v", got, want)
	}
	def := c.call("textDocument/definition", tdp(uri, at(t, src, "p_add", 1, 0)))
	if get(def, "range", "start", "line") != 3.0 || get(def, "range", "start", "character") != 3.0 {
		t.Errorf("definition: %v", def)
	}
	m := tdp(uri, at(t, src, "p_add", 0, 0))
	m["newName"] = "plus"
	if out := applyEdits(t, src, get(c.call("textDocument/rename", m), "changes", uri)); out != strings.ReplaceAll(src, "p_add", "plus") {
		t.Errorf("rename:\n%s", out)
	}
}

func TestDocumentSymbols(t *testing.T) {
	needZ3(t)
	dir := t.TempDir()
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.open(uri, navProg)
	res := c.call("textDocument/documentSymbol", map[string]any{"textDocument": map[string]any{"uri": uri}})
	var names []string
	for _, s := range res.([]any) {
		n := get(s, "name").(string)
		if ch, ok := get(s, "children").([]any); ok {
			for _, k := range ch {
				n += " > " + get(k, "name").(string)
			}
		}
		names = append(names, n)
	}
	want := "shape > Circle > Square|pt > x > y|impl pt > make > getx|area|shadow|main"
	if got := strings.Join(names, "|"); got != want {
		t.Errorf("outline: %s, want %s", got, want)
	}
	if get(res, 3, "kind") != float64(symFunction) || get(res, 0, "kind") != float64(symEnum) {
		t.Errorf("kinds: %v", res)
	}
	ws := c.call("workspace/symbol", map[string]any{"query": "AREA"})
	if len(ws.([]any)) != 1 || get(ws, 0, "name") != "area" {
		t.Errorf("workspace symbols: %v", ws)
	}
	caps := c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	for _, k := range []string{"referencesProvider", "renameProvider", "documentSymbolProvider", "workspaceSymbolProvider", "codeActionProvider"} {
		if get(caps, "capabilities", k) == nil {
			t.Errorf("capability %s not advertised", k)
		}
	}
}

func TestCodeActions(t *testing.T) {
	needZ3(t)
	dir := t.TempDir()
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	fix := func(name, text string, want string, title string) {
		t.Helper()
		uri := pathToURI(filepath.Join(dir, name))
		c.open(uri, text)
		ds := c.diagnostics(uri)
		if len(ds) == 0 {
			t.Fatalf("%s: no diagnostics", name)
		}
		res := c.call("textDocument/codeAction", map[string]any{"textDocument": map[string]any{"uri": uri},
			"range": map[string]any{"start": pos(0, 0), "end": pos(0, 0)}, "context": map[string]any{"diagnostics": ds}})
		acts, _ := res.([]any)
		if len(acts) == 0 {
			t.Fatalf("%s: no code action for %v", name, ds)
		}
		if got := get(acts, 0, "title"); !strings.Contains(got.(string), title) {
			t.Errorf("%s: title %q, want %q", name, got, title)
		}
		out := applyEdits(t, text, get(acts, 0, "edit", "changes", uri))
		if out != want {
			t.Errorf("%s: after the fix:\n%s\nwant:\n%s", name, out, want)
		}
	}
	fix("leak.tgn", "fn main() {\n  let a = arr_new(3, 0);\n  println(a[0]);\n}\n",
		"fn main() {\n  let a = arr_new(3, 0);\n  println(a[0]);\n  free(a);\n}\n", "free(a)")
	fix("leak1.tgn", "fn main() { let a = arr_new(3, 0); println(a[0]); }\n",
		"fn main() { let a = arr_new(3, 0); println(a[0]); free(a); }\n", "free(a)")
	fix("unknown.tgn", "fn main() {\n  let count = 1;\n  println(coutn);\n}\n",
		"fn main() {\n  let count = 1;\n  println(count);\n}\n", "Change 'coutn' to 'count'")
	fix("bounds.tgn", "fn sum(a: &arr(int, n)) -> int {\n  var i = 0;\n  var s = 0;\n  while i < n {\n    s = s + a[i + 1];\n    i = i + 1;\n  }\n  s\n}\nfn main() {}\n",
		"fn sum(a: &arr(int, n)) -> int {\n  var i = 0;\n  var s = 0;\n  while i < n invariant true {\n    s = s + a[i + 1];\n    i = i + 1;\n  }\n  s\n}\nfn main() {}\n", "invariant skeleton")
	fix("copy.tgn", "fn max2[T: Ord](a: T, b: T) -> T = if b < a { a } else { b }\nfn main() {}\n",
		"fn max2[T: Ord + Copy](a: T, b: T) -> T = if b < a { a } else { b }\nfn main() {}\n", "'+ Copy'")
	fix("copy2.tgn", "fn has[K: Eq, T: Eq + Show](a: &arr(T, n), x: T) -> bool = n > 0 && a[0] == x\nfn main() {}\n",
		"fn has[K: Eq, T: Eq + Show + Copy](a: &arr(T, n), x: T) -> bool = n > 0 && a[0] == x\nfn main() {}\n", "'+ Copy'")
	// no action when the block ends in a result expression
	uri := pathToURI(filepath.Join(dir, "tail.tgn"))
	c.open(uri, "fn f() -> int { let a = arr_new(3, 0); 1 }\nfn main() {}\n")
	ds := c.diagnostics(uri)
	res := c.call("textDocument/codeAction", map[string]any{"textDocument": map[string]any{"uri": uri},
		"range": map[string]any{"start": pos(0, 0), "end": pos(0, 0)}, "context": map[string]any{"diagnostics": ds}})
	if acts, _ := res.([]any); len(acts) != 0 {
		t.Errorf("an action for a block with a result: %v", acts)
	}
}
