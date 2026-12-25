package lsp

import (
	"bufio"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/diag"
)

// TestMain turns the overflow warnings off: most tests expect no
// diagnostics at all from ordinary arithmetic.
func TestMain(m *testing.M) {
	check.NoCheckOverflow = true
	os.Exit(m.Run())
}

type client struct {
	t      *testing.T
	w      io.Writer
	msgs   chan map[string]any
	nextID int
	notes  []map[string]any // notifications seen while waiting for replies
}

func startServer(t *testing.T) (*client, chan int) {
	cin, sout := io.Pipe()
	sin, cout := io.Pipe()
	s := NewServer(sin, sout, io.Discard)
	s.Debounce = 10 * time.Millisecond
	code := make(chan int, 1)
	stopped := make(chan struct{})
	go func() { defer close(stopped); code <- s.Serve(); sout.Close() }()
	t.Cleanup(func() { cout.Close(); cin.Close(); <-stopped })
	c := &client{t: t, w: cout, msgs: make(chan map[string]any, 100)}
	go func() {
		r := bufio.NewReader(cin)
		for {
			body, err := readMessage(r)
			if err != nil {
				close(c.msgs)
				return
			}
			var m map[string]any
			if err := json.Unmarshal(body, &m); err != nil {
				t.Errorf("server sent bad JSON: %v", err)
			}
			c.msgs <- m
		}
	}()
	return c, code
}

func (c *client) send(m map[string]any) {
	m["jsonrpc"] = "2.0"
	body, _ := json.Marshal(m)
	fmt.Fprintf(c.w, "Content-Length: %d\r\n\r\n%s", len(body), body)
}

func (c *client) notify(method string, params any) {
	c.send(map[string]any{"method": method, "params": params})
}

func (c *client) next() map[string]any {
	select {
	case m, ok := <-c.msgs:
		if !ok {
			c.t.Fatal("server closed the connection")
		}
		return m
	case <-time.After(60 * time.Second):
		c.t.Fatal("timed out waiting for the server")
	}
	return nil
}

func (c *client) call(method string, params any) any {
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
			c.t.Fatalf("%s failed: %v", method, e)
		}
		return m["result"]
	}
}

// diagnostics waits for diagnostics of uri.
func (c *client) diagnostics(uri string) []any {
	for i, m := range c.notes {
		if p := m["params"].(map[string]any); m["method"] == "textDocument/publishDiagnostics" && p["uri"] == uri {
			c.notes = append(c.notes[:i], c.notes[i+1:]...)
			return p["diagnostics"].([]any)
		}
	}
	for {
		m := c.next()
		if m["method"] == "textDocument/publishDiagnostics" {
			if p := m["params"].(map[string]any); p["uri"] == uri {
				return p["diagnostics"].([]any)
			}
		}
	}
}

// diagnosticsAt waits for the diagnostics of a given document version.
func (c *client) diagnosticsAt(uri string, version int) []any {
	pending := c.notes
	c.notes = nil
	for {
		var m map[string]any
		if len(pending) > 0 {
			m, pending = pending[0], pending[1:]
		} else {
			m = c.next()
		}
		if m["method"] != "textDocument/publishDiagnostics" {
			continue
		}
		if p := m["params"].(map[string]any); p["uri"] == uri && p["version"] == float64(version) {
			c.notes = append(c.notes, pending...)
			return p["diagnostics"].([]any)
		}
	}
}

func pos(line, char int) map[string]any { return map[string]any{"line": line, "character": char} }

func get(v any, path ...any) any {
	for _, k := range path {
		switch k := k.(type) {
		case string:
			v = v.(map[string]any)[k]
		case int:
			v = v.([]any)[k]
		}
	}
	return v
}

const proofFixture = "// helpers\npub fn first(a: &arr(int, n)) -> int { a[0] }\n"

func TestServer(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil && os.Getenv("TYGIN_SMT") == "" {
		t.Skip("z3 not found")
	}
	dir := t.TempDir()
	lib := proofFixture
	if err := os.WriteFile(filepath.Join(dir, "lib.tgn"), []byte(lib), 0o644); err != nil {
		t.Fatal(err)
	}
	c, code := startServer(t)
	res := c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	if get(res, "capabilities", "documentFormattingProvider") != true || get(res, "capabilities", "hoverProvider") != true {
		t.Fatalf("capabilities: %v", res)
	}
	c.notify("initialized", map[string]any{})

	// A program with a proof error, written untidily.
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	text := "fn get(a: &arr(int,n), i:int)->int { a[i] }\n" +
		"fn main() { let a = arr_new(3, 0); println(get(a, 5)); free(a); }\n"
	c.notify("textDocument/didOpen", map[string]any{"textDocument": map[string]any{
		"uri": uri, "languageId": "tygin", "version": 1, "text": text,
	}})
	ds := c.diagnostics(uri)
	if len(ds) != 1 {
		t.Fatalf("want 1 diagnostic, got %v", ds)
	}
	if msg := get(ds, 0, "message").(string); !strings.Contains(msg, "out of bounds") || !strings.Contains(msg, "counterexample") {
		t.Errorf("diagnostic message: %q", msg)
	}
	if l := get(ds, 0, "range", "start", "line"); l != float64(0) {
		t.Errorf("diagnostic on line %v, want 0", l)
	}

	// Formatting returns one edit with the canonical text.
	edits := c.call("textDocument/formatting", map[string]any{
		"textDocument": map[string]any{"uri": uri}, "options": map[string]any{"tabSize": 2, "insertSpaces": true},
	})
	newText, _ := get(edits, 0, "newText").(string)
	if !strings.HasPrefix(newText, "fn get(a: &arr(int, n), i: int) -> int { a[i] }\nfn main() {\n  let a = arr_new(3, 0);\n") {
		t.Errorf("formatting: %q", newText)
	}

	// Hover and definition on the call of get in main.
	hover := c.call("textDocument/hover", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(1, 44)})
	if v, _ := get(hover, "contents", "value").(string); !strings.Contains(v, "fn get(a: &arr(int, n), i: int) -> int") {
		t.Errorf("hover: %v", hover)
	}
	hover = c.call("textDocument/hover", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(0, 8)})
	if v, _ := get(hover, "contents", "value").(string); !strings.Contains(v, "a: &arr(int, n)") {
		t.Errorf("hover on a parameter: %v", hover)
	}
	// Hover on a local shows the type the checker inferred, even though
	// another declaration of the file has an error.
	hover = c.call("textDocument/hover", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(1, 16)})
	if v, _ := get(hover, "contents", "value").(string); !strings.Contains(v, "a: arr(int, 3)") {
		t.Errorf("hover on a local: %v", hover)
	}
	def := c.call("textDocument/definition", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(1, 44)})
	if get(def, "uri") != uri || get(def, "range", "start", "line") != float64(0) || get(def, "range", "start", "character") != float64(3) {
		t.Errorf("definition: %v", def)
	}

	// Fix the error: the diagnostics clear. Then import a library with an
	// error of its own: it is reported on the import line.
	fixed := "import \"lib\"\n\nfn main() {\n  let a = arr_new(3, 0);\n  println(first(a));\n  free(a);\n}\n"
	for v, txt := range []string{"fn main() { println(1) }\n", fixed} {
		c.notify("textDocument/didChange", map[string]any{
			"textDocument":   map[string]any{"uri": uri, "version": v + 2},
			"contentChanges": []any{map[string]any{"text": txt}},
		})
	}
	ds = c.diagnosticsAt(uri, 3)
	if len(ds) != 1 {
		t.Fatalf("want 1 diagnostic for the import, got %v", ds)
	}
	if msg := get(ds, 0, "message").(string); !strings.HasPrefix(msg, "in lib.tgn:2:") {
		t.Errorf("imported error message: %q", msg)
	}
	if get(ds, 0, "range", "start", "line") != float64(0) {
		t.Errorf("imported error not on the import line: %v", ds[0])
	}
	if u := get(ds, 0, "relatedInformation", 0, "location", "uri"); u != pathToURI(filepath.Join(dir, "lib.tgn")) {
		t.Errorf("related location: %v", u)
	}
	def = c.call("textDocument/definition", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(4, 11)})
	if get(def, "uri") != pathToURI(filepath.Join(dir, "lib.tgn")) || get(def, "range", "start", "line") != float64(1) {
		t.Errorf("definition in another file: %v", def)
	}

	c.notify("textDocument/didClose", map[string]any{"textDocument": map[string]any{"uri": uri}})
	if ds := c.diagnostics(uri); len(ds) != 0 {
		t.Errorf("diagnostics after close: %v", ds)
	}
	if r := c.call("shutdown", nil); r != nil {
		t.Errorf("shutdown result: %v", r)
	}
	c.notify("exit", nil)
	select {
	case n := <-code:
		if n != 0 {
			t.Errorf("exit code %d", n)
		}
	case <-time.After(10 * time.Second):
		t.Fatal("server did not exit")
	}
}

// Extern fns and types: no diagnostics, hover on a handle local and on
// an extern type and fn, formatting.
func TestServerExtern(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil && os.Getenv("TYGIN_SMT") == "" {
		t.Skip("z3 not found")
	}
	dir := t.TempDir()
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.notify("initialized", map[string]any{})
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	text := "link \"m\"\nextern type session drop \"session_close\"\n" +
		"extern fn session_open(port: int) -> session requires port > 0 = \"c_open\"\n" +
		"fn main() { let c = session_open(80); free(c); }\n" +
		"extern fn c_fill(buf: &arr(u8, n)) writes buf\n"
	c.notify("textDocument/didOpen", map[string]any{"textDocument": map[string]any{
		"uri": uri, "languageId": "tygin", "version": 1, "text": text,
	}})
	if ds := c.diagnostics(uri); len(ds) != 0 {
		t.Fatalf("want no diagnostics, got %v", ds)
	}
	for _, h := range []struct {
		line, char int
		want       string
	}{
		{3, 16, "c: session"},
		{3, 21, "extern fn session_open(port: int) -> session requires port > 0"},
		{4, 11, "extern fn c_fill(buf: &arr(u8, n)) writes buf"},
		{2, 38, "extern type session drop \"session_close\""},
	} {
		hover := c.call("textDocument/hover", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(h.line, h.char)})
		if v, _ := get(hover, "contents", "value").(string); !strings.Contains(v, h.want) {
			t.Errorf("hover at %d:%d: %v, want %q", h.line, h.char, hover, h.want)
		}
	}
	edits := c.call("textDocument/formatting", map[string]any{
		"textDocument": map[string]any{"uri": uri}, "options": map[string]any{"tabSize": 2, "insertSpaces": true},
	})
	if newText, _ := get(edits, 0, "newText").(string); !strings.Contains(newText, "fn main() {\n  let c = session_open(80);\n") {
		t.Errorf("formatting: %q", newText)
	}
}

// An overflow that cannot be ruled out is an Error (severity 1) in the
// default mode, and a Warning (severity 2) in a file that says
// 'overflow warn'.
func TestServerOverflowWarning(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil && os.Getenv("TYGIN_SMT") == "" {
		t.Skip("z3 not found")
	}
	check.NoCheckOverflow = false
	defer func() { check.NoCheckOverflow = true }()
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.notify("initialized", map[string]any{})
	uri := pathToURI(filepath.Join(t.TempDir(), "main.tgn"))
	c.notify("textDocument/didOpen", map[string]any{"textDocument": map[string]any{
		"uri": uri, "languageId": "tygin", "version": 1,
		"text": "fn sq(x: int) -> int = x * x\nfn main() { println(sq(2)); }\n",
	}})
	ds := c.diagnostics(uri)
	if len(ds) != 1 || get(ds[0], "severity") != float64(1) {
		t.Fatalf("want one error, got %v", ds)
	}
	c.notify("textDocument/didChange", map[string]any{
		"textDocument":   map[string]any{"uri": uri, "version": 2},
		"contentChanges": []any{map[string]any{"text": "overflow warn\nfn sq(x: int) -> int = x * x\nfn main() { println(sq(2)); }\n"}},
	})
	ds = c.diagnosticsAt(uri, 2)
	if len(ds) != 1 || get(ds[0], "severity") != float64(2) {
		t.Fatalf("want one warning, got %v", ds)
	}
	// A contract that can never hold is a warning too.
	c.notify("textDocument/didChange", map[string]any{
		"textDocument":   map[string]any{"uri": uri, "version": 3},
		"contentChanges": []any{map[string]any{"text": "fn f(x: int) -> int\n  requires x > 0 && x < 0 = 7\nfn main() { println(2); }\n"}},
	})
	ds = c.diagnosticsAt(uri, 3)
	if len(ds) != 1 || get(ds[0], "severity") != float64(2) || get(ds[0], "range", "start", "line") != float64(1) {
		t.Fatalf("want one warning at the clause, got %v", ds)
	}
}

// Function values: hover shows a local's and a parameter's function type.
func TestServerFnValues(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil && os.Getenv("TYGIN_SMT") == "" {
		t.Skip("z3 not found")
	}
	dir := t.TempDir()
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.notify("initialized", map[string]any{})
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	text := "fn inc(x: int) -> (r: int) ensures r > x = x + 1\n" +
		"fn up(f: fn(x: int) -> (r: int) ensures r > x) -> int = f(1)\n" +
		"fn main() { let g = inc; println(g(2) + up(inc)); }\n"
	c.notify("textDocument/didOpen", map[string]any{"textDocument": map[string]any{
		"uri": uri, "languageId": "tygin", "version": 1, "text": text,
	}})
	if ds := c.diagnostics(uri); len(ds) != 0 {
		t.Fatalf("want no diagnostics, got %v", ds)
	}
	for _, h := range []struct {
		line, char int
		want       string
	}{
		{2, 16, "g: fn(int) -> int"},
		{1, 6, "f: fn(x: int) -> (r: int) ensures r > x"},
	} {
		hover := c.call("textDocument/hover", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(h.line, h.char)})
		if v, _ := get(hover, "contents", "value").(string); !strings.Contains(v, h.want) {
			t.Errorf("hover at %d:%d: %v, want %q", h.line, h.char, hover, h.want)
		}
	}
}

// Closures: hover shows a closure's type, its parameter's type from the
// expected function type, and a captured local inside the body.
func TestServerClosures(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil && os.Getenv("TYGIN_SMT") == "" {
		t.Skip("z3 not found")
	}
	dir := t.TempDir()
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.notify("initialized", map[string]any{})
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	text := "fn up(f: fn(x: int) -> (r: int) ensures r > x) -> int = f(1)\n" +
		"fn main() {\n" +
		"  let k = 3;\n" +
		"  let add = |x: int| x + k;\n" +
		"  println(add(1) + up(|y| y + k));\n" +
		"}\n"
	c.notify("textDocument/didOpen", map[string]any{"textDocument": map[string]any{
		"uri": uri, "languageId": "tygin", "version": 1, "text": text,
	}})
	if ds := c.diagnostics(uri); len(ds) != 0 {
		t.Fatalf("want no diagnostics, got %v", ds)
	}
	for _, h := range []struct {
		line, char int
		want       string
	}{
		{3, 6, "add: fn(int) -> int"},
		{3, 13, "x: int"},
		{3, 25, "known here: `k == 3`"},
		{4, 23, "y: int"},
	} {
		hover := c.call("textDocument/hover", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(h.line, h.char)})
		if v, _ := get(hover, "contents", "value").(string); !strings.Contains(v, h.want) {
			t.Errorf("hover at %d:%d: %v, want %q", h.line, h.char, hover, h.want)
		}
	}
	// A captured local's definition is its 'let' in the function around.
	def := c.call("textDocument/definition", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(3, 25)})
	if get(def, "range", "start", "line") != float64(2) || get(def, "range", "start", "character") != float64(6) {
		t.Errorf("definition of a captured local: %v", def)
	}
}

// Traits: hover on a trait, its method at a call, an impl method's
// parameter; definition of a method goes to the trait; completion
// offers the trait and its method, not the impl's copy.
func TestServerTraits(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil && os.Getenv("TYGIN_SMT") == "" {
		t.Skip("z3 not found")
	}
	dir := t.TempDir()
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.notify("initialized", map[string]any{})
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	text := "impl Hash for int { fn hash(x: &int) -> int = x + 1 }\n" +
		"trait Hash { fn hash(x: &Self) -> int }\n" +
		"fn twice[T: Hash](x: &T) -> int = hash(x) + hash(x)\n" +
		"fn main() { println(twice(3)); }\n"
	c.notify("textDocument/didOpen", map[string]any{"textDocument": map[string]any{
		"uri": uri, "languageId": "tygin", "version": 1, "text": text,
	}})
	if ds := c.diagnostics(uri); len(ds) != 0 {
		t.Fatalf("want no diagnostics, got %v", ds)
	}
	for _, h := range []struct {
		line, char int
		want       string
	}{
		{0, 6, "trait Hash {\n  fn hash(x: &Self) -> int\n}"},
		{2, 35, "trait Hash {\n  fn hash(x: &Self) -> int\n}"},
		{0, 28, "x: int"},
	} {
		hover := c.call("textDocument/hover", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(h.line, h.char)})
		if v, _ := get(hover, "contents", "value").(string); !strings.Contains(v, h.want) {
			t.Errorf("hover at %d:%d: %v, want %q", h.line, h.char, hover, h.want)
		}
	}
	def := c.call("textDocument/definition", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(2, 35)})
	if line, _ := get(def, "range", "start", "line").(float64); line != 1 {
		t.Errorf("definition of hash: %v, want line 1", def)
	}
	got := items(c.call("textDocument/completion", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(3, 12)}))
	if got["Hash"] == "" || !strings.Contains(got["hash"], "fn hash(x: &Self) -> int") {
		t.Errorf("completion: %v", got)
	}
}

func TestFraming(t *testing.T) {
	r := bufio.NewReader(strings.NewReader("Content-Length: 2\r\nContent-Type: x\r\n\r\n{}Content-Length: 3\r\n\r\n[1]"))
	for _, want := range []string{"{}", "[1]"} {
		b, err := readMessage(r)
		if err != nil || string(b) != want {
			t.Fatalf("got %q, %v; want %q", b, err, want)
		}
	}
	if _, err := readMessage(r); err != io.EOF {
		t.Errorf("at end: %v", err)
	}
}

func TestPositions(t *testing.T) {
	// 'é' is 2 bytes and 1 UTF-16 unit; '𝄞' is 4 bytes and 2 units.
	text := "let s = \"é𝄞\"; foo\n"
	if r := wordRange(text, diagPos(1, 19)); r.Start.Character != 15 || r.End.Character != 18 {
		t.Errorf("wordRange: %+v", r)
	}
	if w, p := wordAt(text, lspPos{0, 16}); w != "foo" || p.Col != 19 {
		t.Errorf("wordAt: %q %v", w, p)
	}
}

func diagPos(line, col int) diag.Pos { return diag.Pos{Line: line, Col: col} }

// A named result shadowed by a 'var' of the same name: hover in the body
// (also in an invariant, which the checker records no use for) shows the
// local, in the 'ensures' the result; a text parameter's contents are
// shown by the parameter's name.
func TestServerShadowedResult(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil && os.Getenv("TYGIN_SMT") == "" {
		t.Skip("z3 not found")
	}
	dir := t.TempDir()
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.notify("initialized", map[string]any{})
	uri := pathToURI(filepath.Join(dir, "main.tgn"))
	loop := "  while r < n && byte_at(t, r) != 32 invariant 0 <= r && r <= n decreases n - r {\n"
	text := "fn first(t: &text(n)) -> (r: int) ensures r >= 0 {\n" +
		"  var r = 0;\n" +
		loop +
		"    r = r + 1;\n" +
		"  }\n" +
		"  r\n" +
		"}\n" +
		"fn main() {\n}\n"
	c.notify("textDocument/didOpen", map[string]any{"textDocument": map[string]any{
		"uri": uri, "languageId": "tygin", "version": 1, "text": text,
	}})
	if ds := c.diagnostics(uri); len(ds) != 0 {
		t.Fatalf("want no diagnostics, got %v", ds)
	}
	inv := strings.Index(loop, "0 <= r") + 5
	for _, h := range []struct {
		line, char int
		want, not  string
	}{
		{0, 43, "result r: int", "int(0)"},
		{2, inv, "r: int(0)", "result"},
		{5, 2, "t[r]", "text["},
	} {
		hover := c.call("textDocument/hover", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos(h.line, h.char)})
		v, _ := get(hover, "contents", "value").(string)
		if !strings.Contains(v, h.want) || strings.Contains(v, h.not) {
			t.Errorf("hover at %d:%d: %q, want %q and no %q", h.line, h.char, v, h.want, h.not)
		}
	}
}

func TestExitDuringProof(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the solver is a shell script")
	}
	dir := t.TempDir()
	marker := filepath.Join(dir, "started")
	path := filepath.Join(dir, "solver")
	t.Setenv("TYGIN_SMT", path)
	t.Setenv("TYGIN_CACHE", "off")
	t.Setenv("STARTED", marker)
	if err := os.WriteFile(path, []byte("#!/bin/sh\necho $$ > \"$STARTED\"\nexec sleep 10\n"), 0755); err != nil {
		t.Fatal(err)
	}
	c, code := startServer(t)
	c.open(pathToURI(filepath.Join(dir, "lib.tgn")), proofFixture)
	for start := time.Now(); ; {
		if b, err := os.ReadFile(marker); err == nil && len(b) > 0 {
			break
		}
		if time.Since(start) > 3*time.Second {
			t.Fatal("no solver started")
		}
		time.Sleep(10 * time.Millisecond)
	}
	c.notify("exit", nil)
	select {
	case <-code:
		b, err := os.ReadFile(marker)
		if err != nil {
			t.Fatal(err)
		}
		var pid int
		if _, err := fmt.Sscan(string(b), &pid); err != nil {
			t.Fatal(err)
		}
		if running(pid) {
			t.Fatalf("solver %d still running after exit", pid)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("shutdown did not interrupt the solver")
	}
}

// An unknown name gets the import hint in the diagnostic's message.
func TestServerImportHint(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil && os.Getenv("TYGIN_SMT") == "" {
		t.Skip("z3 not found")
	}
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.notify("initialized", map[string]any{})
	uri := pathToURI(filepath.Join(t.TempDir(), "main.tgn"))
	c.notify("textDocument/didOpen", map[string]any{"textDocument": map[string]any{
		"uri": uri, "languageId": "tygin", "version": 1,
		"text": "fn main() { let v = vec_new(0); free(v); }\n",
	}})
	ds := c.diagnostics(uri)
	if len(ds) == 0 || !strings.Contains(get(ds[0], "message").(string), `'vec_new' is in std/vec: add import "std/vec"`) {
		t.Fatalf("got %v", ds)
	}
}

// Hover on a borrowed local shows what it borrows, like a parameter.
func TestServerBorrowedLocal(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil && os.Getenv("TYGIN_SMT") == "" {
		t.Skip("z3 not found")
	}
	c, _ := startServer(t)
	c.call("initialize", map[string]any{"capabilities": map[string]any{}})
	c.notify("initialized", map[string]any{})
	uri := pathToURI(filepath.Join(t.TempDir(), "main.tgn"))
	text := "fn f(a: &arr(int, n), i: int, j: int) requires 0 <= i && i < j && j <= n {\n" +
		"  let part = &a[i..j];\n" +
		"  println(part[0]);\n" +
		"}\n" +
		"fn main() {}\n"
	c.notify("textDocument/didOpen", map[string]any{"textDocument": map[string]any{
		"uri": uri, "languageId": "tygin", "version": 1, "text": text,
	}})
	if ds := c.diagnostics(uri); len(ds) != 0 {
		t.Fatalf("diagnostics: %v", ds)
	}
	for _, p := range []map[string]any{pos(1, 7), pos(2, 11)} {
		hover := c.call("textDocument/hover", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": p})
		if v, _ := get(hover, "contents", "value").(string); !strings.Contains(v, "part: &arr(int, j - i)") {
			t.Errorf("hover at %v: %v", p, hover)
		}
	}
}
