// Package lsp is a Language Server Protocol server for Tygin, spoken
// over stdio with JSON-RPC 2.0 and Content-Length framing.
//
// It supports incremental document sync, diagnostics from the parser,
// loader and checker (published after each change, debounced, one check
// at a time), formatting, hover (the inferred index type of locals from
// the last check, else the declaration of a name), go-to-definition for
// functions, types, enums, variants and parameters, completion,
// references, rename (with prepareRename), document and workspace
// symbols and quick-fix code actions (refs.go, navigate.go, symbols.go,
// actions.go).
package lsp

import (
	"bufio"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/url"
	"os"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode/utf16"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Run serves LSP on in/out until 'exit' and returns the exit code.
func Run(in io.Reader, out io.Writer, logw io.Writer) int {
	return NewServer(in, out, logw).Serve()
}

// Server is one language server session.
type Server struct {
	// Debounce is how long the server waits after an edit before it
	// checks, so a burst of edits costs one check.
	Debounce time.Duration

	in   *bufio.Reader
	out  io.Writer
	logw io.Writer
	wmu  sync.Mutex // guards out

	mu    sync.Mutex // guards docs and dirty
	docs  map[string]*document
	dirty map[string]bool
	wake  chan struct{}

	solver    *static.Solver
	solverErr error
	shutdown  bool
}

type document struct {
	uri     string
	path    string
	text    string
	version int
	last    *load.Result // last program that loaded, for hover/definition
	info    *check.Info  // types of locals from the last check of this text or an earlier one
}

// NewServer makes a server; call Serve to run it.
func NewServer(in io.Reader, out io.Writer, logw io.Writer) *Server {
	if logw == nil {
		logw = io.Discard
	}
	return &Server{
		Debounce: 250 * time.Millisecond,
		in:       bufio.NewReader(in),
		out:      out,
		logw:     logw,
		docs:     map[string]*document{},
		dirty:    map[string]bool{},
		wake:     make(chan struct{}, 1),
	}
}

// ---- JSON-RPC ----

type request struct {
	ID     json.RawMessage `json:"id,omitempty"`
	Method string          `json:"method"`
	Params json.RawMessage `json:"params,omitempty"`
}

type rpcError struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
}

func readMessage(r *bufio.Reader) ([]byte, error) {
	length := -1
	for {
		line, err := r.ReadString('\n')
		if err != nil {
			return nil, err
		}
		line = strings.TrimRight(line, "\r\n")
		if line == "" {
			break
		}
		if k, v, ok := strings.Cut(line, ":"); ok && strings.EqualFold(strings.TrimSpace(k), "Content-Length") {
			n, err := strconv.Atoi(strings.TrimSpace(v))
			if err != nil {
				return nil, fmt.Errorf("bad Content-Length %q", v)
			}
			length = n
		}
	}
	if length < 0 {
		return nil, fmt.Errorf("message without Content-Length")
	}
	body := make([]byte, length)
	if _, err := io.ReadFull(r, body); err != nil {
		return nil, err
	}
	return body, nil
}

func (s *Server) send(msg map[string]any) {
	msg["jsonrpc"] = "2.0"
	body, err := json.Marshal(msg)
	if err != nil {
		fmt.Fprintln(s.logw, "tygin lsp: marshal:", err)
		return
	}
	s.wmu.Lock()
	defer s.wmu.Unlock()
	fmt.Fprintf(s.out, "Content-Length: %d\r\n\r\n", len(body))
	s.out.Write(body)
}

func (s *Server) reply(id json.RawMessage, result any) {
	s.send(map[string]any{"id": id, "result": result})
}

func (s *Server) replyErr(id json.RawMessage, code int, msg string) {
	s.send(map[string]any{"id": id, "error": rpcError{code, msg}})
}

func (s *Server) notify(method string, params any) {
	s.send(map[string]any{"method": method, "params": params})
}

// Serve reads and handles messages until 'exit' or end of input.
func (s *Server) Serve() int {
	ctx, cancel := context.WithCancel(context.Background())
	var wg sync.WaitGroup
	wg.Add(1)
	go func() { defer wg.Done(); s.worker(ctx) }()
	defer func() {
		cancel()
		wg.Wait()
		if s.solver != nil {
			s.solver.Close()
		}
	}()
	for {
		body, err := readMessage(s.in)
		if err != nil {
			if err != io.EOF {
				fmt.Fprintln(s.logw, "tygin lsp:", err)
			}
			return 1
		}
		var req request
		if err := json.Unmarshal(body, &req); err != nil {
			fmt.Fprintln(s.logw, "tygin lsp: bad message:", err)
			continue
		}
		if req.Method == "exit" {
			if s.shutdown {
				return 0
			}
			return 1
		}
		s.handle(req)
	}
}

func (s *Server) handle(req request) {
	isCall := len(req.ID) > 0 && string(req.ID) != "null"
	defer func() {
		if r := recover(); r != nil {
			fmt.Fprintf(s.logw, "tygin lsp: panic in %s: %v\n%s", req.Method, r, debug.Stack())
			if isCall {
				s.replyErr(req.ID, -32603, fmt.Sprint("internal error: ", r))
			}
		}
	}()
	switch req.Method {
	case "initialize":
		s.reply(req.ID, map[string]any{
			"capabilities": map[string]any{
				"textDocumentSync":           map[string]any{"openClose": true, "change": 2, "save": true},
				"completionProvider":         map[string]any{"triggerCharacters": []string{"."}},
				"hoverProvider":              true,
				"definitionProvider":         true,
				"documentFormattingProvider": true,
				"referencesProvider":         true,
				"renameProvider":             map[string]any{"prepareProvider": true},
				"documentSymbolProvider":     true,
				"workspaceSymbolProvider":    true,
				"codeActionProvider":         map[string]any{"codeActionKinds": []string{"quickfix"}},
			},
			"serverInfo": map[string]any{"name": "tygin"},
		})
	case "initialized", "$/cancelRequest", "$/setTrace", "workspace/didChangeConfiguration":
	case "shutdown":
		s.shutdown = true
		s.reply(req.ID, nil)
	case "textDocument/didOpen":
		var p struct {
			TextDocument struct {
				URI     string `json:"uri"`
				Text    string `json:"text"`
				Version int    `json:"version"`
			} `json:"textDocument"`
		}
		if json.Unmarshal(req.Params, &p) == nil {
			s.update(p.TextDocument.URI, p.TextDocument.Text, p.TextDocument.Version)
		}
	case "textDocument/didChange":
		var p struct {
			TextDocument struct {
				URI     string `json:"uri"`
				Version int    `json:"version"`
			} `json:"textDocument"`
			ContentChanges []change `json:"contentChanges"`
		}
		if json.Unmarshal(req.Params, &p) == nil && len(p.ContentChanges) > 0 {
			s.edit(p.TextDocument.URI, p.ContentChanges, p.TextDocument.Version)
		}
	case "textDocument/didSave":
		var p struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if json.Unmarshal(req.Params, &p) == nil {
			s.schedule(p.TextDocument.URI)
		}
	case "textDocument/didClose":
		var p struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if json.Unmarshal(req.Params, &p) == nil {
			s.mu.Lock()
			delete(s.docs, p.TextDocument.URI)
			delete(s.dirty, p.TextDocument.URI)
			s.mu.Unlock()
			s.notify("textDocument/publishDiagnostics", map[string]any{
				"uri": p.TextDocument.URI, "diagnostics": []any{},
			})
		}
	case "textDocument/formatting":
		s.formatting(req)
	case "textDocument/hover":
		s.hover(req)
	case "textDocument/definition":
		s.definition(req)
	case "textDocument/completion":
		s.completion(req)
	case "textDocument/references":
		s.references(req)
	case "textDocument/prepareRename":
		s.prepareRename(req)
	case "textDocument/rename":
		s.rename(req)
	case "textDocument/documentSymbol":
		s.documentSymbol(req)
	case "workspace/symbol":
		s.workspaceSymbol(req)
	case "textDocument/codeAction":
		s.codeAction(req)
	default:
		if isCall {
			s.replyErr(req.ID, -32601, "method not supported: "+req.Method)
		}
	}
}

func (s *Server) update(uri, text string, version int) {
	s.mu.Lock()
	d := s.docs[uri]
	if d == nil {
		d = &document{uri: uri, path: uriToPath(uri)}
		s.docs[uri] = d
	}
	d.text, d.version = text, version
	s.mu.Unlock()
	s.schedule(uri)
}

func (s *Server) schedule(uri string) {
	s.mu.Lock()
	s.dirty[uri] = true
	s.mu.Unlock()
	select {
	case s.wake <- struct{}{}:
	default:
	}
}

// worker checks dirty documents one at a time, after a quiet period.
func (s *Server) worker(ctx context.Context) {
	for {
		select {
		case <-ctx.Done():
			return
		case <-s.wake:
		}
		select {
		case <-ctx.Done():
			return
		case <-time.After(s.Debounce):
		}
		for {
			s.mu.Lock()
			var uri string
			for u := range s.dirty {
				uri = u
				break
			}
			if uri == "" {
				s.mu.Unlock()
				break
			}
			delete(s.dirty, uri)
			d := s.docs[uri]
			var snap document
			if d != nil {
				snap = *d
			}
			s.mu.Unlock()
			if d == nil {
				continue
			}
			if ctx.Err() != nil {
				return
			}
			diags, res, info := s.diagnose(ctx, &snap)
			if ctx.Err() != nil {
				return
			}
			s.mu.Lock()
			stale := s.dirty[uri] || s.docs[uri] != d || d.text != snap.text
			if res != nil && res.Prog != nil && d.text == snap.text {
				d.last = res
			}
			if info != nil {
				d.info = info // kept while the text changes: hover checks names
			}
			s.mu.Unlock()
			if !stale {
				s.notify("textDocument/publishDiagnostics", map[string]any{
					"uri": uri, "version": snap.version, "diagnostics": diags,
				})
			}
		}
	}
}

// readFile prefers the text of open documents over the disk.
func (s *Server) readFile(path string) ([]byte, error) {
	abs, _ := filepath.Abs(path)
	s.mu.Lock()
	for _, d := range s.docs {
		if da, _ := filepath.Abs(d.path); da == abs {
			t := d.text
			s.mu.Unlock()
			return []byte(t), nil
		}
	}
	s.mu.Unlock()
	return os.ReadFile(path)
}

// ---- diagnostics ----

type lspPos struct {
	Line      int `json:"line"`
	Character int `json:"character"`
}

type lspRange struct {
	Start lspPos `json:"start"`
	End   lspPos `json:"end"`
}

type location struct {
	URI   string   `json:"uri"`
	Range lspRange `json:"range"`
}

type related struct {
	Location location `json:"location"`
	Message  string   `json:"message"`
}

type diagnostic struct {
	Range    lspRange  `json:"range"`
	Severity int       `json:"severity"`
	Source   string    `json:"source"`
	Message  string    `json:"message"`
	Related  []related `json:"relatedInformation,omitempty"`
}

func (s *Server) diagnose(ctx context.Context, d *document) (out []diagnostic, res *load.Result, info *check.Info) {
	out = []diagnostic{}
	defer func() {
		if r := recover(); r != nil {
			fmt.Fprintf(s.logw, "tygin lsp: checker panic: %v\n%s", r, debug.Stack())
			out = append(out, diagnostic{Range: lspRange{}, Severity: 1, Source: "tygin",
				Message: fmt.Sprintf("internal checker error: %v", r)})
		}
	}()
	res, lerr := load.LoadSource(d.path, d.text, load.Options{ReadFile: s.readFile})
	if lerr != nil {
		return append(out, s.toDiag(d, res, lerr)), res, nil
	}
	if s.solver == nil && s.solverErr == nil {
		s.solver, s.solverErr = static.NewSolverContext(ctx)
		if s.solver != nil {
			s.solver.RetryFailures = true
		}
	}
	if s.solverErr != nil {
		return append(out, diagnostic{Severity: 2, Source: "tygin",
			Message: "not verified: " + s.solverErr.Error()}), res, nil
	}
	library := !hasMain(res.Root.Prog)
	errs, info := check.CheckWithInfo(res.Prog, s.solver)
	if library {
		errs = append(errs, res.Interface...)
	}
	for _, e := range errs {
		if library && strings.Contains(e.Msg, "program has no 'fn main()'") {
			continue // a library file: checked through its importers
		}
		out = append(out, s.toDiag(d, res, e))
	}
	for _, e := range info.Warnings { // overflow warnings, impossible contracts: shown, but not failures
		out = append(out, s.toDiag(d, res, e))
	}
	return out, res, info
}

func hasMain(p *syntax.Program) bool {
	for _, d := range p.Decls {
		if d.Name == "main" {
			return true
		}
	}
	return false
}

// severity is the LSP DiagnosticSeverity: 1 Error, 2 Warning.
func severity(e *diag.Error) int {
	if e.Warning {
		return 2
	}
	return 1
}

func message(e *diag.Error) string {
	msg := e.Msg
	for _, n := range e.AllNotes() {
		msg += "\n" + n
	}
	return msg
}

// toDiag places e in document d. An error in an imported file is shown
// on the import that brought the file in, with a link to the real place.
func (s *Server) toDiag(d *document, res *load.Result, e *diag.Error) diagnostic {
	e = res.Hinted(e)
	if e.Pos.File == "" {
		return diagnostic{Range: wordRange(d.text, e.Pos), Severity: severity(e), Source: "tygin", Message: message(e)}
	}
	f := res.File(e.Pos.File)
	rel := f.Path
	if r, err := filepath.Rel(filepath.Dir(d.path), f.Path); err == nil {
		rel = r
	}
	r := lspRange{}
	if f.Via.Line > 0 {
		r = wordRange(d.text, f.Via)
	}
	if f.ReadOnly() {
		rel = f.Path // std/vec.tgn, github.com/u/lib@v1.0.0/f.tgn
	}
	dg := diagnostic{
		Range: r, Severity: severity(e), Source: "tygin",
		Message: fmt.Sprintf("in %s:%d:%d: %s", rel, e.Pos.Line, e.Pos.Col, message(e)),
	}
	if uri, ok := fileURI(f); ok {
		dg.Related = []related{{Location: location{URI: uri, Range: wordRange(f.Src, e.Pos)}, Message: e.Msg}}
	}
	return dg
}

// fileURI is the URI of an imported file. A standard library file
// embedded in the binary has none (the client cannot open it): with
// $TYGIN_STD set it is the file on disk, else ok is false. A package
// file is its copy in the module cache.
func fileURI(f *load.File) (string, bool) {
	if f.Disk != "" {
		return pathToURI(f.Disk), true
	}
	if f.Std {
		return "", false
	}
	return pathToURI(f.Path), true
}

func lineText(text string, line int) string {
	lines := strings.Split(text, "\n")
	if line < 1 || line > len(lines) {
		return ""
	}
	return strings.TrimRight(lines[line-1], "\r")
}

// wordRange covers the identifier or token starting at p (1-based,
// byte columns) as an LSP range (0-based, UTF-16 columns).
func wordRange(text string, p diag.Pos) lspRange {
	if p.Line < 1 {
		return lspRange{}
	}
	l := lineText(text, p.Line)
	start := p.Col - 1
	if start < 0 {
		start = 0
	}
	if start > len(l) {
		start = len(l)
	}
	end := start
	for end < len(l) && isWord(l[end]) {
		end++
	}
	if end == start && end < len(l) {
		end++
	}
	return lspRange{
		Start: lspPos{p.Line - 1, utf16Len(l[:start])},
		End:   lspPos{p.Line - 1, utf16Len(l[:end])},
	}
}

func isWord(c byte) bool {
	return c == '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')
}

func utf16Len(s string) int {
	n := 0
	for _, r := range s {
		n += len(utf16.Encode([]rune{r}))
	}
	return n
}

// byteCol converts a UTF-16 column on a line to a byte offset.
func byteCol(line string, char int) int {
	n := 0
	for i, r := range line {
		if n >= char {
			return i
		}
		n += len(utf16.Encode([]rune{r}))
	}
	return len(line)
}

// ---- formatting ----

type textDocPos struct {
	TextDocument struct {
		URI string `json:"uri"`
	} `json:"textDocument"`
	Position lspPos `json:"position"`
}

func (s *Server) doc(uri string) *document {
	s.mu.Lock()
	defer s.mu.Unlock()
	if d := s.docs[uri]; d != nil {
		c := *d
		return &c
	}
	return nil
}

func (s *Server) formatting(req request) {
	var p textDocPos
	json.Unmarshal(req.Params, &p)
	d := s.doc(p.TextDocument.URI)
	if d == nil {
		s.reply(req.ID, nil)
		return
	}
	out, err := format.Source("", d.text)
	if err != nil || out == d.text {
		s.reply(req.ID, []any{}) // nothing to do, or it does not parse
		return
	}
	lines := strings.Split(d.text, "\n")
	last := lines[len(lines)-1]
	s.reply(req.ID, []any{map[string]any{
		"range":   lspRange{End: lspPos{len(lines) - 1, utf16Len(last)}},
		"newText": out,
	}})
}

// ---- hover and definition ----

// wordAt finds the identifier under an LSP position. A qualified name
// 'm.f' is returned whole when the cursor is on f (the caller decides
// whether m is an import name).
func wordAt(text string, pos lspPos) (string, diag.Pos) {
	w, at := plainWordAt(text, pos)
	if w == "" {
		return w, at
	}
	l := lineText(text, at.Line)
	i := at.Col - 1
	if i >= 2 && l[i-1] == '.' && isWord(l[i-2]) {
		j := i - 1
		for j > 0 && isWord(l[j-1]) {
			j--
		}
		if j == 0 || l[j-1] != '.' {
			return l[j:i-1] + "." + w, diag.Pos{Line: at.Line, Col: j + 1}
		}
	}
	return w, at
}

// plainWordAt finds the identifier under an LSP position.
func plainWordAt(text string, pos lspPos) (string, diag.Pos) {
	l := lineText(text, pos.Line+1)
	i := byteCol(l, pos.Character)
	if i > len(l) {
		return "", diag.Pos{}
	}
	start, end := i, i
	for start > 0 && isWord(l[start-1]) {
		start--
	}
	for end < len(l) && isWord(l[end]) {
		end++
	}
	if start == end || (l[start] >= '0' && l[start] <= '9') {
		return "", diag.Pos{}
	}
	return l[start:end], diag.Pos{Line: pos.Line + 1, Col: start + 1}
}

// program loads d for navigation: the current text if it parses, else
// the last version that did.
func (s *Server) program(d *document) *load.Result {
	res, err := load.LoadSource(d.path, d.text, load.Options{ReadFile: s.readFile})
	if err == nil {
		return res
	}
	return d.last
}

// found is a declaration a name refers to.
type found struct {
	file *load.File
	pos  diag.Pos // the declaration's first token
	name string
	text string // hover text (Tygin source)
}

func lookup(res *load.Result, name string) *found {
	for _, f := range res.Files {
		if f.Prog == nil {
			continue
		}
		for _, it := range f.Prog.Items {
			switch {
			case it.Fn != nil && it.Fn.Name == name:
				return &found{f, it.Fn.Pos, name, format.Signature(it.Fn)}
			case it.Impl != nil && it.Impl.Trait == "": // a trait's impl methods are found through the trait
				for _, d := range it.Impl.Fns {
					if d.Name == name {
						return &found{f, d.Pos, name, format.ImplHead(it.Impl) + " {\n  " + format.Signature(asWritten(d)) + "\n}"}
					}
				}
			case it.Trait != nil:
				if it.Trait.Name == name {
					return &found{f, it.Trait.Pos, name, format.Trait(it.Trait)}
				}
				for _, d := range it.Trait.Methods {
					if d.Name == name {
						return &found{f, d.Pos, name, "trait " + it.Trait.Name + " {\n  " + format.Signature(asWritten(d)) + "\n}"}
					}
				}
			case it.Type != nil && it.Type.Name == name:
				return &found{f, it.Type.Pos, name, format.Decl(it.Type, nil)}
			case it.Const != nil && it.Const.Name == name:
				return &found{f, it.Const.Pos, name, format.Const(it.Const)}
			case it.Extern != nil && it.Extern.Name == name:
				return &found{f, it.Extern.Pos, name, format.ExternType(it.Extern)}
			case it.Enum != nil:
				if it.Enum.Name == name {
					return &found{f, it.Enum.Pos, name, format.Decl(nil, it.Enum)}
				}
				for _, v := range it.Enum.Variants {
					if v.Name == name {
						return &found{f, v.Pos, name, format.Decl(nil, it.Enum)}
					}
				}
			}
		}
	}
	return nil
}

// param finds a parameter of the root-file function around pos. A named
// result is shadowed by a local of the same name bound before pos (a
// 'var r' in a function '-> (r: int)'): then it is that local, as the
// last check saw it at its binding.
func param(res *load.Result, info *check.Info, name string, at diag.Pos) (string, diag.Pos, bool) {
	root := res.Root.Prog
	if root == nil {
		return "", diag.Pos{}, false
	}
	for _, d := range root.Decls {
		end := root.Layout.Ends[d]
		if at.Before(d.Pos) || end.Before(at) {
			continue
		}
		for _, pr := range d.Params {
			if pr.Name == name {
				return pr.Name + ": " + format.TypeString(pr.Ty), pr.Pos, true
			}
		}
		for _, sp := range append(append([]syntax.StaticParam(nil), d.TypeParams...), d.StaticParams...) {
			if sp.Name == name {
				if sp.Sort == "type" {
					sort := "type"
					if len(sp.Bounds) > 0 {
						var bs []string
						for _, b := range sp.Bounds {
							bs = append(bs, b+syntax.EqsString(b, sp.Eqs, format.TypeString))
						}
						sort = strings.Join(bs, " + ")
					}
					return "type parameter " + sp.Name + ": " + sort, sp.Pos, true
				}
				return "static " + sp.Name + ": " + sp.Sort, sp.Pos, true
			}
		}
		if d.Ret != nil {
			for i, n := range d.Ret.Names {
				if n == name {
					var local *check.Entry
					for _, b := range info.Bindings("") {
						if b.Name == n && d.Pos.Before(b.Pos) && b.Pos.Before(at) {
							local = b
						}
					}
					if local != nil {
						return local.String(), local.Pos, true
					}
					return "result " + n + ": " + format.TypeString(d.Ret.Tys[i]), at, true
				}
			}
		}
	}
	return "", diag.Pos{}, false
}

// target is what the name under the cursor refers to.
type target struct {
	name string   // as written: x, f or m.f
	at   diag.Pos // where it starts
	key  string   // the name to look up among the declarations
	imp  *load.File
}

// resolve finds the name under the cursor. A qualified name m.f, with m
// an import name of the file, is looked up as the imported file's
// prefix + ".f"; the import name m itself refers to the imported file.
func resolve(res *load.Result, text string, pos lspPos) target {
	name, at := wordAt(text, pos)
	if name == "" {
		return target{}
	}
	var aliases map[string]*load.File
	if res != nil && res.Root != nil {
		aliases = res.Root.Aliases
	}
	if m, rest, ok := strings.Cut(name, "."); ok {
		if g := aliases[m]; g != nil {
			key := g.Prefix + "." + rest
			if h := g.ExportedBy(rest); h != nil {
				key = h.Name(rest)
			}
			return target{name: name, at: at, key: key}
		}
		name, at = plainWordAt(text, pos) // a field: v.f
	}
	t := target{name: name, at: at, key: name}
	if g := aliases[name]; g != nil {
		l := lineText(text, at.Line)
		if end := at.Col - 1 + len(name); end < len(l) && l[end] == '.' {
			t.imp = g
		}
	}
	return t
}

// localHover describes a local from the last check, if the name at its
// position still matches.
func localHover(info *check.Info, t target) string {
	if t.name == "" || strings.Contains(t.name, ".") {
		return ""
	}
	var lines, facts []string
	es := info.At(t.at)
	for _, e := range es {
		if e.Name != t.name {
			continue
		}
		l := e.String()
		if len(es) > 1 {
			l += "  // in " + e.Decl
		}
		lines = append(lines, l)
		for _, f := range e.Facts {
			facts = append(facts, "`"+f+"`")
		}
	}
	if len(lines) == 0 {
		return ""
	}
	text := "```tygin\n" + strings.Join(lines, "\n") + "\n```"
	if len(facts) > 0 {
		text += "\n\nknown here: " + strings.Join(facts, ", ")
	}
	return text
}

// deriveAt is the 'derive' item whose first word is at t.
func deriveAt(res *load.Result, t target) *syntax.DeriveDecl {
	if t.name != "derive" || res.Root.Prog == nil {
		return nil
	}
	for _, dd := range res.Root.Prog.Derives {
		if dd.Pos.Line == t.at.Line && dd.Pos.Col == t.at.Col {
			return dd
		}
	}
	return nil
}

// deriveText is the impl that a 'derive' stands for, without the bodies
// ('tygin emit-derive' prints those).
func deriveText(dd *syntax.DeriveDecl) string {
	q := dd.Trait[:strings.LastIndexByte(dd.Trait, '.')+1] // of 'import .. as j'
	ty := format.TypeString(dd.For)
	return "impl" + strings.TrimPrefix(format.DeriveHead(dd), "derive") + " {\n" +
		"  fn to_json(x: &" + ty + ") -> " + q + "json\n" +
		"  fn from_json(v: &" + q + "json) -> result[" + ty + ", " + q + "decode_error]\n}"
}

// loopHover lists the invariants the last check inferred for the loop
// whose 'for' or 'while' is under the cursor.
func loopHover(info *check.Info, t target) string {
	if t.name != "for" && t.name != "while" {
		return ""
	}
	var lines []string
	ls := slices.DeleteFunc(info.Loops(), func(l *check.LoopFacts) bool { return l.Pos != t.at })
	for _, l := range ls {
		line := "inferred: `" + strings.Join(l.Inferred, "`, `") + "`"
		if len(ls) > 1 {
			line += " (in " + l.Decl + ")"
		}
		lines = append(lines, line)
	}
	return strings.Join(lines, "\n\n")
}

func (s *Server) hover(req request) {
	var p textDocPos
	json.Unmarshal(req.Params, &p)
	d := s.doc(p.TextDocument.URI)
	if d == nil {
		s.reply(req.ID, nil)
		return
	}
	res := s.program(d)
	t := resolve(res, d.text, p.Position)
	if t.name == "" || res == nil {
		s.reply(req.ID, nil)
		return
	}
	text := loopHover(d.info, t)
	if text == "" {
		text = localHover(d.info, t)
	}
	if text != "" {
		// the inferred type, from the checker
	} else if dd := deriveAt(res, t); dd != nil {
		text = "```tygin\n" + deriveText(dd) + "\n```"
	} else if t.imp != nil {
		text = "```tygin\nimport \"" + t.imp.Path + "\" as " + t.name + "\n```"
	} else if ty, _, ok := param(res, d.info, t.name, t.at); ok {
		text = "```tygin\n" + ty + "\n```"
	} else if f := lookup(res, picked(d.info, t)); f != nil {
		text = "```tygin\n" + f.text + "\n```"
		if f.file != res.Root {
			text += "\n\nfrom `" + f.file.Path + "`"
		}
	} else {
		s.reply(req.ID, nil)
		return
	}
	r := wordRange(d.text, t.at)
	if strings.Contains(t.name, ".") {
		r.End.Character = r.Start.Character + utf16Len(t.name)
	}
	s.reply(req.ID, map[string]any{
		"contents": map[string]any{"kind": "markdown", "value": text},
		"range":    r,
	})
}

func (s *Server) definition(req request) {
	var p textDocPos
	json.Unmarshal(req.Params, &p)
	d := s.doc(p.TextDocument.URI)
	if d == nil {
		s.reply(req.ID, nil)
		return
	}
	res := s.program(d)
	t := resolve(res, d.text, p.Position)
	if t.name == "" || res == nil {
		s.reply(req.ID, nil)
		return
	}
	if t.imp != nil {
		if uri, ok := fileURI(t.imp); ok {
			s.reply(req.ID, location{URI: uri})
		} else {
			s.reply(req.ID, nil)
		}
		return
	}
	if _, pos, ok := param(res, d.info, t.name, t.at); ok {
		s.reply(req.ID, location{URI: d.uri, Range: wordRange(d.text, pos)})
		return
	}
	if es := d.info.At(t.at); len(es) > 0 && es[0].Name == t.name {
		// a local: jump to its binding, the closest one before the use
		var best *check.Entry
		for _, b := range d.info.Bindings("") {
			if b.Name == t.name && b.Decl == es[0].Decl && !t.at.Before(b.Pos) {
				best = b
			}
		}
		if best != nil {
			s.reply(req.ID, location{URI: d.uri, Range: wordRange(d.text, best.Pos)})
			return
		}
	}
	f := lookup(res, picked(d.info, t))
	if f == nil {
		s.reply(req.ID, nil)
		return
	}
	uri, ok := fileURI(f.file)
	if f.file == res.Root {
		uri, ok = d.uri, true
	}
	if !ok {
		s.reply(req.ID, nil)
		return
	}
	short := t.key
	if i := strings.LastIndex(short, "."); i >= 0 {
		short = short[i+1:]
	}
	s.reply(req.ID, location{URI: uri, Range: wordRange(f.file.Src, namePos(f.file.Src, f.pos, short))})
}

// picked is the declaration to look up for t: for a call of a method
// name several types or traits share, the one the last check picked
// (the call starts at t, or at the receiver before it on its line: x.f()).
func picked(info *check.Info, t target) string {
	best := check.Pick{}
	for _, p := range info.Picks() {
		if p.Name == t.name && p.Call.File == t.at.File && p.Call.Line == t.at.Line && p.Call.Col <= t.at.Col && p.Call.Col >= best.Call.Col {
			best = p
		}
	}
	if best.Spelling != "" {
		return best.Spelling
	}
	return t.key
}

// asWritten is a method of an impl block or a trait under the name its
// source gives it: without a qualifier ('p.get', 'm.hash' are 'get',
// 'hash' there).
func asWritten(d *syntax.FnDecl) *syntax.FnDecl {
	c := *d
	c.Name = d.Name[strings.LastIndexByte(d.Name, '.')+1:]
	return &c
}

// namePos finds name at or after the declaration's first token.
func namePos(src string, p diag.Pos, name string) diag.Pos {
	for line := p.Line; line < p.Line+5; line++ {
		l := lineText(src, line)
		from := 0
		if line == p.Line {
			from = p.Col - 1
		}
		for from >= 0 && from <= len(l) {
			i := strings.Index(l[from:], name)
			if i < 0 {
				break
			}
			i += from
			if (i == 0 || !isWord(l[i-1])) && (i+len(name) == len(l) || !isWord(l[i+len(name)])) {
				return diag.Pos{Line: line, Col: i + 1}
			}
			from = i + 1
		}
	}
	return p
}

// ---- URIs ----

func uriToPath(uri string) string {
	u, err := url.Parse(uri)
	if err != nil || u.Scheme != "file" {
		return uri
	}
	return filepath.FromSlash(uriPath(u))
}

// uriPath is the path of a file URI, with slashes. That of file:///c%3A/x
// is c:/x, and that of file://host/share/x is //host/share/x.
func uriPath(u *url.URL) string {
	if u.Host != "" && u.Host != "localhost" {
		return "//" + u.Host + u.Path
	}
	if p := u.Path; len(p) >= 3 && p[0] == '/' && p[2] == ':' && runtime.GOOS == "windows" {
		return p[1:]
	}
	return u.Path
}

func pathToURI(path string) string {
	abs, err := filepath.Abs(path)
	if err != nil {
		abs = path
	}
	u := url.URL{Scheme: "file", Path: filepath.ToSlash(abs)}
	if host, share, ok := strings.Cut(strings.TrimPrefix(u.Path, "//"), "/"); ok && strings.HasPrefix(u.Path, "//") {
		u.Host, u.Path = host, "/"+share
	} else if !strings.HasPrefix(u.Path, "/") { // C:/x
		u.Path = "/" + u.Path
	}
	return u.String()
}
