package lsp

import (
	"encoding/json"
	"fmt"
	"path/filepath"
	"slices"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/syntax"
)

// ---- the workspace: every open document, loaded ----

// workspace is the analysis of the document being asked about and of
// every other open document (each loaded with its imports), so that
// references in importers are found too.
type workspace struct {
	files map[string]*fileAn // by absolute path; the first analysis wins
	order []string
	roots []*rootAn
	uris  map[string]string
}

func (s *Server) buildWorkspace(d *document, overlay map[string]string) (*workspace, *diag.Error) {
	rf := func(path string) ([]byte, error) {
		abs, _ := filepath.Abs(path)
		if t, ok := overlay[abs]; ok {
			return []byte(t), nil
		}
		return s.readFile(path)
	}
	s.mu.Lock()
	docs := []*document{d}
	for uri, o := range s.docs {
		if uri != d.uri {
			c := *o
			docs = append(docs, &c)
		}
	}
	s.mu.Unlock()
	sort.SliceStable(docs[1:], func(i, j int) bool { return docs[1+i].uri < docs[1+j].uri })
	ws := &workspace{files: map[string]*fileAn{}, uris: map[string]string{}}
	for i, o := range docs {
		abs, _ := filepath.Abs(o.path)
		ws.uris[abs] = o.uri
		text := o.text
		if t, ok := overlay[abs]; ok {
			text = t
		}
		res, err := load.LoadSource(o.path, text, load.Options{ReadFile: rf})
		if err != nil || res == nil || res.Prog == nil {
			if i == 0 {
				if err == nil {
					err = diag.Errorf(diag.Pos{}, "the program does not load")
				}
				return nil, err
			}
			continue
		}
		if i > 0 { // another open program counts only if it shares a file with the ones so far
			shared := false
			for _, f := range res.Files {
				if ws.files[f.Abs] != nil {
					shared = true
				}
			}
			if !shared {
				continue
			}
		}
		r := newRootAn(res)
		ws.roots = append(ws.roots, r)
		for _, f := range res.Files {
			if ws.files[f.Abs] != nil {
				continue
			}
			if an := r.analyze(f); an != nil {
				ws.files[f.Abs] = an
				ws.order = append(ws.order, f.Abs)
			}
		}
	}
	return ws, nil
}

func (ws *workspace) uri(abs string) string {
	if u, ok := ws.uris[abs]; ok {
		return u
	}
	return pathToURI(abs)
}

// occAt finds the occurrence under an LSP position of the document.
func (ws *workspace) occAt(d *document, pos lspPos) *occ {
	abs, _ := filepath.Abs(d.path)
	an := ws.files[abs]
	if an == nil {
		return nil
	}
	l := lineText(d.text, pos.Line+1)
	col := byteCol(l, pos.Character) + 1
	var hit *occ
	for _, o := range an.occs {
		if o.pos.Line != pos.Line+1 || col < o.pos.Col || col > o.pos.Col+o.n {
			continue
		}
		if hit == nil || (col < o.pos.Col+o.n && col >= o.pos.Col && (hit.key == "" || o.sh != "")) {
			hit = o
		}
	}
	return hit
}

func (ws *workspace) occRange(abs string, o *occ) lspRange {
	l := lineText(ws.files[abs].f.Src, o.pos.Line)
	start := o.pos.Col - 1
	if start > len(l) {
		start = len(l)
	}
	end := start + o.n
	if end > len(l) {
		end = len(l)
	}
	return lspRange{
		Start: lspPos{o.pos.Line - 1, utf16Len(l[:start])},
		End:   lspPos{o.pos.Line - 1, utf16Len(l[:end])},
	}
}

// ---- references ----

func (s *Server) references(req request) {
	var p struct {
		textDocPos
		Context struct {
			IncludeDeclaration bool `json:"includeDeclaration"`
		} `json:"context"`
	}
	json.Unmarshal(req.Params, &p)
	d := s.doc(p.TextDocument.URI)
	if d == nil {
		s.reply(req.ID, []any{})
		return
	}
	ws, err := s.buildWorkspace(d, nil)
	if err != nil {
		s.reply(req.ID, []any{})
		return
	}
	o := ws.occAt(d, p.Position)
	out := []location{}
	if o != nil && o.key != "" {
		for _, abs := range ws.order {
			if f := ws.files[abs].f; f.Std && f.Disk == "" {
				continue // the embedded standard library has no file to open
			}
			for _, x := range ws.files[abs].occs {
				if x.key == o.key && (p.Context.IncludeDeclaration || !x.decl) {
					out = append(out, location{URI: ws.uri(abs), Range: ws.occRange(abs, x)})
				}
			}
		}
	}
	s.reply(req.ID, out)
}

// ---- rename ----

type textEdit struct {
	Range   lspRange `json:"range"`
	NewText string   `json:"newText"`
}

// renamable explains why the symbol cannot be renamed ("" if it can).
func (ws *workspace) renamable(o *occ) string {
	if o == nil {
		return "there is no name at this position"
	}
	if o.key == "" {
		return fmt.Sprintf("'%s' is a built-in or cannot be resolved here, so it cannot be renamed", o.name)
	}
	if strings.Contains(o.key, "|std:") {
		return fmt.Sprintf("'%s' is declared in the standard library, which cannot be edited", o.name)
	}
	for _, abs := range ws.order {
		if f := ws.files[abs].f; f.Package != "" && strings.Contains(o.key, "|"+abs+"|") {
			return fmt.Sprintf("'%s' is declared in the package %s, which cannot be edited", o.name, f.Package)
		}
	}
	if o.name == "Self" {
		return "'Self' is built in and cannot be renamed"
	}
	if parts := strings.SplitN(o.key, "|", 3); (parts[0] == "top" || parts[0] == "imp") && len(parts) == 3 {
		if an := ws.files[parts[1]]; an != nil && an.f.SharedMethod(o.name) {
			return fmt.Sprintf("'%s' is a method name that several types or traits share, picked at each call by its argument's type; rename the methods in their 'impl' blocks and traits one by one", o.name)
		}
	}
	switch {
	case strings.HasPrefix(o.key, "top|"):
		if o.name == "main" {
			return "'main' is the entry point and cannot be renamed"
		}
		for _, r := range ws.roots {
			if r.kinds[o.key] == "fn" {
				abs := strings.SplitN(o.key, "|", 3)[1]
				if an := ws.files[abs]; an != nil && an.externWithoutSymbol(o.name) {
					return fmt.Sprintf("'%s' is an extern fn without '= \"symbol\"': renaming it would change the C symbol it calls; give it a symbol first", o.name)
				}
			}
		}
	case strings.HasPrefix(o.key, "arg|"):
		// an index of a type or enum is also read as 'r.n' (a field access the server cannot place)
		parts := strings.Split(o.key, "|")
		if len(parts) == 5 {
			for _, r := range ws.roots {
				if k := r.kinds["top|"+parts[2]+"|"+parts[3]]; k == "type" || k == "enum" {
					for _, abs := range ws.order {
						for _, x := range ws.files[abs].occs {
							if x.dotted && x.key == "" && x.name == o.name {
								return fmt.Sprintf("'%s' is an index of '%s' and is also read through a value ('x.%s' at %s:%d), which the server cannot follow", o.name, parts[3], o.name, filepath.Base(abs), x.pos.Line)
							}
						}
					}
				}
			}
		}
	case strings.HasPrefix(o.key, "field|"):
		owners := map[string]bool{}
		for _, r := range ws.roots {
			if r.stdFields[o.name] {
				return fmt.Sprintf("'%s' is also a field of a standard library or package type, which cannot be edited", o.name)
			}
			for ow := range r.fields[o.name] {
				owners[ow] = true
			}
		}
		if len(owners) > 1 {
			names := make([]string, 0, len(owners))
			for ow := range owners {
				names = append(names, ow)
			}
			sort.Strings(names)
			return fmt.Sprintf("the field name '%s' is declared in several types (%s); the server cannot tell which one a use means", o.name, strings.Join(names, ", "))
		}
	}
	return ""
}

func (a *fileAn) externWithoutSymbol(name string) bool {
	for _, u := range a.units {
		if u.kind != "fn" || u.name != name || !a.isK(u.start-1, "extern") {
			continue
		}
		for i := u.start; i <= u.end; i++ {
			if a.toks[i].Kind == syntax.StrLit {
				return false
			}
		}
		return true
	}
	return false
}

func (s *Server) prepareRename(req request) {
	var p textDocPos
	json.Unmarshal(req.Params, &p)
	d := s.doc(p.TextDocument.URI)
	if d == nil {
		s.reply(req.ID, nil)
		return
	}
	ws, err := s.buildWorkspace(d, nil)
	if err != nil {
		s.replyErr(req.ID, -32803, "the file does not parse; fix the syntax error first: "+err.Msg)
		return
	}
	o := ws.occAt(d, p.Position)
	if why := ws.renamable(o); why != "" {
		s.replyErr(req.ID, -32803, why)
		return
	}
	abs, _ := filepath.Abs(d.path)
	s.reply(req.ID, map[string]any{"range": ws.occRange(abs, o), "placeholder": o.name})
}

func validName(name string) string {
	toks, _, err := syntax.LexFile("", name)
	if err != nil || len(toks) != 2 || toks[0].Kind != syntax.Ident || toks[0].Text != name {
		if err == nil && len(toks) >= 1 && toks[0].Kind == syntax.Keyword {
			return fmt.Sprintf("'%s' is a keyword", name)
		}
		return fmt.Sprintf("'%s' is not an identifier", name)
	}
	if name == "_" {
		return "'_' is not a name"
	}
	if builtinNames[name] {
		return fmt.Sprintf("'%s' is a built-in name", name)
	}
	return ""
}

func (s *Server) rename(req request) {
	var p struct {
		textDocPos
		NewName string `json:"newName"`
	}
	json.Unmarshal(req.Params, &p)
	d := s.doc(p.TextDocument.URI)
	if d == nil {
		s.reply(req.ID, nil)
		return
	}
	ws, lerr := s.buildWorkspace(d, nil)
	if lerr != nil {
		s.replyErr(req.ID, -32803, "the file does not parse; fix the syntax error first: "+lerr.Msg)
		return
	}
	o := ws.occAt(d, p.Position)
	if why := ws.renamable(o); why != "" {
		s.replyErr(req.ID, -32803, why)
		return
	}
	if why := validName(p.NewName); why != "" {
		s.replyErr(req.ID, -32803, why)
		return
	}
	if c := p.NewName[0]; ws.isConst(o.key) && (c < 'A' || c > 'Z') {
		s.replyErr(req.ID, -32803, "a constant's name starts with a capital letter")
		return
	}
	if p.NewName == o.name {
		s.reply(req.ID, map[string]any{"changes": map[string]any{}})
		return
	}
	// the edits, per file
	type fileEdits struct {
		abs   string
		edits []textEdit
	}
	var all []*fileEdits
	overlay := map[string]string{}
	for _, abs := range ws.order {
		an := ws.files[abs]
		if an.f.ReadOnly() {
			continue
		}
		shorthand := map[int]string{} // token -> the local's name, for 'let T { f }'
		for _, x := range an.occs {
			if x.sh != "" {
				shorthand[x.idx] = x.sh
			}
		}
		fe := &fileEdits{abs: abs}
		src := an.f.Src
		type span struct {
			from, to int
			text     string
		}
		var spans []span
		for _, x := range an.occs {
			if x.key != o.key {
				continue
			}
			text := p.NewName
			if strings.HasPrefix(o.key, "local|") && x.sh != "" {
				text = x.sh + ": " + p.NewName // 'f' stood for 'f: f'
			} else if strings.HasPrefix(o.key, "field|") && shorthand[x.idx] != "" {
				text = p.NewName + ": " + x.name
			}
			fe.edits = append(fe.edits, textEdit{ws.occRange(abs, x), text})
			from := offset(src, lspPos{x.pos.Line - 1, byteColToUTF16(src, x.pos)})
			spans = append(spans, span{from, from + x.n, text})
		}
		if len(fe.edits) == 0 {
			continue
		}
		sort.Slice(spans, func(i, j int) bool { return spans[i].from > spans[j].from })
		for _, sp := range spans {
			src = src[:sp.from] + sp.text + src[sp.to:]
		}
		overlay[abs] = src
		all = append(all, fe)
	}
	if msg := s.checkRename(d, ws, overlay); msg != "" {
		s.replyErr(req.ID, -32803, fmt.Sprintf("cannot rename '%s' to '%s': %s", o.name, p.NewName, msg))
		return
	}
	changes := map[string][]textEdit{}
	for _, fe := range all {
		changes[ws.uri(fe.abs)] = fe.edits
	}
	if msg := ws.jsonRenamed(o, p.NewName); msg != "" {
		s.notify("window/showMessage", map[string]any{"type": 2, "message": msg})
	}
	s.reply(req.ID, map[string]any{"changes": changes})
}

// jsonRenamed is a warning if a 'derive' writes the field or variant o into
// JSON under its own name, which a rename then changes.
func (ws *workspace) jsonRenamed(o *occ, to string) string {
	for _, abs := range ws.order {
		f := ws.files[abs].f
		for _, dd := range f.Prog.Derives {
			n, ok := dd.For.(*syntax.TNamed)
			if !ok || slices.ContainsFunc(dd.Opts, func(op syntax.DeriveOpt) bool { return op.As != nil && op.Name == o.name }) {
				continue
			}
			named := false
			if o.key == "field|"+o.name {
				for _, r := range ws.roots {
					for ow := range r.fields[o.name] { // a record, or enum.variant
						named = named || ow == n.Name || strings.HasPrefix(ow, n.Name+".")
					}
				}
			}
			for _, r := range ws.roots {
				named = named || r.venum[o.key] != "" && r.venum[o.key] == topKey(abs, f.Written(n.Name))
			}
			if named {
				return fmt.Sprintf("'derive %s for %s' takes the name in JSON from '%s', so the JSON changes too; keep the old name with '%s as \"%s\"'",
					f.Written(dd.Trait), f.Written(n.Name), o.name, to, o.name)
			}
		}
	}
	return ""
}

func byteColToUTF16(src string, p diag.Pos) int {
	l := lineText(src, p.Line)
	if p.Col-1 > len(l) {
		return utf16Len(l)
	}
	return utf16Len(l[:p.Col-1])
}

// isConst tells whether key names a constant.
func (ws *workspace) isConst(key string) bool {
	for _, r := range ws.roots {
		if r.kinds[key] == "const" {
			return true
		}
	}
	return false
}

// checkRename reloads the program with the edits applied and checks that
// every name still means what it meant: the same names refer to the same
// things, so the new name did not clash with or capture another.
func (s *Server) checkRename(d *document, before *workspace, overlay map[string]string) string {
	after, err := s.buildWorkspace(d, overlay)
	if err != nil {
		return "the result would not load: " + err.Msg
	}
	oldToNew, newToOld := map[string]string{}, map[string]string{}
	for _, abs := range before.order {
		fa, fb := before.files[abs], after.files[abs]
		if fb == nil || len(fa.occs) != len(fb.occs) {
			return "the result would not parse the same way"
		}
		for i, x := range fa.occs {
			y := fb.occs[i]
			if prev, ok := oldToNew[x.key]; ok && prev != y.key {
				return fmt.Sprintf("the new name would clash with another name in scope (at %s:%d)", filepath.Base(abs), x.pos.Line)
			}
			if prev, ok := newToOld[y.key]; ok && prev != x.key {
				return fmt.Sprintf("the new name would clash with another name in scope (at %s:%d)", filepath.Base(abs), x.pos.Line)
			}
			oldToNew[x.key], newToOld[y.key] = y.key, x.key
		}
	}
	return ""
}

func absPath(p string) string {
	a, _ := filepath.Abs(p)
	return a
}
