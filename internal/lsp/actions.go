package lsp

import (
	"encoding/json"
	"fmt"
	"regexp"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/names"
	"github.com/msorc/tygin/internal/syntax"
)

// Quick fixes. Each one is driven by the text of a diagnostic the
// checker already produces, and works on the token stream of the open
// document, so it only offers an edit it can place with certainty.

type codeAction struct {
	Title       string         `json:"title"`
	Kind        string         `json:"kind"`
	Diagnostics []diagnostic   `json:"diagnostics,omitempty"`
	Edit        map[string]any `json:"edit"`
}

var (
	leakRe    = regexp.MustCompile(`^(?:array|text|[A-Za-z_][A-Za-z_0-9.]*(?:\[[^\]]*\])?) '(\w+)' is never (freed|used up)`)
	fileRe    = regexp.MustCompile(`^file '(\w+)' is never closed`)
	unknownRe = regexp.MustCompile(`^unknown (variable|function) '([^']+)'`)
	// the note of check.archNote: a type parameter without Copy
	copyRe = regexp.MustCompile(`(?m)^'(\w+)' is only '[^']*' here, so its values must be used exactly once; ` + regexp.QuoteMeta(check.ArchCopyNote))
)

func (s *Server) codeAction(req request) {
	var p struct {
		TextDocument struct {
			URI string `json:"uri"`
		} `json:"textDocument"`
		Context struct {
			Diagnostics []diagnostic `json:"diagnostics"`
		} `json:"context"`
	}
	json.Unmarshal(req.Params, &p)
	d := s.doc(p.TextDocument.URI)
	out := []codeAction{}
	if d == nil {
		s.reply(req.ID, out)
		return
	}
	toks, ok := lexAll(d.text)
	if !ok {
		s.reply(req.ID, out)
		return
	}
	var ws *workspace
	for _, dg := range p.Context.Diagnostics {
		first := strings.SplitN(dg.Message, "\n", 2)[0]
		at := tokenAtLSP(d.text, toks, dg.Range.Start)
		mk := func(title string, edits ...textEdit) {
			out = append(out, codeAction{Title: title, Kind: "quickfix", Diagnostics: []diagnostic{dg},
				Edit: map[string]any{"changes": map[string][]textEdit{d.uri: edits}}})
		}
		switch {
		case copyRe.MatchString(dg.Message):
			param := copyRe.FindStringSubmatch(dg.Message)[1]
			if ed, ok := addCopyBound(d.text, toks, dg.Range.Start, param); ok {
				mk(fmt.Sprintf("Add '+ Copy' to the bound of '%s'", param), ed)
			}
		case leakRe.MatchString(first) || fileRe.MatchString(first):
			if at < 0 {
				continue
			}
			call := "free"
			name := toks[at].Text
			if m := fileRe.FindStringSubmatch(first); m != nil {
				call = "close_file"
			}
			if ed, ok := insertAtBlockEnd(d.text, toks, at, call+"("+name+");"); ok {
				mk(fmt.Sprintf("Add '%s(%s);' at the end of the block", call, name), ed)
			}
		case unknownRe.MatchString(first):
			if at < 0 {
				continue
			}
			m := unknownRe.FindStringSubmatch(first)
			if ws == nil {
				ws, _ = s.buildWorkspace(d, nil)
			}
			for _, c := range suggestions(ws, d, toks, at, m[2], m[1] == "function") {
				mk(fmt.Sprintf("Change '%s' to '%s'", m[2], c), textEdit{dg.Range, c})
			}
		case strings.Contains(first, "index may be out of bounds"):
			if at < 0 {
				continue
			}
			if ed, ok := invariantSkeleton(d.text, toks, at); ok {
				mk("Add a loop invariant skeleton", ed)
			}
		}
	}
	s.reply(req.ID, out)
}

// tokenAtLSP finds the token starting at an LSP position, or -1.
func tokenAtLSP(text string, toks []syntax.Token, p lspPos) int {
	col := byteCol(lineText(text, p.Line+1), p.Character) + 1
	for i, t := range toks {
		if t.Pos.Line == p.Line+1 && t.Pos.Col == col {
			return i
		}
	}
	return -1
}

func tokEnd(text string, t syntax.Token) lspPos {
	n := len(t.Text)
	if t.Kind == syntax.IntLit && t.Raw != "" {
		n = len(t.Raw)
	}
	return lspPos{t.Pos.Line - 1, byteColToUTF16(text, t.Pos) + utf16Len(strings.Repeat("x", n))}
}

// insertAtBlockEnd inserts a statement after the last statement of the
// block that holds the 'let' or 'var' binding the token at 'at'. It only
// does so when the block's last statement ends with ';', so the block
// has no result expression the new statement could get in the way of.
func insertAtBlockEnd(text string, toks []syntax.Token, at int, stmt string) (textEdit, bool) {
	if at < 1 || toks[at-1].Kind != syntax.Keyword || (toks[at-1].Text != "let" && toks[at-1].Text != "var") {
		return textEdit{}, false
	}
	depth := 0
	closeIdx := -1
	for i := at + 1; i < len(toks); i++ {
		if toks[i].Kind != syntax.Punct {
			continue
		}
		switch toks[i].Text {
		case "{", "(", "[":
			depth++
		case ")", "]":
			depth--
		case "}":
			if depth == 0 {
				closeIdx = i
			}
			depth--
		}
		if closeIdx >= 0 {
			break
		}
	}
	if closeIdx < 0 || toks[closeIdx-1].Kind != syntax.Punct || toks[closeIdx-1].Text != ";" {
		return textEdit{}, false
	}
	semi := toks[closeIdx-1]
	pos := tokEnd(text, semi)
	if toks[closeIdx].Pos.Line == semi.Pos.Line {
		return textEdit{lspRange{pos, pos}, " " + stmt}, true
	}
	// a new line, indented like the binding's statement
	l := lineText(text, toks[at-1].Pos.Line)
	indent := l[:len(l)-len(strings.TrimLeft(l, " \t"))]
	return textEdit{lspRange{pos, pos}, "\n" + indent + stmt}, true
}

// addCopyBound adds ' + Copy' to the bounds of type parameter param in
// the nearest type parameter list before p that declares it: the
// brackets after 'fn name' or 'impl'.
func addCopyBound(text string, toks []syntax.Token, p lspPos, param string) (textEdit, bool) {
	line, col := p.Line+1, byteCol(lineText(text, p.Line+1), p.Character)+1
	last := -1
	for i, t := range toks {
		if t.Pos.Line > line || t.Pos.Line == line && t.Pos.Col > col {
			break
		}
		last = i
	}
	isP := func(i int, s string) bool { return toks[i].Kind == syntax.Punct && toks[i].Text == s }
	isK := func(i int, s string) bool { return toks[i].Kind == syntax.Keyword && toks[i].Text == s }
	for i := last; i > 0; i-- {
		if !isP(i, "[") || !(isK(i-1, "impl") || i > 1 && toks[i-1].Kind == syntax.Ident && isK(i-2, "fn")) {
			continue
		}
		// the parameters: 'name: Bound + Bound' separated by ','
		depth := 0
		for j := i + 1; j+1 < len(toks); j++ {
			if isP(j, "[") || isP(j, "(") {
				depth++
				continue
			}
			if isP(j, ")") || isP(j, "]") {
				if depth == 0 {
					break // the end of the list
				}
				depth--
				continue
			}
			if depth > 0 {
				continue
			}
			if toks[j].Kind != syntax.Ident || toks[j].Text != param || !isP(j+1, ":") || !(isP(j-1, "[") || isP(j-1, ",")) {
				continue
			}
			end, d := j+2, 0
			for ; end < len(toks); end++ {
				if isP(end, "[") || isP(end, "(") {
					d++
				} else if isP(end, ")") || isP(end, "]") && d > 0 {
					d--
				} else if d == 0 && (isP(end, ",") || isP(end, "]")) {
					break
				}
			}
			if end >= len(toks) || end == j+2 {
				return textEdit{}, false
			}
			at := tokEnd(text, toks[end-1])
			return textEdit{lspRange{at, at}, " + Copy"}, true
		}
	}
	return textEdit{}, false
}

// invariantSkeleton adds an 'invariant' to the innermost 'while' around
// the token that has none, shaped after a condition 'i < n'.
func invariantSkeleton(text string, toks []syntax.Token, at int) (textEdit, bool) {
	match := make([]int, len(toks))
	var stack []int
	for i, t := range toks {
		match[i] = -1
		if t.Kind != syntax.Punct {
			continue
		}
		switch t.Text {
		case "(", "[", "{":
			stack = append(stack, i)
		case ")", "]", "}":
			if len(stack) > 0 {
				j := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				match[i], match[j] = j, i
			}
		}
	}
	isP := func(i int, s string) bool { return toks[i].Kind == syntax.Punct && toks[i].Text == s }
	best, bestBody := -1, -1
	for i, t := range toks {
		if t.Kind != syntax.Keyword || t.Text != "while" {
			continue
		}
		b := i + 1
		for b < len(toks) && !isP(b, "{") {
			if toks[b].Kind == syntax.Punct && (toks[b].Text == "(" || toks[b].Text == "[") && match[b] >= 0 {
				b = match[b]
			}
			b++
		}
		if b < len(toks) && match[b] > at && b < at {
			best, bestBody = i, b
		}
	}
	if best < 0 {
		return textEdit{}, false
	}
	end := bestBody
	for i := best + 1; i < bestBody; i++ {
		if toks[i].Kind == syntax.Keyword && toks[i].Text == "invariant" {
			return textEdit{}, false // it has some already
		}
		if toks[i].Kind == syntax.Keyword && toks[i].Text == "decreases" && end == bestBody {
			end = i
		}
	}
	cond := toks[best+1 : end]
	inv := "true"
	if len(cond) >= 3 && cond[0].Kind == syntax.Ident && cond[1].Kind == syntax.Punct && cond[1].Text == "<" {
		from := offset(text, lspPos{cond[2].Pos.Line - 1, byteColToUTF16(text, cond[2].Pos)})
		last := cond[len(cond)-1]
		to := offset(text, tokEnd(text, last))
		inv = fmt.Sprintf("0 <= %s && %s <= %s", cond[0].Text, cond[0].Text, text[from:to])
	}
	p := tokEnd(text, toks[end-1])
	return textEdit{lspRange{p, p}, " invariant " + inv}, true
}

// suggestions are the names near 'name' that are visible at token 'at'.
func suggestions(ws *workspace, d *document, toks []syntax.Token, at int, name string, fnOnly bool) []string {
	cands := map[string]bool{}
	for n := range names.Builtins {
		cands[n] = true
	}
	if ws != nil {
		abs := absPath(d.path)
		if an := ws.files[abs]; an != nil && len(ws.roots) > 0 {
			for _, b := range an.binders {
				if b.from <= at && at <= b.to && !fnOnly {
					cands[b.name] = true
				}
			}
			for n := range ws.roots[0].decl[an.f] {
				cands[n] = true
			}
			for _, n := range an.f.Visible() {
				cands[n] = true
			}
		}
	}
	delete(cands, name)
	type scored struct {
		n string
		d int
	}
	limit := 2
	if len(name) <= 3 {
		limit = 1
	}
	var ss []scored
	for c := range cands {
		if dist := levenshtein(name, c); dist <= limit {
			ss = append(ss, scored{c, dist})
		}
	}
	sort.Slice(ss, func(i, j int) bool {
		if ss[i].d != ss[j].d {
			return ss[i].d < ss[j].d
		}
		return ss[i].n < ss[j].n
	})
	var out []string
	for i := 0; i < len(ss) && i < 3; i++ {
		out = append(out, ss[i].n)
	}
	return out
}

func levenshtein(a, b string) int {
	prev := make([]int, len(b)+1)
	for j := range prev {
		prev[j] = j
	}
	for i := 1; i <= len(a); i++ {
		cur := make([]int, len(b)+1)
		cur[0] = i
		for j := 1; j <= len(b); j++ {
			c := 1
			if a[i-1] == b[j-1] {
				c = 0
			}
			cur[j] = min(prev[j]+1, cur[j-1]+1, prev[j-1]+c)
		}
		prev = cur
	}
	return prev[len(b)]
}
