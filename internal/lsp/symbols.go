package lsp

import (
	"encoding/json"
	"path/filepath"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/syntax"
)

// LSP SymbolKind values.
const (
	symNamespace  = 3
	symClass      = 5
	symMethod     = 6
	symField      = 8
	symEnum       = 10
	symInterface  = 11
	symFunction   = 12
	symConstant   = 14
	symEnumMember = 22
	symStruct     = 23
)

type docSymbol struct {
	Name           string      `json:"name"`
	Detail         string      `json:"detail,omitempty"`
	Kind           int         `json:"kind"`
	Range          lspRange    `json:"range"`
	SelectionRange lspRange    `json:"selectionRange"`
	Children       []docSymbol `json:"children,omitempty"`
}

// outline builds the symbols of a parsed file. Names are as written.
func outline(src string, prog *syntax.Program) []docSymbol {
	span := func(from, to diag.Pos) lspRange {
		r := wordRange(src, to)
		return lspRange{Start: lspPos{from.Line - 1, byteColToUTF16(src, from)}, End: r.End}
	}
	sel := func(p diag.Pos, name string) lspRange { return wordRange(src, namePos(src, p, name)) }
	ends := map[any]diag.Pos{}
	if prog.Layout != nil {
		ends = prog.Layout.Ends
	}
	fn := func(d *syntax.FnDecl, end diag.Pos, kind int) docSymbol {
		if e, ok := ends[d]; ok {
			end = e
		}
		return docSymbol{Name: d.Name, Detail: format.Signature(d), Kind: kind,
			Range: span(d.Pos, end), SelectionRange: sel(d.Pos, d.Name)}
	}
	var out []docSymbol
	for _, it := range prog.Items {
		switch {
		case it.Fn != nil:
			out = append(out, fn(it.Fn, it.End, symFunction))
		case it.Impl != nil:
			name := "impl " + it.Impl.Type
			if it.Impl.Trait != "" {
				name = "impl " + it.Impl.Trait + " for " + it.Impl.Type
			}
			sym := docSymbol{Name: name, Kind: symNamespace, Range: span(it.Pos, it.End),
				SelectionRange: wordRange(src, it.Pos)}
			for _, d := range it.Impl.Fns {
				sym.Children = append(sym.Children, fn(d, it.End, symMethod))
			}
			out = append(out, sym)
		case it.Derive != nil:
			out = append(out, docSymbol{Name: format.DeriveHead(it.Derive), Kind: symNamespace, Range: span(it.Pos, it.End),
				SelectionRange: wordRange(src, it.Pos)})
		case it.Trait != nil:
			sym := docSymbol{Name: it.Trait.Name, Kind: symInterface, Range: span(it.Pos, it.End),
				SelectionRange: sel(it.Trait.Pos, it.Trait.Name)}
			for _, d := range it.Trait.Methods {
				sym.Children = append(sym.Children, fn(d, it.End, symMethod))
			}
			out = append(out, sym)
		case it.Type != nil:
			sym := docSymbol{Name: it.Type.Name, Kind: symStruct, Range: span(it.Pos, it.End),
				SelectionRange: sel(it.Type.Pos, it.Type.Name)}
			for _, f := range it.Type.Fields {
				r := wordRange(src, f.Pos)
				sym.Children = append(sym.Children, docSymbol{Name: f.Name, Detail: format.TypeString(f.Ty), Kind: symField,
					Range: r, SelectionRange: r})
			}
			out = append(out, sym)
		case it.Enum != nil:
			sym := docSymbol{Name: it.Enum.Name, Kind: symEnum, Range: span(it.Pos, it.End),
				SelectionRange: sel(it.Enum.Pos, it.Enum.Name)}
			for _, v := range it.Enum.Variants {
				r := wordRange(src, v.Pos)
				sym.Children = append(sym.Children, docSymbol{Name: v.Name, Kind: symEnumMember, Range: r, SelectionRange: r})
			}
			out = append(out, sym)
		case it.Const != nil:
			out = append(out, docSymbol{Name: it.Const.Name, Detail: format.Const(it.Const), Kind: symConstant, Range: span(it.Pos, it.End),
				SelectionRange: sel(it.Const.Pos, it.Const.Name)})
		case it.Extern != nil:
			out = append(out, docSymbol{Name: it.Extern.Name, Kind: symClass, Range: span(it.Pos, it.End),
				SelectionRange: sel(it.Extern.Pos, it.Extern.Name)})
		}
	}
	return out
}

func (s *Server) documentSymbol(req request) {
	var p textDocPos
	json.Unmarshal(req.Params, &p)
	d := s.doc(p.TextDocument.URI)
	if d == nil {
		s.reply(req.ID, []any{})
		return
	}
	prog, err := syntax.ParseFile("", d.text)
	if err != nil || prog == nil {
		s.reply(req.ID, []any{})
		return
	}
	out := outline(d.text, prog)
	if out == nil {
		out = []docSymbol{}
	}
	s.reply(req.ID, out)
}

type symbolInfo struct {
	Name          string   `json:"name"`
	Kind          int      `json:"kind"`
	Location      location `json:"location"`
	ContainerName string   `json:"containerName,omitempty"`
}

// workspaceSymbol lists declarations of the open documents and of the
// files they import whose name contains the query (case-insensitive).
func (s *Server) workspaceSymbol(req request) {
	var p struct {
		Query string `json:"query"`
	}
	json.Unmarshal(req.Params, &p)
	q := strings.ToLower(p.Query)
	s.mu.Lock()
	var docs []*document
	for _, d := range s.docs {
		c := *d
		docs = append(docs, &c)
	}
	s.mu.Unlock()
	sort.Slice(docs, func(i, j int) bool { return docs[i].uri < docs[j].uri })
	out := []symbolInfo{}
	seen := map[string]bool{}
	var add func(uri, src string, syms []docSymbol, container string)
	add = func(uri, src string, syms []docSymbol, container string) {
		for _, sy := range syms {
			if strings.Contains(strings.ToLower(sy.Name), q) && !strings.HasPrefix(sy.Name, "impl ") {
				out = append(out, symbolInfo{sy.Name, sy.Kind, location{uri, sy.SelectionRange}, container})
			}
			add(uri, src, sy.Children, sy.Name)
		}
	}
	for _, d := range docs {
		res, err := load.LoadSource(d.path, d.text, load.Options{ReadFile: s.readFile})
		if err != nil || res == nil {
			if prog, perr := syntax.ParseFile("", d.text); perr == nil && !seen[d.path] {
				seen[d.path] = true
				add(d.uri, d.text, outline(d.text, prog), "")
			}
			continue
		}
		for _, f := range res.Files {
			if seen[f.Abs] || f.Std {
				continue
			}
			seen[f.Abs] = true
			prog, perr := syntax.ParseFile("", f.Src)
			if perr != nil {
				continue
			}
			uri := pathToURI(f.Abs)
			if abs, _ := filepath.Abs(d.path); abs == f.Abs {
				uri = d.uri
			}
			add(uri, f.Src, outline(f.Src, prog), "")
		}
	}
	s.reply(req.ID, out)
}
