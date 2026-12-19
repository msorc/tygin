package main

import (
	"fmt"
	"io"
	"os"
	"regexp"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/names"
	"github.com/msorc/tygin/internal/syntax"
)

// 'tygin doc' prints the pub declarations of std modules, files and
// packages: signature, contracts and doc comments, in source order and
// plain text, so saved output can be compared with git diff.

const docUsage = `usage:
  tygin doc                      list the std modules, one line each
  tygin doc MODULE               the pub declarations of std/vec, FILE.tgn or a package path
  tygin doc MODULE NAME          only the declaration NAME of that module
  tygin doc NAME                 find a std declaration (or variant, method) by name
  tygin doc -search WORDS...     search names and doc comments of all std
`

// docEntry is one pub declaration of a module.
type docEntry struct {
	kind  string   // "fn", "lemma", "spec fn", "type", "enum", "trait", "const", "extern type", "impl"
	name  string   // the declared name
	names []string // the names that select it: name, variants, trait methods
	doc   []string // the comment lines above it
	text  []string // the declaration, one line per element
}

// docModule is the pub part of one parsed file.
type docModule struct {
	label   string
	header  []string // the file's leading comment
	entries []docEntry
}

func runDoc(args []string, out, errw io.Writer) int {
	if len(args) > 0 && (args[0] == "-search" || args[0] == "--search") {
		if len(args) < 2 {
			fmt.Fprint(errw, docUsage)
			return 2
		}
		return docSearch(args[1:], out, errw)
	}
	for _, a := range args {
		if strings.HasPrefix(a, "-") {
			fmt.Fprintf(errw, "tygin doc: unknown flag %s\n\n%s", a, docUsage)
			return 2
		}
	}
	switch len(args) {
	case 0:
		return docList(out)
	case 1:
		if isModuleArg(args[0]) {
			return docModuleCmd(args[0], "", out, errw)
		}
		return docByName(args[0], out, errw)
	case 2:
		return docModuleCmd(args[0], args[1], out, errw)
	}
	fmt.Fprint(errw, docUsage)
	return 2
}

// isModuleArg tells whether a lone argument names a module rather than a
// declaration: a path, a file, or the bare name of a std module.
func isModuleArg(a string) bool {
	if strings.Contains(a, "/") || strings.HasSuffix(a, load.Ext) {
		return true
	}
	for _, m := range load.StdModules() {
		if m == a {
			return true
		}
	}
	return false
}

func docList(out io.Writer) int {
	ms := stdDocs()
	w := 0
	for _, m := range ms {
		w = max(w, len(m.label))
	}
	for _, m := range ms {
		fmt.Fprintf(out, "%-*s  %s\n", w, m.label, summary(m.header, m.label))
	}
	return 0
}

var generatedRe = regexp.MustCompile(`Code generated from (std/\w+)\.tgn`)

// summary is the first sentence of a module's leading comment.
func summary(header []string, label string) string {
	text := strings.Join(stripSlashes(header), " ")
	if m := generatedRe.FindStringSubmatch(text); m != nil {
		return "float32 version of " + m[1] + " (generated)"
	}
	return firstSentence(text, 78)
}

func firstSentence(s string, max int) string {
	s = strings.Join(strings.Fields(s), " ")
	if i := strings.Index(s, ". "); i >= 0 {
		s = s[:i+1]
	}
	if len(s) > max {
		s = s[:max]
		if i := strings.LastIndex(s, " "); i > 0 {
			s = s[:i]
		}
		s = strings.TrimRight(s, ",;:") + " ..."
	}
	return s
}

// stdDocs parses every std module, in name order.
func stdDocs() []*docModule {
	var out []*docModule
	for _, name := range load.StdModules() {
		if m, _ := parseDocModule("std/"+name, func() (string, error) { return load.StdModuleSource(name) }); m != nil {
			out = append(out, m)
		}
	}
	return out
}

func docModuleCmd(mod, name string, out, errw io.Writer) int {
	m, err := openDocModule(mod)
	if err != nil {
		fmt.Fprintln(errw, "tygin doc:", err)
		return 1
	}
	if name == "" {
		printModule(out, m)
		return 0
	}
	var hit []docEntry
	for _, e := range m.entries {
		if e.matches(name) {
			hit = append(hit, e)
		}
	}
	if len(hit) == 0 {
		fmt.Fprintf(errw, "tygin doc: %s has no pub declaration '%s'%s\n", m.label, name, didYouMean([]*docModule{m}, name))
		return 1
	}
	fmt.Fprintf(out, "-- %s\n", m.label)
	for _, e := range hit {
		fmt.Fprintln(out)
		e.print(out)
	}
	return 0
}

func docByName(name string, out, errw io.Writer) int {
	type hit struct {
		label string
		e     docEntry
	}
	var hits []hit
	all := stdDocs()
	for _, m := range all {
		for _, e := range m.entries {
			if e.matches(name) {
				hits = append(hits, hit{m.label, e})
			}
		}
	}
	if len(hits) == 0 {
		fmt.Fprintf(errw, "tygin doc: no std module or declaration '%s'%s\n", name, didYouMean(all, name))
		return 1
	}
	for _, h := range hits {
		fmt.Fprintf(out, "-- %s\n", h.label)
		h.e.print(out)
		fmt.Fprintln(out)
	}
	return 0
}

// didYouMean suggests what a name that the modules label (all of std, if
// "") do not declare was meant to be: one of theirs, or a built-in.
func didYouMean(ms []*docModule, want string) string {
	if sig := names.Builtins[want]; sig != "" {
		return fmt.Sprintf("; '%s' is a built-in function, which needs no import:\n  %s", want, sig)
	}
	cands := names.BuiltinCands()
	for _, m := range ms {
		for _, e := range m.entries {
			for i, n := range e.names {
				c := names.Cand{Name: n, Kind: names.Proof, Module: strings.TrimPrefix(m.label, "std/"), Params: -1}
				if e.kind == "fn" && i == 0 {
					c.Kind = names.Func
				}
				cands = append(cands, c)
			}
		}
	}
	hits := names.Rank(names.Want{Name: want, Args: -1, Kinds: []names.Kind{names.Func, names.Proof}}, cands)
	if len(hits) == 0 {
		return ""
	}
	var out []string
	for _, h := range hits {
		switch {
		case h.Module == "":
			out = append(out, "'"+h.Name+"' (built in)")
		case len(ms) > 1:
			out = append(out, "'"+h.Name+"' of std/"+h.Module)
		default:
			out = append(out, "'"+h.Name+"'")
		}
	}
	return "; did you mean " + strings.Join(out, " or ") + "?"
}

func (e docEntry) matches(n string) bool {
	for _, x := range e.names {
		if x == n {
			return true
		}
	}
	return false
}

func (e docEntry) print(out io.Writer) {
	for _, l := range e.doc {
		fmt.Fprintln(out, l)
	}
	for _, l := range e.text {
		fmt.Fprintln(out, l)
	}
}

func printModule(out io.Writer, m *docModule) {
	fmt.Fprintf(out, "-- %s\n", m.label)
	for _, l := range m.header {
		fmt.Fprintln(out, l)
	}
	if len(m.entries) == 0 {
		fmt.Fprintln(out, "\n(no pub declarations)")
	}
	for _, e := range m.entries {
		fmt.Fprintln(out)
		e.print(out)
	}
}

// openDocModule finds the module a command line names: a std module
// ("std/vec" or "vec"), a .tgn file, or a package import path.
func openDocModule(arg string) (*docModule, error) {
	mod := strings.TrimSuffix(strings.TrimPrefix(arg, "std/"), load.Ext)
	if strings.HasPrefix(arg, "std/") || (!strings.Contains(arg, "/") && !strings.HasSuffix(arg, load.Ext) && !fileExists(arg)) {
		for _, m := range load.StdModules() {
			if m == mod {
				m, err := parseDocModule("std/"+mod, func() (string, error) { return load.StdModuleSource(mod) })
				return m, err
			}
		}
		hint := ""
		if ms := names.RankModule(mod, load.StdModules()); len(ms) > 0 {
			hint = "; did you mean 'std/" + strings.Join(ms, "' or 'std/") + "'?"
		}
		return nil, fmt.Errorf("unknown std module '%s'%s (tygin doc lists them)", arg, hint)
	}
	if fileExists(arg) {
		return parseDocModule(arg, func() (string, error) {
			b, err := os.ReadFile(arg)
			return string(b), err
		})
	}
	if strings.HasSuffix(arg, load.Ext) {
		return nil, fmt.Errorf("no such file: %s", arg)
	}
	// A package import path: load a stub that imports it.
	res, lerr := load.LoadSource("doc.tgn", fmt.Sprintf("import %q\n", arg), load.Options{})
	if lerr != nil {
		return nil, fmt.Errorf("%s: %s", arg, lerr.Msg)
	}
	var target *load.File
	for _, f := range res.Files {
		if f != res.Root {
			target = f
		}
	}
	if target == nil {
		return nil, fmt.Errorf("%s: nothing imported", arg)
	}
	return parseDocModule(arg, func() (string, error) { return target.Src, nil })
}

func fileExists(p string) bool {
	st, err := os.Stat(p)
	return err == nil && !st.IsDir()
}

// parseDocModule parses source and collects its pub declarations.
func parseDocModule(label string, read func() (string, error)) (*docModule, error) {
	src, err := read()
	if err != nil {
		return nil, err
	}
	prog, perr := syntax.ParseFile("", src)
	if perr != nil || prog == nil {
		msg := "cannot parse"
		if perr != nil {
			msg = perr.Error()
		}
		return nil, fmt.Errorf("%s: %s", label, msg)
	}
	d := &docCollector{comments: prog.Comments}
	m := &docModule{label: label}
	// The header is the comment block at the top of the file.
	if chain := d.block(0); len(chain) > 0 && chain[0].Pos.Line == 1 {
		m.header = commentLines(chain)
		d.skip = chain[len(chain)-1].End.Line
	}
	for _, it := range prog.Items {
		switch {
		case it.Fn != nil && it.Fn.Pub:
			m.entries = append(m.entries, fnEntry(it.Fn, d.docAbove(it.Fn.Pos.Line), ""))
		case it.Impl != nil:
			ib := it.Impl
			if ib.Trait != "" {
				e := docEntry{kind: "impl", name: format.ImplHead(ib), names: []string{ib.Trait, ib.Type}, doc: d.docAbove(it.Pos.Line)}
				e.text = append(e.text, format.ImplHead(ib)+" {")
				for _, f := range ib.Fns {
					for _, l := range format.SignatureLines(f) {
						e.text = append(e.text, "  "+l)
					}
				}
				e.text = append(e.text, "}")
				m.entries = append(m.entries, e)
				continue
			}
			for _, f := range ib.Fns {
				if f.Pub {
					m.entries = append(m.entries, fnEntry(f, d.docAbove(f.Pos.Line), ib.Type))
				}
			}
		case it.Derive != nil:
			head := format.DeriveHead(it.Derive)
			m.entries = append(m.entries, docEntry{kind: "impl", name: head, names: []string{it.Derive.Trait, format.TypeString(it.Derive.For)},
				doc: d.docAbove(it.Pos.Line), text: []string{head}})
		case it.Trait != nil && it.Trait.Pub:
			td := it.Trait
			e := docEntry{kind: "trait", name: td.Name, names: []string{td.Name}, doc: d.docAbove(it.Pos.Line)}
			e.text = append(e.text, format.TraitHead(td)+" {")
			for _, a := range td.Assoc {
				e.text = append(e.text, "  "+format.AssocDecl(a))
			}
			for _, f := range td.Methods {
				e.names = append(e.names, f.Name)
				for i, l := range format.SignatureLines(f) {
					if i > 0 {
						l = "  " + l
					}
					e.text = append(e.text, "  "+l)
				}
			}
			e.text = append(e.text, "}")
			m.entries = append(m.entries, e)
		case it.Type != nil && it.Type.Pub:
			e := docEntry{kind: "type", name: it.Type.Name, names: []string{it.Type.Name}, doc: d.docAbove(it.Pos.Line),
				text: typeText(it.Type)}
			m.entries = append(m.entries, e)
		case it.Enum != nil && it.Enum.Pub:
			e := docEntry{kind: "enum", name: it.Enum.Name, names: []string{it.Enum.Name}, doc: d.docAbove(it.Pos.Line),
				text: strings.Split(format.Decl(nil, it.Enum), "\n")}
			for _, v := range it.Enum.Variants {
				e.names = append(e.names, v.Name)
			}
			m.entries = append(m.entries, e)
		case it.Const != nil && it.Const.Pub:
			m.entries = append(m.entries, docEntry{kind: "const", name: it.Const.Name, names: []string{it.Const.Name},
				doc: d.docAbove(it.Pos.Line), text: strings.Split(format.Const(it.Const), "\n")})
		case it.Extern != nil && it.Extern.Pub:
			m.entries = append(m.entries, docEntry{kind: "extern type", name: it.Extern.Name, names: []string{it.Extern.Name},
				doc: d.docAbove(it.Pos.Line), text: []string{format.ExternType(it.Extern)}})
		}
	}
	return m, nil
}

// typeText is a record as other files see it: private fields are not
// listed, only that there are some.
func typeText(td *syntax.TypeDecl) []string {
	open := *td
	open.Fields = nil
	for _, f := range td.Fields {
		if f.Pub {
			open.Fields = append(open.Fields, f)
		}
	}
	lines := strings.Split(format.Decl(&open, nil), "\n")
	if len(open.Fields) == len(td.Fields) {
		return lines
	}
	last := len(lines) - 1
	lines[last] = strings.TrimSuffix(lines[last], "}") // "{}" on a line of its own, when every field is private
	if lines[last] == "" {
		lines = lines[:last]
	}
	return append(lines, "  // private fields", "}")
}

func fnEntry(f *syntax.FnDecl, doc []string, owner string) docEntry {
	lines := format.SignatureLines(f)
	for i := 1; i < len(lines); i++ {
		lines[i] = "  " + lines[i]
	}
	return docEntry{kind: f.Kind.String(), name: f.Name, names: []string{f.Name}, doc: doc, text: lines}
}

// docCollector finds the comment block above a line.
type docCollector struct {
	comments []syntax.Comment
	skip     int // comments up to this line belong to the module header
}

// block is the run of whole-line comments that starts at or after index
// from and has no gap.
func (d *docCollector) block(from int) []syntax.Comment {
	var out []syntax.Comment
	for i := from; i < len(d.comments); i++ {
		c := d.comments[i]
		if c.Trailing {
			break
		}
		if len(out) > 0 && c.Pos.Line != out[len(out)-1].End.Line+1 {
			break
		}
		out = append(out, c)
	}
	return out
}

// docAbove is the comment lines that end on the line before line, none
// when they are the module header.
func (d *docCollector) docAbove(line int) []string {
	var chain []syntax.Comment
	for i := len(d.comments) - 1; i >= 0; i-- {
		c := d.comments[i]
		if c.Trailing || c.End.Line >= line {
			continue
		}
		want := line - 1
		if len(chain) > 0 {
			want = chain[0].Pos.Line - 1
		}
		if c.End.Line != want {
			break
		}
		chain = append([]syntax.Comment{c}, chain...)
	}
	if len(chain) > 0 && chain[len(chain)-1].End.Line <= d.skip {
		return nil
	}
	for len(chain) > 0 && chain[0].Pos.Line <= d.skip {
		chain = chain[1:]
	}
	return commentLines(chain)
}

func commentLines(cs []syntax.Comment) []string {
	var out []string
	for _, c := range cs {
		out = append(out, strings.Split(c.Text, "\n")...)
	}
	return out
}

// docSearch lists the std declarations whose names or doc comments hold
// every word, best matches first.
func docSearch(words []string, out, errw io.Writer) int {
	var ws []string
	for _, w := range words {
		ws = append(ws, strings.Fields(strings.ToLower(w))...)
	}
	type hit struct {
		score int
		label string
		idx   int
		e     docEntry
	}
	var hits []hit
	for _, m := range stdDocs() {
		for i, e := range m.entries {
			if s := scoreEntry(m.label, e, ws); s > 0 {
				hits = append(hits, hit{s, m.label, i, e})
			}
		}
	}
	sort.SliceStable(hits, func(i, j int) bool {
		a, b := hits[i], hits[j]
		if a.score != b.score {
			return a.score > b.score
		}
		if a.label != b.label {
			return a.label < b.label
		}
		return a.idx < b.idx
	})
	if len(hits) == 0 {
		fmt.Fprintf(errw, "tygin doc: nothing in std matches %s\n", strings.Join(ws, " "))
		return 1
	}
	for _, h := range hits {
		fmt.Fprintf(out, "%-12s %-8s %-22s %s\n", h.label, h.e.kind, h.e.name, firstSentence(strings.Join(stripSlashes(h.e.doc), " "), 60))
	}
	return 0
}

func stripSlashes(doc []string) []string {
	var out []string
	for _, l := range doc {
		out = append(out, strings.TrimSpace(strings.TrimPrefix(strings.TrimSpace(l), "//")))
	}
	return out
}

// scoreEntry is 0 unless every word occurs in a name, the module name or
// the doc; else the sum of the best match of each word.
func scoreEntry(label string, e docEntry, ws []string) int {
	doc := strings.ToLower(strings.Join(stripSlashes(e.doc), " "))
	total := 0
	for _, w := range ws {
		best := 0
		for _, n := range e.names {
			ln := strings.ToLower(n)
			switch {
			case ln == w:
				best = max(best, 10)
			case containsToken(ln, w):
				best = max(best, 6)
			case strings.Contains(ln, w):
				best = max(best, 4)
			}
		}
		if strings.Contains(strings.ToLower(label), w) {
			best = max(best, 2)
		}
		if strings.Contains(doc, w) {
			best = max(best, 1)
		}
		if best == 0 {
			return 0
		}
		total += best
	}
	return total
}

func containsToken(name, w string) bool {
	for _, t := range strings.FieldsFunc(name, func(r rune) bool { return r == '_' || r == '.' }) {
		if t == w {
			return true
		}
	}
	return false
}
