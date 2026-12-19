package load

import (
	"fmt"
	"path/filepath"
	"sort"

	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// Visibility of top-level names (DESIGN.md, "Visibility").
//
// A file sees its own top-level names and the 'pub' names of the files
// it imports directly ('pub import' passes a file's pub names on to its
// importers). Imports are not transitive.
//
// resolve gives every top-level name one spelling in the merged
// program, so the checker and the code generator see ordinary unique
// names:
//
//   - the root file's names keep their spelling;
//   - a file imported with 'as m' has every name spelled "m.name";
//   - any other file keeps its names, except a name some other file
//     also declares: that name (with the enum or trait it belongs to,
//     whose variants or methods must share its prefix) is spelled
//     "Hidden.name", Hidden being made from the file's name.
//
// Then every use of a name in each file is rewritten to the spelling of
// the declaration it sees, and a name the file cannot see is an error
// that says where the name is declared.
func (l *loader) resolve() *diag.Error {
	declared := map[string][]*File{} // name -> files declaring it, for messages
	counted := map[string]int{}      // method name -> its declarations in the program
	fnFields := map[string]bool{}    // fields of function type, in any file
	for _, f := range l.res.Files {
		f.decls, f.meths = fileDecls(f)
		for n := range f.decls {
			declared[n] = append(declared[n], f)
		}
		for n, ms := range f.meths {
			counted[n] += len(ms)
		}
		for _, td := range f.Prog.Types {
			for _, fd := range td.Fields {
				if _, ok := fd.Ty.(*syntax.TFn); ok {
					fnFields[fd.Name] = true
				}
			}
		}
	}
	// A method name several owners declare: each is spelled Owner.name.
	for _, f := range l.res.Files {
		for _, n := range sortedMeths(f.meths) {
			if counted[n] < 2 {
				continue
			}
			d := f.decls[n]
			if d.plain {
				m := f.meths[n][0]
				return diag.Errorf(m.pos, "'%s' is a method of '%s', and this file also declares '%s' outside it", n, m.owner, n).
					Note("other types and traits have a method '%s' too, so a call picks one by its first argument; a function or other name '%s' cannot join them: rename one", n, n)
			}
			d.over = true
			f.decls[n] = d
		}
	}
	// Exports, in dependency order: a file's pub import is done before it.
	for _, f := range l.res.Files {
		f.exports = map[string][]*File{}
		for n, d := range f.decls {
			if d.pub {
				f.exports[n] = []*File{f}
			}
		}
		for _, im := range f.imports {
			if !im.pub {
				continue
			}
			for n, hs := range im.file.exports {
				for _, h := range hs {
					f.exports[n] = addFile(f.exports[n], h)
				}
			}
		}
	}
	// Spellings: clashing groups of files imported without 'as'. Shared
	// method names are told apart by their owners instead.
	for _, f := range l.res.Files {
		if f == l.res.Root || f.Prefix != "" {
			continue
		}
		for n, d := range f.decls {
			if d.over {
				continue
			}
			others := 0
			for _, g := range declared[n] {
				if !g.decls[n].over {
					others++
				}
			}
			if others > 1 {
				if f.clash == nil {
					f.clash = map[string]bool{}
				}
				f.clash[d.group] = true
			}
		}
		if len(f.clash) > 0 {
			f.Hidden = l.hiddenPrefix(f)
		}
	}
	for _, f := range l.res.Files {
		for _, n := range sortedMeths(f.meths) {
			for _, m := range f.meths[n] {
				m.ownerSpell = m.owner
				if m.trait {
					m.ownerSpell = f.Name(m.owner)
				} else if cs := l.cands(f, m.owner); len(cs) == 1 {
					m.ownerSpell = cs[0].spell
				}
				m.spell = f.Name(n)
				if f.decls[n].over {
					m.spell = m.ownerSpell + "." + n
				}
			}
		}
	}
	for _, f := range l.res.Files {
		var err *diag.Error
		fail := func(e *diag.Error) {
			if err == nil && e != nil {
				err = e
			}
		}
		// see resolves a bare name n in f: its spelling, or "" and what
		// makes it ambiguous.
		see := func(n string, pos diag.Pos) (string, []cand) {
			cs := l.cands(f, n)
			if len(cs) == 1 {
				return cs[0].spell, nil
			}
			return "", cs
		}
		// many reports a name that stands for several declarations, used
		// where it must be one.
		many := func(n string, cs []cand, pos diag.Pos) {
			if overloaded(cs) {
				fail(diag.Errorf(pos, "'%s' names several methods here: %s", n, spellings(cs)).
					Note("a method that several types or traits share is picked by its first argument, so it must be called; write the call, or one of them as '%s(...)'", cs[0].spell))
				return
			}
			fail(ambiguous(n, candFiles(cs), pos))
		}
		strict := func(name string, pos diag.Pos) string {
			if alias, rest, ok := strings.Cut(name, "."); ok {
				g := f.Aliases[alias]
				if g == nil {
					return name // not produced by the parser; left to the checker
				}
				hs := g.exports[rest]
				switch {
				case len(hs) == 1 && !hs[0].decls[rest].over:
					return hs[0].Name(rest)
				case len(hs) >= 1:
					var cs []cand
					for _, h := range hs {
						cs = h.candsOf(rest, cs, true)
					}
					if len(cs) == 1 {
						return cs[0].spell
					}
					many(rest, cs, pos)
				case g.Declares(rest):
					fail(l.private(g, rest, pos))
				default:
					e := diag.Errorf(pos, "'%s' is not declared in %s", rest, g.Path).
						Note("'%s.' refers to the file imported as '%s'", alias, alias)
					if h := g.memberHint(alias, rest); h != "" {
						e.Note("%s", h)
					}
					fail(e)
				}
				return g.Name(rest)
			}
			if ms := f.meths[name]; f.decls[name].over {
				for _, m := range ms {
					if m.pos == pos { // the declaration itself
						return m.spell
					}
				}
			}
			sp, cs := see(name, pos)
			switch {
			case sp != "":
				return sp
			case len(cs) > 1:
				many(name, cs, pos)
			default:
				fail(l.unseen(f, name, declared[name], pos))
			}
			return name
		}
		soft := func(name string, pos diag.Pos) string {
			if sp, _ := see(name, pos); sp != "" {
				return sp
			}
			return name
		}
		method := func(name string, pos diag.Pos) string {
			sp, cs := see(name, pos)
			switch {
			case sp != "":
				return sp
			case fnFields[name]:
				return "" // no function f here: x.f(args) calls the field
			case len(cs) > 1:
				many(name, cs, pos)
			default:
				for _, alias := range sortedKeys(f.Aliases) {
					if f.Aliases[alias].Exports(name) {
						fail(diag.Errorf(pos, "'.%s(...)' calls '%s', which is declared in %s, imported as '%s'", name, name, f.Aliases[alias].Path, alias).
							Note("a function of a file imported with 'as' cannot be called as a method: write %s.%s(x, ...)", alias, name))
						return name
					}
				}
				fail(l.unseen(f, name, declared[name], pos))
			}
			return name
		}
		overloads := func(name string, pos diag.Pos) []string {
			if counted[name] < 2 {
				return nil
			}
			if cs := l.cands(f, name); len(cs) > 1 && overloaded(cs) {
				out := make([]string, len(cs))
				for i, c := range cs {
					out[i] = c.spell
				}
				return out
			}
			return nil
		}
		qualified := func(owner, name string, pos diag.Pos) (string, bool) {
			h, on := l.typeOwner(f, owner)
			if h == nil {
				return "", false
			}
			target := h.Name(on)
			var found []*methDecl
			for _, g := range l.res.Files {
				for _, m := range g.meths[name] {
					if m.ownerSpell == target {
						found = append(found, m)
					}
				}
			}
			if len(found) == 0 {
				what := "type"
				if h.decls[on].group == on && isTrait(h, on) {
					what = "trait"
				}
				fail(diag.Errorf(pos, "the %s '%s' has no method '%s'", what, owner, name).
					Note("'%s.%s(...)' calls the method '%s' of '%s', declared in its 'impl %s { }' block or its trait", owner, name, name, owner, owner))
				return name, true
			}
			m := found[0]
			if !m.pub && m.file != f {
				e := diag.Errorf(pos, "'%s.%s' is private to %s", owner, name, m.file.Path)
				if !m.file.ReadOnly() {
					e = e.Note("mark it 'pub' at %s to use it from other files", l.where(m.pos))
				}
				fail(e)
			}
			return m.spell, true
		}
		switch errs := l.privateTypes(f); {
		case f != l.res.Root:
			if len(errs) > 0 {
				fail(errs[0])
			}
		case f.decls["main"].pos == diag.Pos{}: // a library, to be imported
			l.res.Interface = errs
		}
		for _, n := range sortedNames(f.decls) {
			d := f.decls[n]
			for _, im := range f.imports {
				if im.alias != "" {
					continue
				}
				if h := im.file.ExportedBy(n); h != nil && h != f && !(d.over && h.decls[n].over) {
					fail(diag.Errorf(d.pos, "'%s' is also declared in %s, which this file imports", n, h.Path).
						Note("declared at %s; rename one of them, or import %s with 'as'", l.where(h.decls[n].pos), h.Path))
				}
			}
		}
		visible := func(n string) bool {
			return strings.Contains(n, ".") || len(l.cands(f, n)) > 0
		}
		syntax.Rename(f.Prog, syntax.Hooks{Name: strict, Soft: soft, Method: method, Overloads: overloads, Qualified: qualified, Visible: visible})
		if err != nil {
			return err
		}
	}
	return nil
}

// cand is one declaration a bare name can stand for in a file.
type cand struct {
	file   *File
	spell  string
	method bool // a method whose name several owners share
}

// cands lists what the bare name n stands for in f: its own declaration,
// else the pub ones of its plain imports. A method name several owners
// share stands for each such method f sees: its own and the pub ones of
// its imports.
func (l *loader) cands(f *File, n string) []cand {
	var out []cand
	if d, ok := f.decls[n]; ok {
		if !d.over {
			return []cand{{file: f, spell: f.Name(n)}}
		}
		out = f.candsOf(n, out, false)
	}
	for _, im := range f.imports {
		if im.alias == "" {
			for _, h := range im.file.exports[n] {
				out = h.candsOf(n, out, true)
			}
		}
	}
	return out
}

// candsOf adds f's declarations of n to out (only its pub ones, when
// pubOnly), skipping those already there.
func (f *File) candsOf(n string, out []cand, pubOnly bool) []cand {
	add := func(c cand) {
		for _, o := range out {
			if o.spell == c.spell {
				return
			}
		}
		out = append(out, c)
	}
	if !f.decls[n].over {
		add(cand{file: f, spell: f.Name(n)})
		return out
	}
	for _, m := range f.meths[n] {
		if m.pub || !pubOnly {
			add(cand{file: f, spell: m.spell, method: true})
		}
	}
	return out
}

// overloaded tells whether every candidate is a shared method.
func overloaded(cs []cand) bool {
	for _, c := range cs {
		if !c.method {
			return false
		}
	}
	return len(cs) > 0
}

func spellings(cs []cand) string {
	var out []string
	for _, c := range cs {
		out = append(out, "'"+c.spell+"'")
	}
	return strings.Join(out, ", ")
}

func candFiles(cs []cand) []*File {
	var out []*File
	for _, c := range cs {
		out = addFile(out, c.file)
	}
	if len(out) == 1 {
		out = append(out, out[0])
	}
	return out
}

// typeOwner finds the type or trait that owner (as f writes it, maybe
// 'alias.T') names: the file declaring it and its name there.
func (l *loader) typeOwner(f *File, owner string) (*File, string) {
	if alias, rest, ok := strings.Cut(owner, "."); ok {
		if g := f.Aliases[alias]; g != nil {
			if h := g.ExportedBy(rest); h != nil && h.decls[rest].typ {
				return h, rest
			}
		}
		return nil, ""
	}
	if d, ok := f.decls[owner]; ok {
		if d.typ {
			return f, owner
		}
		return nil, ""
	}
	cs := l.cands(f, owner)
	if len(cs) == 1 && cs[0].file.decls[owner].typ {
		return cs[0].file, owner
	}
	return nil, ""
}

func isTrait(f *File, n string) bool {
	for _, td := range f.Prog.Traits {
		if td.Name == n {
			return true
		}
	}
	return false
}

func sortedMeths(m map[string][]*methDecl) []string {
	out := make([]string, 0, len(m))
	for n := range m {
		out = append(out, n)
	}
	sort.Strings(out)
	return out
}

// fileDecls lists the top-level names a file declares, and its methods.
// Duplicates inside one file are left to the checker.
func fileDecls(f *File) (map[string]declInfo, map[string][]*methDecl) {
	prog := f.Prog
	m := map[string]declInfo{}
	meths := map[string][]*methDecl{}
	add := func(n string, pub bool, pos diag.Pos, group string, konst bool) {
		if d, dup := m[n]; !dup {
			m[n] = declInfo{pub: pub, pos: pos, group: group, konst: konst, plain: true}
		} else if !d.plain {
			d.plain = true
			m[n] = d
		}
	}
	method := func(n, owner string, trait, pub bool, pos diag.Pos) {
		meths[n] = append(meths[n], &methDecl{file: f, owner: owner, trait: trait, pub: pub, pos: pos})
		group := n
		if trait {
			group = owner
		}
		if d, dup := m[n]; !dup {
			m[n] = declInfo{pub: pub, pos: pos, group: group}
		} else if pub && !d.pub {
			d.pub = true
			m[n] = d
		}
	}
	typ := func(n string) {
		d := m[n]
		d.typ = true
		m[n] = d
	}
	defer func() {
		for _, ed := range prog.Enums {
			typ(ed.Name)
		}
		for _, td := range prog.Types {
			typ(td.Name)
		}
		for _, xd := range prog.Externs {
			typ(xd.Name)
		}
		for _, td := range prog.Traits {
			typ(td.Name)
		}
	}()
	for _, ed := range prog.Enums {
		add(ed.Name, ed.Pub, ed.Pos, ed.Name, false)
		for _, v := range ed.Variants {
			add(v.Name, ed.Pub, v.Pos, ed.Name, false)
		}
	}
	for _, td := range prog.Types {
		add(td.Name, td.Pub, td.Pos, td.Name, false)
	}
	for _, d := range prog.Decls {
		switch {
		case d.For != nil: // impl methods are found through their trait
		case d.Owner != "":
			method(d.Name, d.Owner, false, d.Pub, d.Pos)
		default:
			add(d.Name, d.Pub, d.Pos, d.Name, false)
		}
	}
	for _, xd := range prog.Externs {
		add(xd.Name, xd.Pub, xd.Pos, xd.Name, false)
	}
	for _, cd := range prog.Consts {
		add(cd.Name, cd.Pub, cd.Pos, cd.Name, true)
	}
	for _, td := range prog.Traits {
		add(td.Name, td.Pub, td.Pos, td.Name, false)
		for _, d := range td.Methods {
			method(d.Name, td.Name, true, td.Pub, d.Pos)
		}
	}
	return m, meths
}

func addFile(fs []*File, f *File) []*File {
	for _, g := range fs {
		if g == f {
			return fs
		}
	}
	return append(fs, f)
}

// hiddenPrefix makes a prefix from f's file name that no 'as' import
// and no other file uses.
func (l *loader) hiddenPrefix(f *File) string {
	base := []byte(strings.TrimSuffix(filepath.Base(f.Path), Ext))
	for i, c := range base {
		if !(c == '_' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9') {
			base[i] = '_'
		}
	}
	p := string(base)
	for n := 2; l.prefixes[p] != nil; n++ {
		p = fmt.Sprintf("%s%d", base, n)
	}
	l.prefixes[p] = f
	return p
}

// ambiguous reports a name that two imported files make visible.
func ambiguous(n string, hs []*File, pos diag.Pos) *diag.Error {
	return diag.Errorf(pos, "'%s' is declared in both %s and %s", n, hs[0].Path, hs[1].Path).
		Note("this file imports both; import one of them with 'as' and write 'alias.%s'", n)
}

// private reports a name of h that h does not make pub.
func (l *loader) private(h *File, n string, pos diag.Pos) *diag.Error {
	d := h.decls[n]
	e := diag.Errorf(pos, "'%s' is private to %s", n, h.Path)
	if h.ReadOnly() {
		return e.Note("only the 'pub' declarations of a file can be used by the files that import it")
	}
	what := "it"
	if d.group != n {
		what = "'" + d.group + "'"
	}
	return e.Note("mark %s 'pub' at %s to use it from other files", what, l.where(d.pos))
}

// unseen reports a name f uses but cannot see, declared in the files hs
// (none: a built-in, a local or an unknown name, left to the checker).
func (l *loader) unseen(f *File, n string, hs []*File, pos diag.Pos) *diag.Error {
	if len(hs) == 0 {
		return nil
	}
	for _, im := range f.imports {
		if im.alias == "" && im.file.Declares(n) && !im.file.Exports(n) {
			return l.private(im.file, n, pos)
		}
	}
	for _, alias := range sortedKeys(f.Aliases) {
		if g := f.Aliases[alias]; g.Exports(n) {
			return diag.Errorf(pos, "'%s' is declared in %s, which is imported as '%s'", n, g.Path, alias).
				Note("write '%s.%s'", alias, n)
		}
	}
	h := hs[0]
	for _, g := range hs {
		if g.Exports(n) {
			h = g
			break
		}
	}
	if !h.Exports(n) {
		return l.private(h, n, pos)
	}
	return diag.Errorf(pos, "'%s' is declared in %s, which this file does not import", n, h.Path).
		Note("add 'import %q' (imports are not transitive: a file sees only what it imports itself)", importPath(f, h))
}

// importPath is the path f would write to import h.
func importPath(f, h *File) string {
	switch {
	case h.Std:
		return strings.TrimSuffix(h.Path, Ext)
	case h.mod != nil && h.mod.Show != "":
		return h.mod.Path + "/" + strings.TrimSuffix(h.mod.Sub, Ext)
	}
	if !f.Std && f.Package == "" {
		if rel, err := filepath.Rel(filepath.Dir(f.Abs), h.Abs); err == nil {
			return strings.TrimSuffix(filepath.ToSlash(rel), Ext)
		}
	}
	return strings.TrimSuffix(filepath.ToSlash(h.Path), Ext)
}

// constScope gives the constants each file sees, by their spelling in
// the merged program: its own and the pub ones of the files it imports.
// A library file's 'arr(int, N)' keeps its implicit index N whatever
// constants its importers declare.
func (l *loader) constScope() map[string]map[string]bool {
	scope := map[string]map[string]bool{}
	for _, f := range l.res.Files {
		m := map[string]bool{}
		for n, d := range f.decls {
			if d.konst {
				m[f.Name(n)] = true
			}
		}
		for _, im := range f.imports {
			for n, hs := range im.file.exports {
				for _, h := range hs {
					if h.decls[n].konst {
						m[h.Name(n)] = true
					}
				}
			}
		}
		scope[l.posFile(f)] = m
	}
	return scope
}

// Lookup is the file declaring the top-level name n as file f sees it
// unqualified: f itself, or the one file among its plain imports that
// exports n. It is nil when f sees no such name or two of them.
func (f *File) Lookup(n string) *File {
	if f.Declares(n) {
		return f
	}
	var hs []*File
	for _, im := range f.imports {
		if im.alias == "" {
			for _, h := range im.file.exports[n] {
				hs = addFile(hs, h)
			}
		}
	}
	if len(hs) == 1 {
		return hs[0]
	}
	return nil
}

// ExportedBy is the file declaring the name n that f exports ('alias.n'
// in a file that imports f as alias), or nil.
func (f *File) ExportedBy(n string) *File {
	if hs := f.exports[n]; len(hs) == 1 {
		return hs[0]
	}
	return nil
}

// Visible lists the top-level names f sees unqualified, as written.
func (f *File) Visible() []string {
	seen := map[string]bool{}
	var out []string
	add := func(n string) {
		if !seen[n] {
			seen[n] = true
			out = append(out, n)
		}
	}
	for n := range f.decls {
		add(n)
	}
	for _, im := range f.imports {
		if im.alias == "" {
			for n := range im.file.exports {
				add(n)
			}
		}
	}
	sort.Strings(out)
	return out
}

// Exported lists the names f exports, as written, sorted.
func (f *File) Exported() []string {
	out := make([]string, 0, len(f.exports))
	for n := range f.exports {
		out = append(out, n)
	}
	sort.Strings(out)
	return out
}

// Written is the name n of the merged program (one of f's declarations)
// as f's source writes it: without f's prefix.
func (f *File) Written(n string) string {
	for _, p := range []string{f.Prefix, f.Hidden} {
		if p != "" {
			if rest, ok := strings.CutPrefix(n, p+"."); ok {
				return rest
			}
		}
	}
	return n
}

// PlainImports lists the files f imports without 'as'.
func (f *File) PlainImports() []*File {
	var out []*File
	for _, im := range f.imports {
		if im.alias == "" {
			out = append(out, im.file)
		}
	}
	return out
}

// ExportFiles lists the files that declare the names f exports: f
// itself and the files its 'pub import's pass on.
func (f *File) ExportFiles() []*File {
	var out []*File
	for _, n := range f.Exported() {
		for _, h := range f.exports[n] {
			out = addFile(out, h)
		}
	}
	return out
}

func sortedNames(m map[string]declInfo) []string {
	out := make([]string, 0, len(m))
	for n := range m {
		out = append(out, n)
	}
	sort.Strings(out)
	return out
}

// privateTypes reports the private types of f that its pub declarations
// name: in the signature of a function, a pub field of a record, a
// payload of an enum, a method of a trait. A file that imports f could
// not name the type of what it passes or gets. At most one error each.
func (l *loader) privateTypes(f *File) []*diag.Error {
	var errs []*diag.Error
	var what, note string // of the declaration being looked at
	done := false
	check := func(n string, pos diag.Pos) {
		if di, ok := f.decls[n]; ok && di.typ && !di.pub && !done {
			done = true
			errs = append(errs, diag.Errorf(pos, what, n).
				Note(note, n, l.where(di.pos)))
		}
	}
	about := func(w, n string) { what, note, done = w, n, false }
	var ty func(t syntax.TypeExpr)
	ret := func(r *syntax.Ret) {
		if r != nil {
			for _, t := range r.Tys {
				ty(t)
			}
		}
	}
	ty = func(t syntax.TypeExpr) {
		switch t := t.(type) {
		case *syntax.TNamed:
			if tr, ok := syntax.DynTrait(t.Name); ok {
				check(tr, t.Pos)
			} else {
				check(t.Name, t.Pos)
			}
			for _, a := range t.TypeArgs {
				ty(a)
			}
		case *syntax.TRef:
			ty(t.Inner)
		case *syntax.TArr:
			ty(t.Elem)
		case *syntax.TTuple:
			for _, e := range t.Elems {
				ty(e)
			}
		case *syntax.TFn:
			for _, p := range t.Params {
				ty(p.Ty)
			}
			ret(t.Ret)
		}
	}
	static := func(spss ...[]syntax.StaticParam) {
		for _, sps := range spss {
			for _, sp := range sps {
				check(sp.Sort, sp.Pos) // an enum, or a lone trait bound
				for _, b := range sp.Bounds {
					check(b, sp.Pos)
				}
			}
		}
	}
	signature := func(d *syntax.FnDecl) {
		static(d.TypeParams, d.StaticParams)
		for _, p := range d.Params {
			ty(p.Ty)
		}
		ret(d.Ret)
	}
	for _, d := range f.Prog.Decls {
		if d.Pub {
			name := d.Name
			about("the pub fn '"+name+"' names the private type '%s' in its signature",
				"a file that calls '"+name+"' could not name the type; mark '%s' 'pub' at %s, or keep '"+name+"' private")
			signature(d)
		}
	}
	for _, td := range f.Prog.Types {
		if !td.Pub {
			continue
		}
		about("the pub type '"+td.Name+"' names the private type '%s' in its parameters", "a file that names '"+td.Name+"' could not name that type; mark '%s' 'pub' at %s")
		static(td.TypeParams, td.Params)
		for _, fd := range td.Fields {
			if fd.Pub {
				about("the pub field '"+fd.Name+"' of '"+td.Name+"' has the private type '%s'",
					"a file that reads the field could not name its type; mark '%s' 'pub' at %s, or keep the field private")
				ty(fd.Ty)
			}
		}
	}
	for _, ed := range f.Prog.Enums {
		if !ed.Pub {
			continue
		}
		about("the pub enum '"+ed.Name+"' names the private type '%s' in its parameters", "a file that names '"+ed.Name+"' could not name that type; mark '%s' 'pub' at %s")
		static(ed.TypeParams, ed.Params)
		for _, v := range ed.Variants {
			for _, fd := range v.Fields {
				about("the payload '"+fd.Name+"' of '"+v.Name+"' in the pub enum '"+ed.Name+"' has the private type '%s'",
					"a file that matches '"+v.Name+"' could not name the type; mark '%s' 'pub' at %s, or keep the enum private")
				ty(fd.Ty)
			}
		}
	}
	for _, td := range f.Prog.Traits {
		if !td.Pub {
			continue
		}
		for _, m := range td.Methods {
			about("the method '"+m.Name+"' of the pub trait '"+td.Name+"' names the private type '%s'",
				"a file that calls the method could not name the type; mark '%s' 'pub' at %s, or keep the trait private")
			signature(m)
		}
	}
	sort.SliceStable(errs, func(i, j int) bool { return errs[i].Pos.Before(errs[j].Pos) })
	return errs
}

// SharedMethod tells whether n, in f, is a method name that several
// types or traits of the program share (spelled Owner.n): f declares
// one, or sees one through its imports.
func (f *File) SharedMethod(n string) bool {
	if f.decls[n].over {
		return true
	}
	for _, im := range f.imports {
		for _, h := range im.file.exports[n] {
			if h.decls[n].over {
				return true
			}
		}
	}
	return false
}
