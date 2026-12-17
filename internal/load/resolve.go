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
	declared := map[string][]*File{} // name -> files declaring it
	fnFields := map[string]bool{}    // fields of function type, in any file
	for _, f := range l.res.Files {
		f.decls = fileDecls(f.Prog)
		for n := range f.decls {
			declared[n] = append(declared[n], f)
		}
		for _, td := range f.Prog.Types {
			for _, fd := range td.Fields {
				if _, ok := fd.Ty.(*syntax.TFn); ok {
					fnFields[fd.Name] = true
				}
			}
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
	// Spellings: clashing groups of files imported without 'as'.
	for _, f := range l.res.Files {
		if f == l.res.Root || f.Prefix != "" {
			continue
		}
		for n, d := range f.decls {
			if len(declared[n]) > 1 {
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
		var err *diag.Error
		fail := func(e *diag.Error) {
			if err == nil && e != nil {
				err = e
			}
		}
		// see resolves a bare name n in f: its spelling, or "" and the
		// files that make it ambiguous.
		see := func(n string) (string, []*File) {
			if f.Declares(n) {
				return f.Name(n), nil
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
				return hs[0].Name(n), nil
			}
			return "", hs
		}
		strict := func(name string, pos diag.Pos) string {
			if alias, rest, ok := strings.Cut(name, "."); ok {
				g := f.Aliases[alias]
				if g == nil {
					return name // not produced by the parser; left to the checker
				}
				hs := g.exports[rest]
				switch {
				case len(hs) == 1:
					return hs[0].Name(rest)
				case len(hs) > 1:
					fail(ambiguous(rest, hs, pos))
				case g.Declares(rest):
					fail(l.private(g, rest, pos))
				default:
					fail(diag.Errorf(pos, "'%s' is not declared in %s", rest, g.Path).
						Note("'%s.' refers to the file imported as '%s'%s", alias, alias, suggest(g.pubNames(), rest)))
				}
				return g.Name(rest)
			}
			sp, hs := see(name)
			switch {
			case sp != "":
				return sp
			case len(hs) > 1:
				fail(ambiguous(name, hs, pos))
			default:
				fail(l.unseen(f, name, declared[name], pos))
			}
			return name
		}
		soft := func(name string, pos diag.Pos) string {
			if sp, _ := see(name); sp != "" {
				return sp
			}
			return name
		}
		method := func(name string, pos diag.Pos) string {
			sp, hs := see(name)
			switch {
			case sp != "":
				return sp
			case fnFields[name]:
				return "" // no function f here: x.f(args) calls the field
			case len(hs) > 1:
				fail(ambiguous(name, hs, pos))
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
		for _, d := range f.Prog.Decls {
			if d.Pub && f != l.res.Root {
				fail(l.publicSignature(f, d))
			}
		}
		for _, n := range sortedNames(f.decls) {
			d := f.decls[n]
			for _, im := range f.imports {
				if im.alias != "" {
					continue
				}
				if h := im.file.ExportedBy(n); h != nil && h != f {
					fail(diag.Errorf(d.pos, "'%s' is also declared in %s, which this file imports", n, h.Path).
						Note("declared at %s; rename one of them, or import %s with 'as'", l.where(h.decls[n].pos), h.Path))
				}
			}
		}
		syntax.Rename(f.Prog, strict, soft, method)
		if err != nil {
			return err
		}
	}
	return nil
}

// fileDecls lists the top-level names a file declares. Duplicates inside
// one file are left to the checker.
func fileDecls(prog *syntax.Program) map[string]declInfo {
	m := map[string]declInfo{}
	add := func(n string, pub bool, pos diag.Pos, group string, konst bool) {
		if _, dup := m[n]; !dup {
			m[n] = declInfo{pub: pub, pos: pos, group: group, konst: konst}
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
		if d.For == nil { // impl methods are found through their trait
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
			add(d.Name, td.Pub, d.Pos, td.Name, false)
		}
	}
	return m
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

func (f *File) pubNames() map[string]bool {
	m := map[string]bool{}
	for n := range f.exports {
		m[n] = true
	}
	return m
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

// publicSignature reports a private type of f named in the signature of
// its pub function d: a caller could not name the type of what it
// passes or gets back.
func (l *loader) publicSignature(f *File, d *syntax.FnDecl) *diag.Error {
	var err *diag.Error
	check := func(n string, pos diag.Pos) {
		if di, ok := f.decls[n]; ok && di.typ && !di.pub && err == nil {
			err = diag.Errorf(pos, "the pub fn '%s' names the private type '%s' in its signature", d.Name, n).
				Note("a file that calls '%s' could not name the type; mark '%s' 'pub' at %s, or keep '%s' private", d.Name, n, l.where(di.pos), d.Name)
		}
	}
	var ty func(t syntax.TypeExpr)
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
			if t.Ret != nil {
				for _, r := range t.Ret.Tys {
					ty(r)
				}
			}
		}
	}
	for _, sps := range [][]syntax.StaticParam{d.TypeParams, d.StaticParams} {
		for _, sp := range sps {
			for _, b := range sp.Bounds {
				check(b, sp.Pos)
			}
		}
	}
	for _, p := range d.Params {
		ty(p.Ty)
	}
	if d.Ret != nil {
		for _, r := range d.Ret.Tys {
			ty(r)
		}
	}
	return err
}
