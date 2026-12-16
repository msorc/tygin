// Package load reads a Tygin program made of several files.
//
// A file may start with 'import "path"' lines. Each path is relative to
// the directory of the importing file (or absolute), and the ".tgn"
// extension may be left out. An import brings in every top-level
// declaration of that file and, transitively, of the files it imports.
// Each file is loaded once however often it is imported, import cycles
// are errors, and a name declared in two different files is an error
// that shows both places.
//
// 'import "path" as m' imports qualified: the importer writes m.f, m.T
// and m.V, and nothing of the file is visible unqualified. The parser
// joins 'm . f' into the identifier "m.f"; the loader then renames the
// file's own declarations, and every reference to them inside it, to
// "m.f" (syntax.Rename), so the checker sees one namespace with
// qualified names in it. A file has one qualified prefix: the first
// alias it is imported under (made unique if two files would share
// it). Other aliases of the same file are rewritten to that prefix. A
// file cannot be imported both with and without 'as'.
//
// An import path starting with "std/" names a module of the standard
// library ('import "std/vec"'), whatever the importing file's
// directory is. The module comes from the copy embedded in the binary
// (package std), or from the directory $TYGIN_STD when that is set.
// Std files show up in diagnostics as "std/vec.tgn", and import each
// other by plain names ('import "hash"' inside std/hashmap.tgn).
//
// An import path whose first element contains a dot
// ('import "github.com/user/repo/sub/file"') names a file of a versioned
// package (package pkg): the loader finds the project's tygin.pkg by
// walking up from the root file's directory, resolves the path through
// it and its tygin.lock to the read-only module cache (or to the
// directory of a 'replace' line), and checks the package's content hash
// against the lock file. It never fetches. Files of a cached package
// show up in diagnostics as "github.com/user/repo@v1.2.0/sub/file.tgn";
// their relative imports stay inside the package.
//
// The loader merges all files into one syntax.Program, imported files
// first (in dependency order), so the checker and the code generator see
// a single program. Positions in the root file have an empty File; in
// imported files File is the file's path, so diagnostics name the file.
package load

import (
	"fmt"
	"os"
	"path"
	"path/filepath"
	"sort"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/pkg"
	"github.com/misha/tygin/internal/syntax"
	"github.com/misha/tygin/std"
)

// Ext is the extension of Tygin source files.
const Ext = ".tgn"

// StdPath is the directory name of standard library files in diagnostics
// and in import paths.
const StdPath = "std"

// readStd reads the std module file name ("vec.tgn"): from $TYGIN_STD if
// set, else from the embedded library. disk is the real path in the
// first case.
func readStd(name string, im syntax.Import) (src []byte, disk string, err *diag.Error) {
	mod := strings.TrimSuffix(name, Ext)
	if mod == "" || strings.ContainsAny(mod, "/\\") || strings.HasPrefix(mod, ".") {
		return nil, "", diag.Errorf(im.Pos, "malformed standard library import %q", im.Path).
			Note("write import \"std/<module>\", one of: %s", strings.Join(StdModules(), ", "))
	}
	if dir := os.Getenv("TYGIN_STD"); dir != "" {
		disk = filepath.Join(dir, name)
		b, rerr := os.ReadFile(disk)
		if rerr == nil {
			return b, disk, nil
		}
		return nil, "", diag.Errorf(im.Pos, "unknown standard library module %q", mod).
			Note("looked for %s (%v) because TYGIN_STD is set; available: %s", disk, unwrap(rerr), strings.Join(StdModules(), ", "))
	}
	b, rerr := std.FS.ReadFile(name)
	if rerr != nil {
		return nil, "", diag.Errorf(im.Pos, "unknown standard library module %q", mod).
			Note("available: %s", strings.Join(StdModules(), ", "))
	}
	return b, "", nil
}

// StdModules lists the module names of the standard library
// ($TYGIN_STD's directory when set), sorted.
func StdModules() []string {
	var names []string
	if dir := os.Getenv("TYGIN_STD"); dir != "" {
		es, _ := os.ReadDir(dir)
		for _, e := range es {
			if n := e.Name(); !e.IsDir() && strings.HasSuffix(n, Ext) {
				names = append(names, strings.TrimSuffix(n, Ext))
			}
		}
	} else {
		es, _ := std.FS.ReadDir(".")
		for _, e := range es {
			if n := e.Name(); strings.HasSuffix(n, Ext) {
				names = append(names, strings.TrimSuffix(n, Ext))
			}
		}
	}
	sort.Strings(names)
	return names
}

// Options configures Load.
type Options struct {
	// ReadFile reads a source file; os.ReadFile when nil. The language
	// server passes one that prefers unsaved editor buffers.
	ReadFile func(path string) ([]byte, error)
}

// File is one source file of a program.
type File struct {
	Path string // as shown in diagnostics: joined onto the importer's directory
	Abs  string // absolute, cleaned path: the file's identity
	Src  string
	Prog *syntax.Program // this file alone, with comments and layout
	// Via is the position, in the root file, of the import through which
	// this file was first reached (zero for the root itself).
	Via diag.Pos
	// Std marks a standard library file ("std/vec.tgn"). Disk is its
	// real path when it was read from $TYGIN_STD, "" when embedded.
	Std  bool
	Disk string
	// Package is "PATH@VERSION" for a file of a package in the module
	// cache (Path is then that prefix and the file's path in the
	// package, Disk the file in the cache). Such files, like std ones,
	// are read-only.
	Package string
	// Prefix is set for a file imported with 'as': its declarations are
	// named Prefix + "." + name.
	Prefix string
	// Aliases are this file's qualified imports, by the name after 'as'.
	Aliases map[string]*File

	mod    *pkg.Resolved   // the package of a cached or replaced file (Sub: this file)
	plain  bool            // imported without 'as' somewhere
	viaPos diag.Pos        // the import that first set plain or Prefix
	names  map[string]bool // top-level names as written
	uses   []*File         // the files it imports
}

// ReadOnly tells whether the file is a standard library or cached
// package file, which tools must not edit.
func (f *File) ReadOnly() bool { return f.Std || f.Package != "" }

// Result is a loaded program.
type Result struct {
	Prog  *syntax.Program // all files merged; nil if loading failed
	Root  *File
	Files []*File // dependency order: every file after the files it imports; root last

	all []*File // every file read, also when loading failed
}

// Load reads the program rooted at path. On error the result still
// holds the files read so far, so the error can be rendered.
func Load(path string, opt Options) (*Result, *diag.Error) {
	src, err := readFile(opt, path)
	if err != nil {
		return &Result{Root: &File{Path: path}}, diag.Errorf(diag.Pos{Line: 1, Col: 1}, "cannot read %s: %v", path, unwrap(err))
	}
	return LoadSource(path, string(src), opt)
}

// LoadSource is Load with the root file's text given.
func LoadSource(path, src string, opt Options) (*Result, *diag.Error) {
	abs, _ := filepath.Abs(path)
	l := &loader{opt: opt, res: &Result{}, byAbs: map[string]*File{}, active: map[string]bool{}, prefixes: map[string]*File{}, rootDir: filepath.Dir(abs)}
	root := &File{Path: path, Abs: abs, Src: src}
	l.res.Root = root
	if err := l.visit(root, diag.Pos{}); err != nil {
		return l.res, err
	}
	if err := l.qualify(); err != nil {
		return l.res, err
	}
	if err := l.duplicates(); err != nil {
		return l.res, err
	}
	merged := &syntax.Program{}
	linked := map[string]bool{}
	for _, f := range l.res.Files {
		if f.Prog.Overflow != "" {
			if merged.OverflowFiles == nil {
				merged.OverflowFiles = map[string]string{}
			}
			merged.OverflowFiles[l.posFile(f)] = f.Prog.Overflow
		}
		if f.Prog.Checked {
			markChecked(f.Prog.Decls)
		}
		merged.Enums = append(merged.Enums, f.Prog.Enums...)
		merged.Types = append(merged.Types, f.Prog.Types...)
		merged.Decls = append(merged.Decls, f.Prog.Decls...)
		merged.Externs = append(merged.Externs, f.Prog.Externs...)
		merged.Traits = append(merged.Traits, f.Prog.Traits...)
		merged.Consts = append(merged.Consts, f.Prog.Consts...)
		merged.Operators = append(merged.Operators, f.Prog.Operators...)
		merged.AssocBinds = append(merged.AssocBinds, f.Prog.AssocBinds...)
		merged.Items = append(merged.Items, f.Prog.Items...)
		for _, ln := range f.Prog.Links {
			r, err := l.resolveLink(f, ln)
			if err != nil {
				return l.res, err
			}
			if !linked[r.Path] {
				linked[r.Path] = true
				merged.Links = append(merged.Links, r)
			}
		}
	}
	if len(merged.Consts) > 0 {
		merged.ConstScope = l.constScope()
	}
	l.res.Prog = merged
	return l.res, nil
}

// constScope gives the constants each file sees: its own and those of
// the files it imports, directly or not. A library file's 'arr(int, N)'
// keeps its implicit index N whatever constants its importers declare.
func (l *loader) constScope() map[string]map[string]bool {
	scope := map[string]map[string]bool{}
	for _, f := range l.res.Files { // imported files first
		m := map[string]bool{}
		for _, cd := range f.Prog.Consts {
			m[cd.Name] = true
		}
		for _, g := range f.uses {
			for n := range scope[l.posFile(g)] {
				m[n] = true
			}
		}
		scope[l.posFile(f)] = m
	}
	return scope
}

// resolveLink resolves the path of a 'link "file.c"' line against the
// directory of its file and checks that the file exists. A library
// name ('link "m"') is kept as it is: the C compiler finds it.
func (l *loader) resolveLink(f *File, ln syntax.Link) (syntax.Link, *diag.Error) {
	if !ln.IsFile() {
		return ln, nil
	}
	p := ln.Path
	if !filepath.IsAbs(p) {
		base := f.Path
		if f.Disk != "" {
			base = f.Disk
		}
		p = filepath.Join(filepath.Dir(base), p)
	}
	if _, err := os.Stat(p); err != nil { // C files are on disk, never editor buffers
		return ln, diag.Errorf(ln.Pos, "cannot find the C file %q to link", ln.Path).
			Note("looked for %s (%v); link paths are relative to the directory of the file that names them", p, unwrap(err))
	}
	return syntax.Link{Path: p, Pos: ln.Pos}, nil
}

type loader struct {
	opt      Options
	res      *Result
	byAbs    map[string]*File
	active   map[string]bool // files on the current import path
	stack    []*File
	prefixes map[string]*File // qualified prefixes in use

	rootDir  string       // directory of the root file: the manifest is searched from there
	proj     *pkg.Project // the project's manifest and lock, once looked up
	projDone bool
}

func readFile(opt Options, path string) ([]byte, error) {
	if opt.ReadFile != nil {
		return opt.ReadFile(path)
	}
	return os.ReadFile(path)
}

func unwrap(err error) error {
	if pe, ok := err.(*os.PathError); ok {
		return pe.Err
	}
	return err
}

// posFile is the File value of positions in f.
func (l *loader) posFile(f *File) string {
	if f == l.res.Root {
		return ""
	}
	return f.Path
}

// visit parses f (whose Src is set) and loads its imports first.
func (l *loader) visit(f *File, via diag.Pos) *diag.Error {
	prog, err := syntax.ParseFile(l.posFile(f), f.Src)
	l.byAbs[f.Abs] = f
	l.res.all = append(l.res.all, f)
	if err != nil {
		l.res.Files = append(l.res.Files, f)
		return err
	}
	f.Prog = prog
	l.active[f.Abs] = true
	l.stack = append(l.stack, f)
	defer func() {
		l.active[f.Abs] = false
		l.stack = l.stack[:len(l.stack)-1]
	}()
	for _, im := range prog.Imports {
		p := im.Path
		if filepath.Ext(p) != Ext {
			p += Ext
		}
		var sname string // module file name when this is a std import
		if rest, ok := strings.CutPrefix(filepath.ToSlash(p), StdPath+"/"); ok && !filepath.IsAbs(p) {
			sname = rest
		} else if f.Std && !filepath.IsAbs(p) {
			sname = filepath.ToSlash(filepath.Clean(p))
		}
		var abs, disk, pkgName string
		var mod, rp *pkg.Resolved
		if sname == "" {
			var derr *diag.Error
			if rp, derr = l.pkgImport(f, im); derr != nil {
				return derr
			}
		}
		switch {
		case sname != "":
			p, abs = StdPath+"/"+sname, "std:"+sname
		case rp != nil:
			p, abs, disk, pkgName, mod = l.pkgFile(rp)
		case f.mod != nil && f.mod.Show != "" && !filepath.IsAbs(p):
			// a relative import inside a cached package stays inside it
			sub := path.Join(path.Dir(f.mod.Sub), filepath.ToSlash(p))
			if sub == ".." || strings.HasPrefix(sub, "../") {
				return diag.Errorf(im.Pos, "the import %q leaves the package %s", im.Path, f.mod.Path).
					Note("a package's files import each other by paths inside the package")
			}
			r := *f.mod
			r.Sub = sub
			p, abs, disk, pkgName, mod = l.pkgFile(&r)
		default:
			if !filepath.IsAbs(p) {
				p = filepath.Join(filepath.Dir(f.Path), p)
			}
			abs, _ = filepath.Abs(p)
			if f.mod != nil { // a relative import in a replaced package
				r := *f.mod
				if rel, err := filepath.Rel(r.Dir, abs); err == nil {
					r.Sub = filepath.ToSlash(rel)
				}
				mod = &r
			}
		}
		v := via
		if f == l.res.Root {
			v = im.Pos
		}
		if l.active[abs] {
			var chain []string
			start := 0
			for i, s := range l.stack {
				if s.Abs == abs {
					start = i
				}
			}
			for _, s := range l.stack[start:] {
				chain = append(chain, s.Path)
			}
			chain = append(chain, l.byAbs[abs].Path)
			return diag.Errorf(im.Pos, "import cycle: %s", strings.Join(chain, " imports ")).
				Note("files cannot import each other; move the shared declarations into a file both can import")
		}
		if im.Alias != "" {
			if f.Aliases == nil {
				f.Aliases = map[string]*File{}
			}
			if prev, dup := f.Aliases[im.Alias]; dup && prev.Abs != abs {
				return diag.Errorf(im.Pos, "the import name '%s' is used twice", im.Alias).
					Note("'%s' already names %s; pick another name after 'as'", im.Alias, prev.Path)
			}
		}
		nf, done := l.byAbs[abs]
		if !done {
			var src []byte
			var rerr error
			if sname != "" {
				var derr *diag.Error
				if src, disk, derr = readStd(sname, im); derr != nil {
					return derr
				}
			} else if disk != "" {
				src, rerr = readFile(l.opt, disk)
			} else {
				src, rerr = readFile(l.opt, p)
			}
			if rerr != nil {
				if mod != nil {
					at := p
					if disk != "" {
						at = disk
					}
					return diag.Errorf(im.Pos, "cannot find imported file %q", im.Path).
						Note("the package %s has no file %s (looked for %s: %v)", mod.Path, mod.Sub, at, unwrap(rerr))
				}
				return diag.Errorf(im.Pos, "cannot find imported file %q", im.Path).
					Note("looked for %s (%v); import paths are relative to the importing file's directory", p, unwrap(rerr))
			}
			nf = &File{Path: p, Abs: abs, Src: string(src), Via: v, Std: sname != "", Disk: disk, Package: pkgName, mod: mod}
		}
		if err := l.mode(nf, im); err != nil {
			return err
		}
		if im.Alias != "" {
			f.Aliases[im.Alias] = nf
		}
		f.uses = append(f.uses, nf)
		if done {
			continue
		}
		if err := l.visit(nf, v); err != nil {
			return err
		}
	}
	l.res.Files = append(l.res.Files, f)
	return nil
}

// project finds and opens the manifest above the root file's directory,
// once (nil when there is none).
func (l *loader) project() (*pkg.Project, *diag.Error) {
	if l.projDone {
		return l.proj, nil
	}
	l.projDone = true
	exists := func(p string) bool {
		_, err := readFile(l.opt, p)
		return err == nil
	}
	mf := pkg.FindManifest(l.rootDir, exists)
	if mf == "" {
		return nil, nil
	}
	proj, err := pkg.OpenProject(mf, func(p string) ([]byte, error) { return readFile(l.opt, p) })
	if err != nil {
		return nil, l.pkgErr(err, diag.Pos{})
	}
	l.proj = proj
	return proj, nil
}

// pkgErr turns a package error into a diagnostic: at its line of a
// manifest or lock file (which is then rendered with its source), else
// at the import.
func (l *loader) pkgErr(e *pkg.Error, at diag.Pos) *diag.Error {
	pos := at
	msg := e.Msg
	if e.File != "" && e.Line > 0 {
		show := l.show(e.File)
		src, _ := readFile(l.opt, e.File)
		l.res.all = append(l.res.all, &File{Path: show, Abs: e.File, Src: string(src)})
		pos = diag.Pos{File: show, Line: e.Line, Col: 1}
	} else if e.File != "" {
		msg = l.show(e.File) + ": " + msg
	}
	d := &diag.Error{Pos: pos, Msg: msg}
	for _, n := range e.Notes {
		d.Note("%s", n)
	}
	return d
}

// show names a file on disk in diagnostics: relative to the working
// directory when the root file was named relatively.
func (l *loader) show(disk string) string {
	if filepath.IsAbs(l.res.Root.Path) {
		return disk
	}
	if wd, err := os.Getwd(); err == nil {
		if r, err := filepath.Rel(wd, disk); err == nil {
			return r
		}
	}
	return disk
}

// pkgImport resolves an import of a package file through the project's
// manifest. It returns nil for an ordinary relative import (also for a
// path that looks like a package but names an existing relative file
// that no package of the project covers).
func (l *loader) pkgImport(f *File, im syntax.Import) (*pkg.Resolved, *diag.Error) {
	if f.Std || !pkg.LooksLikePackage(im.Path) {
		return nil, nil
	}
	proj, err := l.project()
	if err != nil {
		return nil, err
	}
	if proj != nil {
		r, perr := proj.Resolve(im.Path, f.mod == nil)
		if perr != nil {
			return nil, l.pkgErr(perr, im.Pos)
		}
		if r != nil {
			return r, nil
		}
	}
	// no package of the project: a relative file of that name is fine
	rel := im.Path
	if filepath.Ext(rel) != Ext {
		rel += Ext
	}
	if f.Disk != "" {
		rel = filepath.Join(filepath.Dir(f.Disk), rel)
	} else {
		rel = filepath.Join(filepath.Dir(f.Path), rel)
	}
	if _, rerr := readFile(l.opt, rel); rerr == nil {
		return nil, nil
	}
	guess := im.Path
	if parts := strings.Split(guess, "/"); len(parts) > 3 {
		guess = strings.Join(parts[:3], "/")
	}
	if proj == nil {
		return nil, diag.Errorf(im.Pos, "no package provides %q: there is no %s", im.Path, pkg.ManifestName).
			Note("looked in %s and every directory above it", l.rootDir).
			Note("a path starting with a host name is a package import; create a manifest with 'tygin pkg init', then run 'tygin pkg get %s'", guess)
	}
	return nil, diag.Errorf(im.Pos, "no package required by %s provides %q", l.show(proj.Manifest.File), im.Path).
		Note("add the package with 'tygin pkg get %s' (or a 'replace %s => DIR' line)", guess, guess)
}

// pkgFile gives the path, identity, disk path, package name and package
// of a file resolved inside a package.
func (l *loader) pkgFile(r *pkg.Resolved) (p, abs, disk, name string, mod *pkg.Resolved) {
	d := filepath.Join(r.Dir, filepath.FromSlash(r.Sub))
	abs, _ = filepath.Abs(d)
	if r.Show == "" {
		// a local directory: the project itself or a 'replace'
		var m *pkg.Resolved
		if l.proj == nil || r.Path != l.proj.Manifest.Name {
			m = r
		}
		return l.show(abs), abs, "", "", m
	}
	return r.Show + "/" + r.Sub, abs, abs, r.Show, r
}

// mode records how nf is imported by im: plainly, or qualified under
// a prefix. One file cannot be both.
func (l *loader) mode(nf *File, im syntax.Import) *diag.Error {
	if (im.Alias == "" && nf.Prefix != "") || (im.Alias != "" && nf.plain) {
		return diag.Errorf(im.Pos, "%s is imported both with and without 'as'", nf.Path).
			Note("the other import is at %s", l.where(nf.viaPos)).
			Note("a file's declarations are either shared by all files or qualified; import it the same way everywhere")
	}
	if im.Alias == "" {
		if !nf.plain {
			nf.plain, nf.viaPos = true, im.Pos
		}
		return nil
	}
	if nf.Prefix == "" {
		p := im.Alias
		for n := 2; l.prefixes[p] != nil; n++ {
			p = fmt.Sprintf("%s%d", im.Alias, n)
		}
		l.prefixes[p] = nf
		nf.Prefix, nf.viaPos = p, im.Pos
	}
	return nil
}

// where formats a position with the path of its file.
func (l *loader) where(p diag.Pos) string {
	path := l.res.Root.Path
	if p.File != "" {
		path = p.File
	}
	return fmt.Sprintf("%s:%d:%d", path, p.Line, p.Col)
}

// topNames lists the top-level names a file declares.
func topNames(prog *syntax.Program) map[string]bool {
	m := map[string]bool{}
	for _, ed := range prog.Enums {
		m[ed.Name] = true
		for _, v := range ed.Variants {
			m[v.Name] = true
		}
	}
	for _, td := range prog.Types {
		m[td.Name] = true
	}
	for _, d := range prog.Decls {
		if d.For == nil { // impl methods are found through their trait
			m[d.Name] = true
		}
	}
	for _, xd := range prog.Externs {
		m[xd.Name] = true
	}
	for _, cd := range prog.Consts {
		m[cd.Name] = true
	}
	for _, td := range prog.Traits {
		m[td.Name] = true
		for _, d := range td.Methods {
			m[d.Name] = true
		}
	}
	return m
}

// qualify renames the declarations of files imported with 'as' and
// resolves every qualified name 'alias.x' to the imported file's
// prefix, reporting names the imported file does not declare.
func (l *loader) qualify() *diag.Error {
	any := false
	for _, f := range l.res.Files {
		f.names = topNames(f.Prog)
		any = any || f.Prefix != "" || len(f.Aliases) > 0
	}
	if !any {
		return nil
	}
	shared := map[string]bool{} // names visible without a prefix
	for _, f := range l.res.Files {
		if f.Prefix == "" {
			for n := range f.names {
				shared[n] = true
			}
		}
	}
	for _, f := range l.res.Files {
		var err *diag.Error
		syntax.Rename(f.Prog, func(name string, pos diag.Pos) string {
			if alias, rest, ok := strings.Cut(name, "."); ok {
				g := f.Aliases[alias]
				if g == nil {
					return name // not produced by the parser; left to the checker
				}
				if !g.names[rest] && err == nil {
					err = diag.Errorf(pos, "'%s' is not declared in %s", rest, g.Path).
						Note("'%s.' refers to the file imported as '%s'%s", alias, alias, suggest(g.names, rest))
				}
				return g.Prefix + "." + rest
			}
			if f.Prefix != "" && f.names[name] {
				return f.Prefix + "." + name
			}
			if !shared[name] && err == nil {
				for _, alias := range sortedKeys(f.Aliases) {
					if g := f.Aliases[alias]; g.names[name] {
						err = diag.Errorf(pos, "'%s' is declared in %s, which is imported as '%s'", name, g.Path, alias).
							Note("write '%s.%s'", alias, name)
						break
					}
				}
			}
			return name
		}, func(name string) string {
			// x.f(args): f may be a method; only the file's own names change.
			if f.Prefix != "" && f.names[name] {
				return f.Prefix + "." + name
			}
			return name
		})
		if err != nil {
			return err
		}
	}
	return nil
}

func sortedKeys(m map[string]*File) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

// suggest names a declaration close to want, if there is one.
func suggest(names map[string]bool, want string) string {
	best, bestD := "", 3
	for n := range names {
		if d := distance(n, want); d < bestD || (d == bestD && best != "" && n < best) {
			best, bestD = n, d
		}
	}
	if best == "" {
		return ""
	}
	return fmt.Sprintf("; did you mean '%s'?", best)
}

func distance(a, b string) int {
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

type def struct {
	file *File
	pos  diag.Pos
}

// duplicates reports a top-level name declared in two different files.
// Duplicates inside one file are left to the checker.
func (l *loader) duplicates() *diag.Error {
	seen := map[string]def{}
	for _, f := range l.res.Files {
		add := func(name string, pos diag.Pos) *diag.Error {
			if prev, ok := seen[name]; ok && prev.file != f {
				return diag.Errorf(pos, "'%s' is defined twice", name).
					Note("first definition at %s:%d:%d", prev.file.Path, prev.pos.Line, prev.pos.Col).
					Note("files imported without 'as' share their top-level names; rename one, or import with 'as'")
			}
			if _, ok := seen[name]; !ok {
				seen[name] = def{f, pos}
			}
			return nil
		}
		for _, it := range f.Prog.Items {
			var err *diag.Error
			switch {
			case it.Enum != nil:
				err = add(it.Enum.Name, it.Enum.Pos)
				for _, v := range it.Enum.Variants {
					if err == nil {
						err = add(v.Name, v.Pos)
					}
				}
			case it.Type != nil:
				err = add(it.Type.Name, it.Type.Pos)
			case it.Extern != nil:
				err = add(it.Extern.Name, it.Extern.Pos)
			case it.Fn != nil:
				err = add(it.Fn.Name, it.Fn.Pos)
			case it.Const != nil:
				err = add(it.Const.Name, it.Const.Pos)
			case it.Impl != nil && it.Impl.Trait == "":
				for _, d := range it.Impl.Fns {
					if err == nil {
						err = add(d.Name, d.Pos)
					}
				}
			case it.Trait != nil:
				err = add(it.Trait.Name, it.Trait.Pos)
				for _, d := range it.Trait.Methods {
					if err == nil {
						err = add(d.Name, d.Pos)
					}
				}
			}
			if err != nil {
				return err
			}
		}
	}
	return nil
}

// File returns the file that positions with the given File field
// belong to ("" is the root).
func (r *Result) File(name string) *File {
	if name == "" {
		return r.Root
	}
	for _, f := range r.all {
		if f.Path == name {
			return f
		}
	}
	return &File{Path: name}
}

// Render formats a diagnostic against the file it points into.
func (r *Result) Render(e *diag.Error, color bool) string {
	f := r.File(e.Pos.File)
	return diag.Render(f.Path, f.Src, e, color)
}

// String describes the files of a loaded program, for debugging.
func (r *Result) String() string {
	var parts []string
	for _, f := range r.Files {
		parts = append(parts, f.Path)
	}
	return fmt.Sprintf("program(%s)", strings.Join(parts, ", "))
}

// markChecked applies a file's 'checked' header line: every plain fn
// with a body becomes a checked fn. Trusted fns stay trusted; extern
// and convert fns, lemmas, axioms and spec fns have no runtime checks to
// add.
func markChecked(decls []*syntax.FnDecl) {
	for _, d := range decls {
		if d.Kind == syntax.KFn && d.Body != nil && !d.Extern && !d.Trusted && !d.Convert {
			d.Checked = true
		}
	}
}
