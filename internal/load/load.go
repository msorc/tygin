// Package load reads a Tygin program made of several files.
//
// A file may start with 'import "path"' lines. Each path is relative to
// the directory of the importing file (or absolute), and the ".tygin"
// extension may be left out. An import brings in every top-level
// declaration of that file and, transitively, of the files it imports.
// Each file is loaded once however often it is imported, import cycles
// are errors, and a name declared in two different files is an error
// that shows both places.
//
// The loader merges all files into one syntax.Program, imported files
// first (in dependency order), so the checker and the code generator see
// a single program. Positions in the root file have an empty File; in
// imported files File is the file's path, so diagnostics name the file.
package load

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/syntax"
)

// Ext is the extension of Tygin source files.
const Ext = ".tygin"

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
}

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
	l := &loader{opt: opt, res: &Result{}, byAbs: map[string]*File{}, active: map[string]bool{}}
	root := &File{Path: path, Abs: abs, Src: src}
	l.res.Root = root
	if err := l.visit(root, diag.Pos{}); err != nil {
		return l.res, err
	}
	if err := l.duplicates(); err != nil {
		return l.res, err
	}
	merged := &syntax.Program{}
	for _, f := range l.res.Files {
		merged.Enums = append(merged.Enums, f.Prog.Enums...)
		merged.Types = append(merged.Types, f.Prog.Types...)
		merged.Decls = append(merged.Decls, f.Prog.Decls...)
		merged.Items = append(merged.Items, f.Prog.Items...)
	}
	l.res.Prog = merged
	return l.res, nil
}

type loader struct {
	opt    Options
	res    *Result
	byAbs  map[string]*File
	active map[string]bool // files on the current import path
	stack  []*File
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
		if !filepath.IsAbs(p) {
			p = filepath.Join(filepath.Dir(f.Path), p)
		}
		abs, _ := filepath.Abs(p)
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
		if _, done := l.byAbs[abs]; done {
			continue
		}
		src, rerr := readFile(l.opt, p)
		if rerr != nil {
			return diag.Errorf(im.Pos, "cannot find imported file %q", im.Path).
				Note("looked for %s (%v); import paths are relative to the importing file's directory", p, unwrap(rerr))
		}
		nf := &File{Path: p, Abs: abs, Src: string(src), Via: v}
		if err := l.visit(nf, v); err != nil {
			return err
		}
	}
	l.res.Files = append(l.res.Files, f)
	return nil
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
					Note("top-level names are shared by all imported files; rename one of them")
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
			case it.Fn != nil:
				err = add(it.Fn.Name, it.Fn.Pos)
			case it.Impl != nil:
				for _, d := range it.Impl.Fns {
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
