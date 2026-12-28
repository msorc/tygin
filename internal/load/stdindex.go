package load

import (
	"fmt"
	"os"
	"regexp"
	"sync"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/names"
	"github.com/msorc/tygin/internal/syntax"
)

// stdNames is the index of the pub names of std, built once per value of
// $TYGIN_STD.
var stdNames struct {
	sync.Mutex
	dir   string
	built bool
	byN   map[string][]string // name -> modules (sorted) that declare it pub
	cands []names.Cand        // the same declarations, with their signatures
}

// StdModuleSource reads the source of the std module mod ("vec").
func StdModuleSource(mod string) (string, error) {
	b, _, err := readStd(mod+Ext, syntax.Import{Path: StdPath + "/" + mod}, Options{})
	if err != nil {
		return "", err
	}
	return string(b), nil
}

// PubNames lists the names a parsed file declares pub for other files:
// functions (also those of impl blocks), types, enums and their
// variants, traits and their methods, constants and extern types.
func PubNames(prog *syntax.Program) []string {
	var out []string
	for _, it := range prog.Items {
		switch {
		case it.Fn != nil && it.Fn.Pub:
			out = append(out, it.Fn.Name)
		case it.Impl != nil:
			for _, d := range it.Impl.Fns {
				if d.Pub && it.Impl.Trait == "" {
					out = append(out, d.Name)
				}
			}
		case it.Trait != nil && it.Trait.Pub:
			out = append(out, it.Trait.Name)
			for _, d := range it.Trait.Methods {
				out = append(out, d.Name)
			}
		case it.Type != nil && it.Type.Pub:
			out = append(out, it.Type.Name)
		case it.Enum != nil && it.Enum.Pub:
			out = append(out, it.Enum.Name)
			for _, v := range it.Enum.Variants {
				out = append(out, v.Name)
			}
		case it.Const != nil && it.Const.Pub:
			out = append(out, it.Const.Name)
		case it.Extern != nil && it.Extern.Pub:
			out = append(out, it.Extern.Name)
		}
	}
	return out
}

func stdIndex() (map[string][]string, []names.Cand) {
	stdNames.Lock()
	defer stdNames.Unlock()
	dir := os.Getenv("TYGIN_STD")
	if stdNames.built && stdNames.dir == dir {
		return stdNames.byN, stdNames.cands
	}
	var cands []names.Cand
	byN := map[string][]string{}
	for _, mod := range StdModules() {
		src, err := StdModuleSource(mod)
		if err != nil {
			continue
		}
		prog, perr := syntax.ParseFile("", src)
		if perr != nil || prog == nil {
			continue
		}
		cands = append(cands, declCands(prog, mod, false, func(n string, pub bool) (string, bool) { return n, pub })...)
		seen := map[string]bool{}
		for _, n := range PubNames(prog) {
			if !seen[n] {
				seen[n] = true
				byN[n] = append(byN[n], mod)
			}
		}
	}
	stdNames.dir, stdNames.built, stdNames.byN, stdNames.cands = dir, true, byN, cands
	return byN, cands
}

var noImplRe = regexp.MustCompile(`there is no 'impl ([^ ']+) for `)

// traitHint is the note for an error that asks for an impl of a trait
// that the file it is in does not import, or "".
func (r *Result) traitHint(e *diag.Error) string {
	for _, note := range e.Notes {
		m := noImplRe.FindStringSubmatch(note)
		if m == nil {
			continue
		}
		f := r.File(e.Pos.File)
		for _, h := range r.Files {
			n := h.Written(m[1])
			if h == f || h.Name(n) != m[1] || !h.Exports(n) || !isTrait(h, m[1]) {
				continue
			}
			for _, im := range f.imports {
				if im.file.ExportedBy(n) == h {
					return ""
				}
			}
			return fmt.Sprintf("'%s' is declared in %s, which this file does not import: to write the impl, add import %q", n, h.Path, importPath(f, h))
		}
	}
	return ""
}

// sees tells whether f declares or imports (plain) the name n.
func (f *File) sees(n string) bool {
	if f.Declares(n) {
		return true
	}
	for _, im := range f.imports {
		if im.alias == "" && im.file.Exports(n) {
			return true
		}
	}
	return false
}
