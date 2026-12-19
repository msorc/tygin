package load

import (
	"fmt"
	"os"
	"regexp"
	"sort"
	"strings"
	"sync"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// Hints for unknown names. When the checker reports "unknown function
// 'vec_push'" (or type, constant, variable, trait), Render adds a note:
// the std module that declares the name, so the import can be added, or
// else the closest name the file sees or std declares. The index of std
// names is built on the first unknown name only, so a program that
// checks pays nothing for it.

var unknownRe = regexp.MustCompile(`^unknown (?:function|type|constant|variable|trait|name) '([^']+)'`)

// stdNames is the index of the pub names of std, built once per value of
// $TYGIN_STD.
var stdNames struct {
	sync.Mutex
	dir   string
	built bool
	byN   map[string][]string // name -> modules (sorted) that declare it pub
}

// StdModuleSource reads the source of the std module mod ("vec").
func StdModuleSource(mod string) (string, error) {
	b, _, err := readStd(mod+Ext, syntax.Import{Path: StdPath + "/" + mod})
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

func stdIndex() map[string][]string {
	stdNames.Lock()
	defer stdNames.Unlock()
	dir := os.Getenv("TYGIN_STD")
	if stdNames.built && stdNames.dir == dir {
		return stdNames.byN
	}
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
		seen := map[string]bool{}
		for _, n := range PubNames(prog) {
			if !seen[n] {
				seen[n] = true
				byN[n] = append(byN[n], mod)
			}
		}
	}
	stdNames.dir, stdNames.built, stdNames.byN = dir, true, byN
	return byN
}

// Closest is the name of names nearest to want by edit distance (at
// most 2, at most 1 for names of up to 5 letters, none for names of up
// to 3), "" if none is close.
func Closest(names []string, want string) string {
	limit := 2
	if len(want) <= 3 {
		return ""
	} else if len(want) <= 5 {
		limit = 1
	}
	best, bestD := "", limit+1
	for _, n := range names {
		if n == want {
			continue
		}
		if d := distance(n, want); d < bestD || (d == bestD && n < best) {
			best, bestD = n, d
		}
	}
	return best
}

// Hinted is e with the hint note of an unknown name added (a copy; e
// itself when there is none). Render and the language server use it.
func (r *Result) Hinted(e *diag.Error) *diag.Error {
	if r == nil || r.Root == nil {
		return e
	}
	if h := r.hint(e); h != "" {
		c := *e
		c.Notes = append(append([]string(nil), e.Notes...), h)
		return &c
	}
	return e
}

// hint is the note for an unknown-name error e found in file f, or "".
func (r *Result) hint(e *diag.Error) string {
	m := unknownRe.FindStringSubmatch(e.Msg)
	if m == nil {
		return r.traitHint(e)
	}
	n := m[1]
	f := r.File(e.Pos.File)
	idx := stdIndex()
	if mods := idx[n]; len(mods) > 0 {
		adds := make([]string, len(mods))
		for i, mod := range mods {
			adds[i] = StdPath + "/" + mod
		}
		if len(adds) == 1 {
			return "'" + n + "' is in " + adds[0] + `: add import "` + adds[0] + `"`
		}
		q := make([]string, len(adds))
		for i, a := range adds {
			q[i] = `import "` + a + `"`
		}
		return "'" + n + "' is in " + strings.Join(adds, ", ") + ": add " + strings.Join(q, " or ")
	}
	names := f.Visible()
	for s := range idx {
		names = append(names, s)
	}
	sort.Strings(names)
	c := Closest(names, n)
	if c == "" {
		return ""
	}
	if mods := idx[c]; len(mods) > 0 && !f.sees(c) {
		return "did you mean '" + c + `'? it is in std/` + mods[0] + `: add import "std/` + mods[0] + `"`
	}
	return "did you mean '" + c + "'?"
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
