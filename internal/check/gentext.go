package check

import (
	"fmt"
	"regexp"
	"slices"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/syntax"
)

// Functions that the checker writes (derive.go, exectest.go) are written
// as Tygin source. What comes from the program (a type, a clause, the
// spelling of a name) is not printed into the source but stands in it as a
// hole, T__1, E__2 or N__3, which is filled in the parsed code: nothing can
// be read differently than it was meant, and literals keep the constants
// they came from. The same source with the holes printed is what 'tygin
// emit-derive' shows.
type genText struct {
	fns   []*genFn
	types map[string]syntax.TypeExpr
	exprs map[string]syntax.Expr
	names map[string]string // holes, and the library's names, to their spelling in the program
	holes int
	// No local and no helper gets a name in taken, and no local one in
	// locals: those of the function being written, and the type parameters
	// (keep).
	taken, locals map[string]bool
	keep          []string
	// own are the names of the generator's locals, written $x in the source:
	// x, if that means nothing else.
	own map[string]string
}

// genFn is a function (or an impl block) of the source, by lines; each line
// has the place in the program that errors in it point to.
type genFn struct {
	g     *genText
	lines []string
	at    []diag.Pos
}

func (g *genText) newFn() *genFn {
	f := &genFn{g: g}
	g.fns = append(g.fns, f)
	return f
}

func (f *genFn) line(at diag.Pos, form string, args ...any) {
	f.lines = append(f.lines, ownName.ReplaceAllStringFunc(fmt.Sprintf(form, args...), func(n string) string { return f.g.loc(n[1:]) }))
	f.at = append(f.at, at)
}

var ownName = regexp.MustCompile(`\$[a-z][a-z0-9]*`)

// loc is the name of the generator's local $x.
func (g *genText) loc(x string) string {
	if g.own[x] == "" {
		n := x
		for i := 2; g.taken[n] || slices.Contains(g.keep, n); i++ {
			n = fmt.Sprintf("%s_%d", x, i)
		}
		g.own[x] = n
	}
	return g.own[x]
}

func (g *genText) hole(kind string) string {
	for {
		g.holes++
		if h := fmt.Sprintf("%s__%d", kind, g.holes); !g.locals[h] && !g.taken[h] {
			return h
		}
	}
}

var holeName = regexp.MustCompile(`\b[TEN]__[0-9]+\b`)

// ty is a hole for a type, ex for an expression, str for a literal with the
// value s, name for a top-level name as the merged program spells it.
func (g *genText) ty(t syntax.TypeExpr) string {
	h := g.hole("T")
	g.types[h] = t
	return h
}

func (g *genText) ex(e syntax.Expr) string {
	h := g.hole("E")
	g.exprs[h] = e
	return h
}

func (g *genText) str(s string) string { return g.ex(&syntax.StrE{Val: s}) }

func (g *genText) name(spelled string) string {
	for h, n := range g.names {
		if n == spelled && holeName.MatchString(h) {
			return h
		}
	}
	h := g.hole("N")
	g.names[h] = spelled
	return h
}

// fresh is want, or a name like it that means nothing else in the program.
func (g *genText) fresh(want string) string {
	n := want
	for i := 2; g.taken[n] || g.locals[n] || holeName.MatchString(n); i++ {
		n = fmt.Sprintf("%s_%d", want, i)
	}
	return n
}

// global is fresh for a function of its own: the name is taken from then on.
func (g *genText) global(want string) string {
	n := g.fresh(want)
	g.taken[n] = true
	return n
}

// local is fresh for a local of the function being written.
func (g *genText) local(want string) string {
	n := g.fresh(want)
	g.locals[n] = true
	return n
}

// reset starts another function, or a scope with other locals.
func (g *genText) reset() {
	g.locals = map[string]bool{}
	for _, n := range g.keep {
		g.locals[n] = true
	}
}

// unlocal is e with the fields' names for the locals that hold them.
func (g *genText) unlocal(e syntax.Expr, parts []part) syntax.Expr {
	return syntax.SubstNames(e, func(v *syntax.VarE) syntax.Expr {
		for _, p := range parts {
			if p.local == v.Name {
				return &syntax.VarE{Node: v.Node, Name: p.name}
			}
		}
		return nil
	})
}

// decls parses the source and fills its holes.
func (g *genText) decls() []*syntax.FnDecl {
	var lines []string
	var at []diag.Pos
	for _, f := range g.fns {
		lines, at = append(lines, f.lines...), append(at, f.at...)
	}
	src := strings.Join(lines, "\n")
	prog, err := syntax.ParseGenerated(src, func(line int) diag.Pos { return at[min(line, len(at))-1] })
	if err != nil {
		panic("check: generated source: " + err.Msg + "\n" + src)
	}
	syntax.Rename(prog, syntax.Hooks{Name: func(n string, _ diag.Pos) string {
		if s, ok := g.names[n]; ok {
			return s
		}
		return n
	}})
	out := make([]*syntax.FnDecl, len(prog.Decls))
	for i, d := range prog.Decls {
		out[i] = syntax.Fill(d, g.types, g.exprs)
	}
	return out
}

// source is the source with its holes printed. show gives the way a file
// writes a top-level name.
func (g *genText) source(show func(spelled string) string) string {
	var fns []string
	for _, f := range g.fns {
		fns = append(fns, strings.Join(f.lines, "\n"))
	}
	// Names first, the library's among them: what T and E holes hold may have
	// words that are spelled like these.
	src := wordName.ReplaceAllStringFunc(strings.Join(fns, "\n\n"), func(w string) string {
		if s, ok := g.names[w]; ok {
			return show(s)
		}
		return w
	})
	return holeName.ReplaceAllStringFunc(src, func(h string) string {
		if t := g.types[h]; t != nil {
			return format.TypeString(renameType(t, show))
		}
		if e := g.exprs[h]; e != nil {
			return format.ExprString(renameExpr(e, show))
		}
		return h // a field of the program has this name
	})
}

// wordName matches a string, a field read, the head of an impl's method, the
// name of a field or parameter with its ':', or a word: only the last can be
// a top-level name.
var wordName = regexp.MustCompile(`\bfn (?:to|from)_json\b|\b\w+:|"(?:[^"\\]|\\.)*"|\.?\b[A-Za-z_][A-Za-z0-9_]*\b`)

// renameType and renameExpr copy what a hole holds with its top-level names
// as show writes them.
func renameType(t syntax.TypeExpr, show func(string) string) syntax.TypeExpr {
	return syntax.MapTypes(syntax.CloneType(t), func(x syntax.TypeExpr) syntax.TypeExpr {
		if n, ok := x.(*syntax.TNamed); ok {
			n.Name = show(n.Name)
		}
		return x
	})
}

func renameExpr(e syntax.Expr, show func(string) string) syntax.Expr {
	d := &syntax.FnDecl{Body: syntax.CloneExpr(e)}
	syntax.Rename(&syntax.Program{Decls: []*syntax.FnDecl{d}}, syntax.Hooks{Name: func(n string, _ diag.Pos) string { return show(n) }})
	return d.Body
}
