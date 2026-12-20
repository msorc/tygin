package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Borrowed arrays as arguments. An array is a struct of three words
// (length, data, room), which the calling conventions of x86-64 and arm64
// pass in memory: each call of a recursive function that borrows one
// would copy it. The callee never grows a borrowed array, so it needs two
// words, and those go in registers. A function f that borrows arrays is
// compiled as tlv_f, which takes the two words of each; f itself is an
// inline function that calls it, so every caller keeps the types of the
// source.
//
// The data pointers of tlv_f are 'restrict', and so are its pointers to
// borrowed records: while f runs, what it reaches through one of them and
// writes, it reaches through no other. That is a rule of the language, not a
// guess: a call that lends overlapping places is an error if the callee may
// write one (check/slots.go noOverlap, check/view.go for slices), nothing may
// be both moved and lent, and no closure captures an array that is lent.
// Without it a C compiler reloads after every store of a byte, and gcc -O2
// does not vectorize a loop from one array to another.
//
// With gcc only where it helps. gcc splits arrays of a static function by
// itself (-fipa-sra), and the wrapper changed what it inlines for the worse
// (16% on a recursive walk). So there f is tlv_f only if it has leaf calls
// (leaf.go, where gcc does not split them), takes large records (bigrec.go),
// or loops over two things that may not overlap.

// viewRT is the runtime type of the array or text a parameter of type t
// borrows, or nil when t is something else.
func (g *gen) viewRT(t syntax.TypeExpr) *syntax.RType {
	r, ok := t.(*syntax.TRef)
	if !ok {
		return nil
	}
	if rt := g.surfRT(r.Inner); rt.Kind == syntax.RArr {
		return rt
	}
	return nil
}

// elemC is the C type of the elements of an array or text of type rt.
func (g *gen) elemC(rt *syntax.RType) string {
	if rt.Elem.Kind == syntax.RByte {
		return "uint8_t"
	}
	return g.stype(rt.Elem)
}

// viewed reports whether d is compiled as tlv_d. With -g it is not: the
// wrapper would be a frame of its own in every backtrace.
func (g *gen) viewed(d *syntax.FnDecl) bool {
	if d.Extern || g.debug {
		return false
	}
	for _, p := range d.Params {
		if rt := g.viewRT(p.Ty); rt != nil && rt.Elem.Kind != syntax.RByte {
			return true // a text has two words anyway
		}
	}
	return g.bigRecs(d)
}

// viewBoth reports whether tlv_d is used with gcc too.
func (g *gen) viewBoth(d *syntax.FnDecl) bool {
	return g.leaves[d] != nil || g.bigRecs(d) || g.apart(d)
}

// apart reports whether d has a loop and two parameters or more that point
// to memory, an array among them, so that 'restrict' tells gcc something.
func (g *gen) apart(d *syntax.FnDecl) bool {
	if d.Body == nil || !g.viewed(d) {
		return false
	}
	n := 0
	for _, p := range d.Params {
		if g.viewRT(p.Ty) != nil || g.surfRT(p.Ty).Ref {
			n++
		}
	}
	loops := false
	if n >= 2 {
		syntax.Walk(d.Body, func(e syntax.Expr) {
			if b, ok := e.(*syntax.BlockE); ok {
				for _, s := range b.Stmts {
					switch s.(type) {
					case *syntax.ForS, *syntax.WhileS:
						loops = true
					}
				}
			}
		})
	}
	return loops
}

// viewHeader is header for tlv_d, and the declarations that open its
// body: the arrays themselves, under the names the body uses.
func (g *gen) viewHeader(d *syntax.FnDecl) (h, unview string) {
	var ps []string
	g.env = nil
	for i, p := range d.Params {
		rt := g.surfRT(p.Ty)
		c := g.param(p.Name, rt)
		switch vt := g.viewRT(p.Ty); {
		case vt != nil:
			ps = append(ps, fmt.Sprintf("int64_t n%d, %s *restrict b%d", i, g.elemC(vt), i))
			unview += fmt.Sprintf("\t%s %s = { n%d, b%d };\n", g.ctype(vt), c, i, i)
		case g.bigRecs(d) && g.byAddress(d, p.Ty):
			ps = append(ps, fmt.Sprintf("const %s *b%d", g.ctype(rt), i))
			unview += fmt.Sprintf("\t%s %s = *b%d;\n", g.ctype(rt), c, i)
		case rt.Ref:
			ps = append(ps, g.ctype(rt)+" restrict "+strings.Trim(c, "(*)"))
		default:
			ps = append(ps, g.ctype(rt)+" "+c)
		}
	}
	return fmt.Sprintf("static %s tlv_%s(%s)", g.retType(d), cname(d), strings.Join(ps, ", ")), unview
}

// byViews is the prototype of tlv_d and the definition of d that calls it.
func (g *gen) byViews(d *syntax.FnDecl) string {
	var ps, full, args []string
	for i, p := range d.Params {
		ct := g.ptype(p.Ty)
		a := fmt.Sprintf("a%d", i)
		full = append(full, ct+" "+a)
		if rt := g.viewRT(p.Ty); rt != nil {
			ct = "int64_t, " + g.elemC(rt) + " *restrict"
			a = fmt.Sprintf("%s.len, %s.data", a, a)
		} else if g.bigRecs(d) && g.byAddress(d, p.Ty) {
			ct, a = "const "+ct+" *", "&"+a
		}
		ps = append(ps, ct)
		args = append(args, a)
	}
	return fmt.Sprintf("static %s tlv_%s(%s);\nstatic inline __attribute__((unused, always_inline)) %s %s(%s) { return tlv_%s(%s); }\n",
		g.retType(d), cname(d), strings.Join(ps, ", "), g.retType(d), cname(d), strings.Join(full, ", "), cname(d), strings.Join(args, ", "))
}
