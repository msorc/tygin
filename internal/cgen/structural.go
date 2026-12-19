package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Structural '==' and print on records and enums with payloads. Each
// type that is compared or shown gets one C function, tl_eq_<T> and
// tl_show_<T>, emitted after all bodies (so only types the program uses
// pay for them) in the order of first use; a function may need others,
// which are queued. Both take their values by value (a linear enum is a
// pointer) and never free anything. A function that walks a linear enum
// follows the last field of the enum's own type in a loop, like
// tl_drop_<E>, so a long list takes no stack.

type structNeed struct {
	name string
	show bool // else: equality
	cmp  bool // the order (records only): tl_cmp_rec_<R>, -1, 0 or 1
}

// need queues the function for a type and returns its C name.
func (g *gen) need(name string, show bool) string {
	return g.needFn(structNeed{name: name, show: show})
}

func (g *gen) needFn(nd structNeed) string {
	key := nd.name
	pre := "tl_eq_"
	switch {
	case nd.show:
		key, pre = "show:"+nd.name, "tl_show_"
	case nd.cmp:
		key, pre = "cmp:"+nd.name, "tl_cmp_"
	}
	name := nd.name
	if !g.needed[key] {
		if g.needed == nil {
			g.needed = map[string]bool{}
		}
		g.needed[key] = true
		g.needList = append(g.needList, nd)
	}
	if g.recs[name] != nil {
		pre += "rec_"
	}
	return pre + cid(name)
}

// fieldless tells whether no variant of the enum has a payload.
func fieldless(ed *syntax.EnumDecl) bool {
	for _, v := range ed.Variants {
		if len(v.Fields) > 0 {
			return false
		}
	}
	return true
}

// structEq compiles a '==' that compares field by field (or texts).
func (g *gen) structEq(e *syntax.BinE) string {
	rt := e.L.Info().RT
	not := ""
	if e.Op == "!=" {
		not = "!"
	}
	if isTextRT(rt) {
		g.eqText = true
		return fmt.Sprintf("(%stl_eq_text(%s, %s))", not, g.expr(e.L), g.expr(e.R))
	}
	return fmt.Sprintf("(%s%s)", not, g.eqCall(rt, g.expr(e.L), g.expr(e.R)))
}

// eqCall is a C expression that is 1 when the values a and b of the
// record, enum or tuple type rt are equal. A tuple is compared part by
// part in place, each side evaluated once.
func (g *gen) eqCall(rt *syntax.RType, a, b string) string {
	if rt.Kind != syntax.RTup {
		return fmt.Sprintf("%s(%s, %s)", g.need(rt.Name, false), a, b)
	}
	g.counter++
	n := g.counter
	return fmt.Sprintf("({ __typeof__(%s) qa_%d = %s; __typeof__(%s) qb_%d = %s; %s; })",
		a, n, a, b, n, b, g.eqExpr(rtTypeExpr(rt), fmt.Sprintf("qa_%d", n), fmt.Sprintf("qb_%d", n)))
}

// rtTypeExpr is a type with the runtime type rt, for the walks over
// types that compare, order and show values (eqExpr, cmpExpr, showStmt).
func rtTypeExpr(rt *syntax.RType) syntax.TypeExpr {
	switch rt.Kind {
	case syntax.RBool:
		return &syntax.TBool{}
	case syntax.RStr:
		return &syntax.TStr{}
	case syntax.RFloat:
		return &syntax.TFloat{}
	case syntax.RF32:
		return &syntax.TFloat{W32: true}
	case syntax.RU64:
		return &syntax.TU64{}
	case syntax.RI128:
		return &syntax.TI128{}
	case syntax.RUnit:
		return &syntax.TUnit{}
	case syntax.RRec, syntax.REnum:
		return &syntax.TNamed{Name: rt.Name}
	case syntax.RArr:
		if rt.Elem != nil && rt.Elem.Kind == syntax.RByte {
			return &syntax.TNamed{Name: "text"}
		}
		return &syntax.TArr{Elem: rtTypeExpr(rt.Elem)}
	case syntax.RTup:
		parts := make([]syntax.TypeExpr, len(rt.Elems))
		for i, e := range rt.Elems {
			parts[i] = rtTypeExpr(e)
		}
		return &syntax.TTuple{Elems: parts}
	}
	if narrowed(rt) {
		return &syntax.TNat{Fixed: rt.Name}
	}
	return &syntax.TInt{}
}

// structOrd compiles a '<', '<=', '>' or '>=' on texts or records: the
// comparison function gives -1, 0 or 1.
func (g *gen) structOrd(e *syntax.BinE) string {
	rt := e.L.Info().RT
	fn := "tl_cmp_text"
	if rt.Kind == syntax.RTup { // part by part, in place
		g.counter++
		n := g.counter
		return fmt.Sprintf("({ __typeof__(%s) qa_%d = %s; __typeof__(%s) qb_%d = %s; %s %s 0; })",
			g.expr(e.L), n, g.expr(e.L), g.expr(e.R), n, g.expr(e.R), g.cmpExpr(rtTypeExpr(rt), fmt.Sprintf("qa_%d", n), fmt.Sprintf("qb_%d", n)), e.Op)
	}
	if isTextRT(rt) {
		g.cmpText = true
	} else {
		fn = g.needFn(structNeed{name: rt.Name, cmp: true})
	}
	return fmt.Sprintf("(%s(%s, %s) %s 0)", fn, g.expr(e.L), g.expr(e.R), e.Op)
}

// cmpExpr is a C expression of type int: -1, 0 or 1 as a is below,
// equal to or above b, of type t (a field of a record with an order).
func (g *gen) cmpExpr(t syntax.TypeExpr, a, b string) string {
	switch t := t.(type) {
	case *syntax.TInt, *syntax.TNat, *syntax.TFloat, *syntax.TU64, *syntax.TI128:
		return fmt.Sprintf("(((%s) > (%s)) - ((%s) < (%s)))", a, b, a, b)
	case *syntax.TNamed:
		if t.Name == "text" {
			g.cmpText = true
			return fmt.Sprintf("tl_cmp_text(%s, %s)", a, b)
		}
		if g.recs[t.Name] != nil {
			return fmt.Sprintf("%s(%s, %s)", g.needFn(structNeed{name: t.Name, cmp: true}), a, b)
		}
		// a simple enum: by declaration order (its tag)
		return fmt.Sprintf("(((%s).tag > (%s).tag) - ((%s).tag < (%s).tag))", a, b, a, b)
	case *syntax.TTuple: // lexicographic: the first part that differs decides
		g.counter++
		n := g.counter
		var b2 strings.Builder
		fmt.Fprintf(&b2, "({ int c_%d = 0;", n)
		for i, e := range t.Elems {
			fmt.Fprintf(&b2, " if (c_%d == 0) c_%d = %s;", n, n, g.cmpExpr(e, fmt.Sprintf("(%s).f%d", a, i), fmt.Sprintf("(%s).f%d", b, i)))
		}
		fmt.Fprintf(&b2, " c_%d; })", n)
		return b2.String()
	}
	panic(fmt.Sprintf("cgen: cannot order %T", t))
}

// showString is a C expression for the text form of the value x of the
// record or enum type rt, as a malloc'd C string that the caller frees.
func (g *gen) showString(rt *syntax.RType, x string) string {
	g.counter++
	n := g.counter
	if rt.Kind == syntax.RTup { // (1, true, "x"): shown in place
		g.showTup = true
		return fmt.Sprintf("({ tl_sb sb_%d = {0, 0, 0}; __typeof__(%s) sv_%d = %s; { tl_sb *sb = &sb_%d; %s } tl_sb_take(&sb_%d); })",
			n, x, n, x, n, g.showStmt(rtTypeExpr(rt), fmt.Sprintf("sv_%d", n)), n)
	}
	return fmt.Sprintf("({ tl_sb sb_%d = {0, 0, 0}; %s(&sb_%d, %s); tl_sb_take(&sb_%d); })", n, g.need(rt.Name, true), n, x, n)
}

// structured tells whether print and f-text holes of this type go
// through a show function (records and enums with payloads).
func (g *gen) structured(rt *syntax.RType) bool {
	switch rt.Kind {
	case syntax.RRec, syntax.RTup:
		return true
	case syntax.REnum:
		ed := g.edecls[rt.Name]
		return ed != nil && !fieldless(ed)
	}
	return false
}

func bareName(name string) string {
	base, rest := name, ""
	if i := strings.IndexByte(name, '['); i >= 0 {
		base, rest = name[:i], name[i:]
	}
	return base[strings.LastIndex(base, ".")+1:] + rest
}

// showStmt is the C statement that appends the text form of x, a value
// of type t, to the buffer sb.
func (g *gen) showStmt(t syntax.TypeExpr, x string) string {
	g.counter++
	n := g.counter
	switch t := t.(type) {
	case *syntax.TInt, *syntax.TNat:
		return fmt.Sprintf("tl_sb_int(sb, %s);", x)
	case *syntax.TU64:
		return fmt.Sprintf("{ char b_%d[24]; int l_%d = snprintf(b_%d, sizeof b_%d, \"%%\" PRIu64, (uint64_t)(%s)); tl_sb_put(sb, b_%d, (size_t)l_%d); }", n, n, n, n, x, n, n)
	case *syntax.TI128:
		g.i128 = true
		return fmt.Sprintf("{ char b_%d[48]; int l_%d = tl_i128_fmt(b_%d, %s); tl_sb_put(sb, b_%d, (size_t)l_%d); }", n, n, n, x, n, n)
	case *syntax.TBool:
		return fmt.Sprintf("tl_sb_str(sb, (%s) ? \"true\" : \"false\");", x)
	case *syntax.TFloat:
		g.float = true
		if t.W32 {
			g.f32 = true
			return fmt.Sprintf("{ char b_%d[40]; tl_f32_fmt(b_%d, sizeof b_%d, %s); tl_sb_str(sb, b_%d); }", n, n, n, x, n)
		}
		return fmt.Sprintf("{ char b_%d[40]; tl_float_fmt(b_%d, sizeof b_%d, %s); tl_sb_str(sb, b_%d); }", n, n, n, x, n)
	case *syntax.TUnit:
		return "tl_sb_str(sb, \"()\");"
	case *syntax.TStr:
		return fmt.Sprintf("{ const char *s_%d = %s; tl_sb_quoted(sb, s_%d, strlen(s_%d)); }", n, x, n, n)
	case *syntax.TArr:
		return fmt.Sprintf("{ __typeof__(%s) a_%d = %s; tl_sb_str(sb, \"[\"); for (int64_t i_%d = 0; i_%d < a_%d.len; i_%d++) { if (i_%d) tl_sb_str(sb, \", \"); %s } tl_sb_str(sb, \"]\"); }",
			x, n, x, n, n, n, n, n, g.showStmt(t.Elem, fmt.Sprintf("a_%d.data[i_%d]", n, n)))
	case *syntax.TNamed:
		if t.Name == "text" {
			return fmt.Sprintf("{ tl_text s_%d = %s; tl_sb_quoted(sb, (const char *)s_%d.data, (size_t)s_%d.len); }", n, x, n, n)
		}
		if ed := g.edecls[t.Name]; ed != nil && fieldless(ed) {
			return fmt.Sprintf("tl_sb_str(sb, tl_names_%s[(%s).tag]);", cid(t.Name), x)
		}
		return fmt.Sprintf("%s(sb, %s);", g.need(t.Name, true), x)
	case *syntax.TTuple: // (1, true, "x")
		var b strings.Builder
		b.WriteString("{ tl_sb_str(sb, \"(\");")
		for i, e := range t.Elems {
			if i > 0 {
				b.WriteString(" tl_sb_str(sb, \", \");")
			}
			fmt.Fprintf(&b, " %s", g.showStmt(e, fmt.Sprintf("(%s).f%d", x, i)))
		}
		b.WriteString(" tl_sb_str(sb, \")\"); }")
		return b.String()
	}
	panic(fmt.Sprintf("cgen: cannot show %T", t))
}

// eqExpr is a C expression for whether a and b, of type t, are equal.
func (g *gen) eqExpr(t syntax.TypeExpr, a, b string) string {
	g.counter++
	n := g.counter
	switch t := t.(type) {
	case *syntax.TInt, *syntax.TNat, *syntax.TBool, *syntax.TFloat, *syntax.TU64, *syntax.TI128:
		return fmt.Sprintf("((%s) == (%s))", a, b)
	case *syntax.TUnit:
		return "1"
	case *syntax.TArr:
		return fmt.Sprintf("({ __typeof__(%s) x_%d = %s; __typeof__(%s) y_%d = %s; bool r_%d = x_%d.len == y_%d.len; for (int64_t i_%d = 0; r_%d && i_%d < x_%d.len; i_%d++) r_%d = %s; r_%d; })",
			a, n, a, b, n, b, n, n, n, n, n, n, n, n, n, g.eqExpr(t.Elem, fmt.Sprintf("x_%d.data[i_%d]", n, n), fmt.Sprintf("y_%d.data[i_%d]", n, n)), n)
	case *syntax.TNamed:
		if t.Name == "text" {
			g.eqText = true
			return fmt.Sprintf("tl_eq_text(%s, %s)", a, b)
		}
		return fmt.Sprintf("%s(%s, %s)", g.need(t.Name, false), a, b)
	case *syntax.TTuple: // part by part
		var parts []string
		for i, e := range t.Elems {
			parts = append(parts, g.eqExpr(e, fmt.Sprintf("(%s).f%d", a, i), fmt.Sprintf("(%s).f%d", b, i)))
		}
		return "(" + strings.Join(parts, " && ") + ")"
	}
	panic(fmt.Sprintf("cgen: cannot compare %T", t))
}

// structuralC emits the queued functions (and what they use) for all
// types the program compares or shows.
func (g *gen) structuralC() {
	if len(g.needList) == 0 && !g.showTup {
		if g.eqText || g.cmpText {
			g.types.WriteString("#include <string.h>\n")
		}
		if g.eqText {
			g.types.WriteString(eqTextC)
		}
		if g.cmpText {
			g.types.WriteString(cmpTextC)
		}
		return
	}
	var protos, bodies strings.Builder
	for i := 0; i < len(g.needList); i++ {
		nd := g.needList[i]
		id := cid(nd.name)
		if td := g.recs[nd.name]; td != nil {
			ct := "tl_rec_" + id
			if nd.cmp {
				fmt.Fprintf(&protos, "static int tl_cmp_rec_%s(%s a, %s b);\n", id, ct, ct)
				fmt.Fprintf(&bodies, "static int tl_cmp_rec_%s(%s a, %s b) {\n\t(void)a; (void)b;\n\tint c;\n", id, ct, ct)
				for _, f := range td.Fields {
					fmt.Fprintf(&bodies, "\tif ((c = %s) != 0) return c;\n", g.cmpExpr(f.Ty, "a."+fieldC(td, f.Name), "b."+fieldC(td, f.Name)))
				}
				bodies.WriteString("\treturn 0;\n}\n")
				continue
			}
			if nd.show {
				fmt.Fprintf(&protos, "static void tl_show_rec_%s(tl_sb *sb, %s v);\n", id, ct)
				fmt.Fprintf(&bodies, "static void tl_show_rec_%s(tl_sb *sb, %s v) {\n\ttl_sb_str(sb, %s);", id, ct, cstring(bareName(td.Name)+" {"))
				for j, f := range td.Fields {
					sep := " "
					if j > 0 {
						sep = ", "
					}
					fmt.Fprintf(&bodies, "\n\ttl_sb_str(sb, %s); %s", cstring(sep+f.Name+": "), g.showStmt(f.Ty, "v."+fieldC(td, f.Name)))
				}
				sp := " }"
				if len(td.Fields) == 0 {
					sp = "}"
				}
				fmt.Fprintf(&bodies, "\n\ttl_sb_str(sb, %s);\n}\n", cstring(sp))
			} else {
				fmt.Fprintf(&protos, "static bool tl_eq_rec_%s(%s a, %s b);\n", id, ct, ct)
				fmt.Fprintf(&bodies, "static bool tl_eq_rec_%s(%s a, %s b) {\n\t(void)a; (void)b;\n", id, ct, ct)
				for _, f := range td.Fields {
					fmt.Fprintf(&bodies, "\tif (!%s) return false;\n", g.eqExpr(f.Ty, "a."+fieldC(td, f.Name), "b."+fieldC(td, f.Name)))
				}
				bodies.WriteString("\treturn true;\n}\n")
			}
			continue
		}
		ed := g.edecls[nd.name]
		ct := "tl_enum_" + id
		acc := "."
		if g.boxed[nd.name] {
			acc = "->"
		}
		// the last payload field of the enum's own type is followed in a loop
		lastSame := func(v syntax.VariantDecl) int {
			last := -1
			for j, f := range v.Fields {
				if n, ok := f.Ty.(*syntax.TNamed); ok && n.Name == ed.Name && g.boxed[ed.Name] {
					last = j
				}
			}
			return last
		}
		field := func(who string, v syntax.VariantDecl, f syntax.FieldDecl) string {
			return fmt.Sprintf("%s%su.v_%s.f_%s", who, acc, cid(v.Name), f.Name)
		}
		if nd.show {
			fmt.Fprintf(&protos, "static void tl_show_%s(tl_sb *sb, %s v);\n", id, ct)
			fmt.Fprintf(&bodies, "static void tl_show_%s(tl_sb *sb, %s v) {\n\tint64_t depth = 0;\n\tfor (;;) {\n\t\tswitch (v%stag) {\n", id, ct, acc)
			for i, v := range ed.Variants {
				short := v.Name[strings.LastIndex(v.Name, ".")+1:]
				fmt.Fprintf(&bodies, "\t\tcase %d:\n\t\t\ttl_sb_str(sb, %s);", i, cstring(short))
				if len(v.Fields) > 0 {
					last := lastSame(v)
					bodies.WriteString(" tl_sb_str(sb, \"(\");")
					for j, f := range v.Fields {
						if j > 0 {
							bodies.WriteString(" tl_sb_str(sb, \", \");")
						}
						if j == last {
							fmt.Fprintf(&bodies, " depth++; v = %s; continue;", field("v", v, f))
						} else {
							fmt.Fprintf(&bodies, " %s", g.showStmt(f.Ty, field("v", v, f)))
						}
					}
					if last < 0 {
						bodies.WriteString(" tl_sb_str(sb, \")\");")
					}
				}
				bodies.WriteString("\n\t\t\tbreak;\n")
			}
			bodies.WriteString("\t\t}\n\t\tbreak;\n\t}\n\twhile (depth-- > 0) tl_sb_str(sb, \")\");\n}\n")
			continue
		}
		fmt.Fprintf(&protos, "static bool tl_eq_%s(%s a, %s b);\n", id, ct, ct)
		fmt.Fprintf(&bodies, "static bool tl_eq_%s(%s a, %s b) {\n\tfor (;;) {\n\t\tif (a%stag != b%stag) return false;\n\t\tswitch (a%stag) {\n", id, ct, ct, acc, acc, acc)
		for i, v := range ed.Variants {
			if len(v.Fields) == 0 {
				continue
			}
			last := lastSame(v)
			fmt.Fprintf(&bodies, "\t\tcase %d:", i)
			for j, f := range v.Fields {
				if j == last {
					continue
				}
				fmt.Fprintf(&bodies, " if (!%s) return false;", g.eqExpr(f.Ty, field("a", v, f), field("b", v, f)))
			}
			if last >= 0 {
				fmt.Fprintf(&bodies, " a = %s; b = %s; continue;\n", field("a", v, v.Fields[last]), field("b", v, v.Fields[last]))
			} else {
				bodies.WriteString(" return true;\n")
			}
		}
		bodies.WriteString("\t\t}\n\t\treturn true;\n\t}\n}\n")
	}
	g.types.WriteString(structSupport)
	if g.eqText {
		g.types.WriteString(eqTextC)
	}
	if g.cmpText {
		g.types.WriteString(cmpTextC)
	}
	if g.expectShown {
		g.types.WriteString(expectShownC)
	}
	g.types.WriteString(protos.String())
	g.types.WriteString(bodies.String())
}

const expectShownC = `static _Noreturn void tl_expect_stop(const char *at, const char *detail);
static void tl_expect_shown(const char *at, char *got, char *want) {
	tl_sb d = {0, 0, 0};
	tl_sb_str(&d, "expected "); tl_sb_str(&d, want); tl_sb_str(&d, ", got "); tl_sb_str(&d, got);
	tl_expect_stop(at, d.p);
}
`

const eqTextC = `static bool tl_eq_text(tl_text a, tl_text b) { return a.len == b.len && (a.len == 0 || memcmp(a.data, b.data, (size_t)a.len) == 0); }
`

const cmpTextC = `static int tl_cmp_text(tl_text a, tl_text b) {
	int64_t n = a.len < b.len ? a.len : b.len;
	int c = n > 0 ? memcmp(a.data, b.data, (size_t)n) : 0;
	if (c != 0) return c < 0 ? -1 : 1;
	return (a.len > b.len) - (a.len < b.len);
}
`

const structSupport = `
/* ---- structural == and print (structural.go) ---- */
#include <string.h>
typedef struct { char *p; size_t len, cap; } tl_sb;
static void tl_sb_put(tl_sb *s, const char *p, size_t n) {
	if (s->len + n + 1 > s->cap) {
		size_t c = s->cap ? s->cap : 64;
		while (c < s->len + n + 1) c *= 2;
		s->p = realloc(s->p, c);
		if (!s->p) tl_oom();
		s->cap = c;
	}
	memcpy(s->p + s->len, p, n);
	s->len += n;
	s->p[s->len] = 0;
}
static void tl_sb_str(tl_sb *s, const char *z) { tl_sb_put(s, z, strlen(z)); }
static void tl_sb_int(tl_sb *s, int64_t x) { char b[24]; int n = snprintf(b, sizeof b, "%" PRId64, x); tl_sb_put(s, b, (size_t)n); }
static void tl_sb_quoted(tl_sb *s, const char *p, size_t n) {
	tl_sb_put(s, "\"", 1);
	for (size_t i = 0; i < n; i++) {
		unsigned char c = (unsigned char)p[i];
		if (c == '"') tl_sb_put(s, "\\\"", 2);
		else if (c == '\\') tl_sb_put(s, "\\\\", 2);
		else if (c == '\n') tl_sb_put(s, "\\n", 2);
		else if (c == '\t') tl_sb_put(s, "\\t", 2);
		else if (c < 32 || c > 126) { char b[8]; int k = snprintf(b, sizeof b, "\\x%02x", c); tl_sb_put(s, b, (size_t)k); }
		else tl_sb_put(s, p + i, 1);
	}
	tl_sb_put(s, "\"", 1);
}
/* the buffer's text; the caller frees it */
static char *tl_sb_take(tl_sb *s) { if (!s->p) tl_sb_put(s, "", 0); return s->p; }
`
