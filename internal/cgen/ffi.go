package cgen

// Foreign functions (extern fn) and handles (extern type).
//
// An extern fn is declared to C under the name tlx_<name>, bound to
// its symbol with an asm label (TL_SYM), so the prototype never clashes
// with one a system header gives the same symbol. A static wrapper
// tf_<name> with the usual Tygin signature converts the arguments, so
// calls are compiled like any other call. Across the boundary:
//
//	int, nat          int64_t
//	u8, u16, u32      uint8_t, uint16_t, uint32_t (also in arrays)
//	i8, i16, i32      int8_t, int16_t, int32_t (also in arrays)
//	u64               uint64_t (also in arrays)
//	i128              __int128 (also in arrays)
//	bool              int (C's int; any nonzero result is true)
//	float             double
//	f32               float
//	str               const char * (NUL-terminated, never freed)
//	unit result       void
//	&text(n)          const char *data, int64_t len (data[len] == 0)
//	text(n)           char *data, int64_t len: C owns it, free(data)
//	&arr(int, n)      const int64_t *data, int64_t len (bool: const bool *, float: const double *, f32: const float *, u8: const uint8_t *)
//	  ... named in 'writes'   the same without const
//	arr(int, n)       int64_t *data, int64_t len: C owns it, free(data)
//	an extern type    void * (owned or borrowed alike)
//
// An extern type's drop function is 'void drop(void *)', declared as
// tlx_drop_<type>; free(h) and the drops of records and enums holding a
// handle call it.

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

func dropName(typ string) string { return "tlx_drop_" + cid(typ) }

// externTypes declares the drop function of every extern type.
func (g *gen) externTypes(xs []*syntax.ExternTypeDecl) {
	for _, xd := range xs {
		g.handles[xd.Name] = true
		fmt.Fprintf(&g.types, "extern void %s(void *) TL_SYM(%s);\n", dropName(xd.Name), cstring(xd.Drop))
	}
}

func externName(d *syntax.FnDecl) string { return "tlx_" + cid(d.Name) }

// externParams is the C parameter list of an extern fn.
func (g *gen) externParams(d *syntax.FnDecl) []string {
	var ps []string
	for i, p := range d.Params {
		t, borrowed := p.Ty, false
		if _, ok := t.(*syntax.TFn); ok {
			ps = append(ps, g.cbType(d, i)) // callback.go
			continue
		}
		if r, ok := t.(*syntax.TRef); ok {
			t, borrowed = r.Inner, true
		}
		rt := g.surfRT(t)
		if rt.Kind == syntax.RRec && borrowed {
			ps = append(ps, "const "+g.ctype(rt)+" *") // a borrowed extern struct
			continue
		}
		if rt.Kind == syntax.RBool {
			ps = append(ps, "int") // C's int, like isdigit: not a one-byte bool
			continue
		}
		if rt.Kind != syntax.RArr {
			ps = append(ps, g.stype(rt)) // u8 is uint8_t, ...
			continue
		}
		el := g.stype(rt.Elem)
		switch rt.Elem.Kind {
		case syntax.RBool:
			el = "bool"
		case syntax.RFloat:
			el = "double"
		case syntax.RByte:
			el = "char"
		}
		if borrowed && !writes(d, p.Name) {
			el = "const " + el
		}
		ps = append(ps, el+" *", "int64_t")
	}
	if len(ps) == 0 {
		ps = []string{"void"}
	}
	return ps
}

// writes reports whether d's 'writes' clause names the parameter.
func writes(d *syntax.FnDecl, param string) bool {
	for _, w := range d.Writes {
		if w.Name == param {
			return true
		}
	}
	return false
}

// externRet is the C result type of an extern fn.
func (g *gen) externRet(d *syntax.FnDecl) string {
	if d.Ret == nil {
		return "void"
	}
	if _, ok := d.Ret.Tys[0].(*syntax.TUnit); ok {
		return "void"
	}
	if rt := g.surfRT(d.Ret.Tys[0]); rt.Kind == syntax.RBool {
		return "int" // read all of C's int (isdigit returns 0 or nonzero), then != 0
	}
	return g.stype(g.surfRT(d.Ret.Tys[0])) // u8 is uint8_t, ...
}

// externProto declares the C function itself.
func (g *gen) externProto(d *syntax.FnDecl) string {
	return fmt.Sprintf("extern %s %s(%s) TL_SYM(%s);\n", g.externRet(d), externName(d), strings.Join(g.externParams(d), ", "), cstring(d.CSym))
}

// externWrapper defines tf_<name>, which calls the C function.
func (g *gen) externWrapper(d *syntax.FnDecl) string {
	h := g.header(d)
	var args []string
	keep := "" // terminated copies of views (cstr)
	for _, p := range d.Params {
		v := g.lookup(p.Name)
		t, borrowed := p.Ty, false
		if r, ok := t.(*syntax.TRef); ok {
			t, borrowed = r.Inner, true
		}
		rt := g.surfRT(t)
		switch {
		case rt.Kind == syntax.RRec && borrowed: // the caller's struct, by address
			args = append(args, "&"+v)
		case rt.Kind == syntax.RArr && rt.Elem.Kind == syntax.RByte && borrowed:
			g.text = true
			k := fmt.Sprintf("ck_%d", len(args))
			keep += "\tTL_KEEP " + k + " = NULL;\n"
			args = append(args, fmt.Sprintf("(char *)tl_cstr(%s, &%s)", v, k), v+".len")
		case rt.Kind == syntax.RArr && rt.Elem.Kind == syntax.RByte:
			args = append(args, fmt.Sprintf("(char *)%s.data", v), v+".len")
		case rt.Kind == syntax.RArr:
			args = append(args, v+".data", v+".len")
		default:
			args = append(args, v)
		}
	}
	call := fmt.Sprintf("%s(%s)", externName(d), strings.Join(args, ", "))
	if g.externRet(d) == "void" {
		return fmt.Sprintf("\n%s {\n%s\t%s;\n\treturn 0;\n}\n", h, keep, call)
	}
	if g.surfRT(d.Ret.Tys[0]).Kind == syntax.RBool {
		call = "(" + call + " != 0)"
	}
	return fmt.Sprintf("\n%s {\n%s\treturn %s;\n}\n", h, keep, call)
}
