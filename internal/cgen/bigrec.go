package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Large records passed down a recursion. The C calling conventions pass a
// struct of more than 16 bytes in memory, so a walk that hands each child
// the same record, a transform or a box, would write a copy of it for every
// call:
//
//	fn update(pool: &arr(node, n), i: int, parent: xf) { .. update(pool, k, w); update(pool, l, w); .. }
//
// The function is compiled as tlv_f (see viewed), which takes such a record
// by address and reads it into a local before it does anything else. So a
// call may give the address of any variable: what happens to that variable
// later, in the call or after it, does not reach the copy. Calls of f in its
// own body do that; those from outside go through the inline function f,
// which takes the record by value.
//
// Not if a recursive call is the last thing f does: that is a jump
// (tail.go), or a call that the C compiler may make one, which it cannot
// while the address of a local is in use.

// inRegs is the size in bytes up to which a struct goes in registers.
const inRegs = 16

// byAddress reports whether tlv_d takes a parameter of type t by address.
func (g *gen) byAddress(d *syntax.FnDecl, t syntax.TypeExpr) bool {
	rt := g.surfRT(t)
	if rt.Ref || rt.Kind != syntax.RRec || g.recSize(rt) <= inRegs {
		return false
	}
	return g.selfCalls(d, d.Body) > 0 && !g.tailCalls(d, d.Body)
}

// bigRecs reports whether tlv_d takes any parameter by address.
func (g *gen) bigRecs(d *syntax.FnDecl) bool {
	if g.debug || d.Extern || d.Body == nil || g.flat(d) {
		return false
	}
	for _, p := range d.Params {
		if g.byAddress(d, p.Ty) {
			return true
		}
	}
	return false
}

// recSize is the size in bytes of a stored value of type rt without its
// padding: at most what C makes it.
func (g *gen) recSize(rt *syntax.RType) int {
	switch rt.Kind {
	case syntax.RRec:
		n := 0
		if td := g.recs[rt.Name]; td != nil {
			for _, f := range td.Fields {
				n += g.recSize(g.surfRT(f.Ty))
			}
		}
		return n
	case syntax.RTup:
		n := 0
		for _, e := range rt.Elems {
			n += g.recSize(e)
		}
		return n
	case syntax.RArr:
		if rt.Elem.Kind == syntax.RByte {
			return 16
		}
		return 24
	case syntax.RI128:
		return 16
	}
	switch g.stype(rt) {
	case "uint8_t", "int8_t", "bool", "tl_unit":
		return 1
	case "uint16_t", "int16_t":
		return 2
	case "uint32_t", "int32_t", "float":
		return 4
	}
	if rt.Kind == syntax.REnum && !g.boxed[rt.Name] {
		return 4 // its tag at least
	}
	return 8
}

// directCall is a call of tlv_d in d's own body: no copy of a record that
// is in a variable already.
func (g *gen) directCall(d *syntax.FnDecl, args []string) string {
	out, pre := make([]string, len(args)), ""
	for i, p := range d.Params {
		a := args[i]
		switch rt := g.viewRT(p.Ty); {
		case rt != nil:
			if !isCName(a) {
				g.counter++
				w := fmt.Sprintf("w_%d", g.counter)
				pre += fmt.Sprintf("%s %s = %s; ", g.ctype(rt), w, a)
				a = w
			}
			out[i] = fmt.Sprintf("%s.len, %s.data", a, a)
		case !g.byAddress(d, p.Ty):
			out[i] = a
		case isCName(a):
			out[i] = "&" + a
		default: // a one-element array literal lives until the end of the block
			out[i] = fmt.Sprintf("(%s[1]){ %s }", g.ptype(p.Ty), a)
		}
	}
	call := fmt.Sprintf("tlv_%s(%s)", cname(d), strings.Join(out, ", "))
	if pre != "" {
		return "({ " + pre + call + "; })"
	}
	return call
}

// isCName reports whether the C expression s is the name of a variable.
func isCName(s string) bool {
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c != '_' && (c < 'a' || c > 'z') && (c < 'A' || c > 'Z') && (i == 0 || c < '0' || c > '9') {
			return false
		}
	}
	return s != ""
}
