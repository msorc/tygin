package cgen

// Fixed-width integers (u8, u16, u32, i8, i16, i32). A scalar value is
// an int64_t like any int: the checker proves every value stored as one
// is in range, so arithmetic is plain int64 arithmetic. Array elements
// and record and payload fields are stored in the C type of the width
// (uint8_t, ...), and every read converts back to int64_t, so no
// arithmetic is ever done in a narrower or unsigned C type.

import (
	"fmt"
	"strings"

	"github.com/misha/tygin/internal/syntax"
)

var fixedBuiltins = map[string]bool{}

func init() {
	for _, n := range syntax.FixedTypes {
		fixedBuiltins["to_"+n] = true
		fixedBuiltins["wrap_"+n] = true
	}
}

// u64Call emits to_u64(x) and wrap_u64(x): C's conversion to uint64_t
// (exact for an int proved >= 0, modulo 2^64 otherwise; a u64 is
// already one, and its + - * << under the wrap are modulo 2^64 too; an
// i128 is proved to fit).
func u64Call(args []string) string {
	return "((uint64_t)(" + args[0] + "))"
}

// narrowed reports whether rt is an int stored in a fixed width.
func narrowed(rt *syntax.RType) bool {
	return rt.Kind == syntax.RInt && syntax.IsFixed(rt.Name)
}

// stype is the C type a value of rt is stored as in an array, a field
// or across the FFI: the fixed width for u8, ..., else ctype.
func (g *gen) stype(rt *syntax.RType) string {
	if narrowed(rt) {
		_, _, c, _ := syntax.FixedRange(rt.Name)
		return c
	}
	return g.ctype(rt)
}

// narrowField is the C type a field of a record of runtime type rec is
// read as when it is stored in a narrower one: int64_t for a fixed
// width; else "".
func (g *gen) narrowField(rec *syntax.RType, field string) string {
	if rec == nil || rec.Kind != syntax.RRec {
		return ""
	}
	td := g.recs[rec.Name]
	if td == nil {
		return ""
	}
	for _, f := range td.Fields {
		if f.Name == field {
			rt := g.surfRT(f.Ty)
			if narrowed(rt) {
				return "int64_t"
			}
		}
	}
	return ""
}

// fixedCall emits to_W(x) (the value itself: it was proved to fit) and
// wrap_W(x) (a C conversion to the width, modulo 2^bits; GNU C defines
// it for the signed types too).
func fixedCall(e *syntax.CallE, args []string) string {
	conv, w, _ := strings.Cut(e.Name, "_")
	if conv == "to" {
		return "(" + args[0] + ")"
	}
	_, _, c, _ := syntax.FixedRange(w)
	return fmt.Sprintf("((int64_t)(%s)(%s))", c, args[0])
}
