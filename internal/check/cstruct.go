package check

// Extern structs: C structs passed by value across the FFI.
//
// 'extern struct vec2 { x: f32, y: f32 }' declares a C struct by its
// fields, in C's order. It is a record (TyRec with Copy set) with these
// differences:
//
//   - its values own nothing, so they are copied freely: no linearity,
//     no free, and any function may build one (vec2 { x: 1.0, y: 2.0 })
//     or take one apart (let vec2 { x, y } = v;);
//   - every int-like or bool field carries its value, as in any record
//     (an unindexed field there): a slot (slots.go, floatslot.go), also
//     through nested structs. So a field read knows its value, a contract names a field,
//     'requires r.w > 0', 'ensures q.quot * d + q.rem == n', and a '&'
//     parameter's field may be written;
//   - field types are limited to what has one C form: int (int64_t),
//     nat, u8..i32, u64, bool (C's bool), float (double), f32 (C's
//     float), str (const char *) and other extern structs, held by
//     value. A fixed-width field's range is part of the struct's
//     invariant, so it is known of every value.
//
// The C layout is the C compiler's for those member types in that order
// (cgen emits the struct itself), so it matches any C struct declared
// with the same member types.

import (
	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// cstructNote lists what an extern struct's fields may be.
const cstructNote = "an extern struct's fields are int, nat, u8/u16/u32/i8/i16/i32, u64, bool, float, f32, str or another extern struct, the C types of its members in order"

// scalarFieldSlot is the sort of an int-like or bool field whose value
// is a slot of its record like a float field's (recSlots, floatslot.go):
// every field of an extern struct, and a field of any other record that
// no index carries ('id: int', not 'len: int(n)').
func scalarFieldSlot(td *syntax.TypeDecl, t syntax.TypeExpr) (static.Sort, bool) {
	switch t := t.(type) {
	case *syntax.TInt:
		return static.SInt, t.Idx == nil || td.CStruct
	case *syntax.TNat:
		return static.SInt, true
	case *syntax.TU64:
		return static.SInt, t.Idx == nil || td.CStruct
	case *syntax.TI128:
		return static.SInt, t.Idx == nil || td.CStruct
	case *syntax.TBool:
		return static.SBool, t.Idx == nil || td.CStruct
	}
	return 0, false
}

// cstructField checks the type of a field of an extern struct.
func (c *checker) cstructField(def *RecDef, f syntax.FieldDecl) {
	switch t := f.Ty.(type) {
	case *syntax.TInt, *syntax.TNat, *syntax.TU64, *syntax.TBool, *syntax.TI128, *syntax.TFloat, *syntax.TStr:
		return
	case *syntax.TNamed:
		if c.isCStruct(t.Name) && len(t.Args) == 0 && len(t.TypeArgs) == 0 {
			return
		}
		// A field of type T where a generic is checked at its bounds.
		if ed, ok := c.enums.get(t.Name); ok && ed != nil && ed.Arch != nil {
			if ed.Arch.caps.copy {
				return
			}
			throw(diag.Errorf(f.Ty.TPos(), "extern struct '%s' needs a copyable %s", def.Decl.Name, ed.Arch.param).
				Note("a struct is copied as a whole: add Copy to the bound ('%s: Copy', or '+ Copy')", ed.Arch.param))
		}
	}
	throw(diag.Errorf(f.Ty.TPos(), "extern struct '%s' cannot hold a field of type %s", def.Decl.Name, syntax.TypeString(f.Ty)).
		Note(cstructNote))
}

// cstructFacts makes the range of a fixed-width field, also of one inside
// a nested struct, part of the struct's invariant: it is known of every
// value. free is the field's type before its values became slots.
func cstructFacts(def *RecDef, free Ty, fd *FieldDef) {
	m := map[string]static.Term{}
	if r, ok := free.(TyRec); ok {
		for i, t := range r.Idx {
			if v, isVar := t.(*static.Var); isVar {
				m[v.ID] = fd.Ty.(TyRec).Idx[i]
			}
		}
	}
	for i, h := range fd.Hyps {
		fd.Hyps[i] = static.Subst(h, m)
		def.Inv = append(def.Inv, fd.Hyps[i])
	}
}

// isCStruct reports whether name is an extern struct.
func (c *checker) isCStruct(name string) bool {
	def, ok := c.recs.get(name)
	return ok && def != nil && def.Decl != nil && def.Decl.CStruct
}

// isRec reports whether name is a record type (an extern struct too).
func (c *checker) isRec(name string) bool {
	def, ok := c.recs.get(name)
	return ok && def != nil
}
