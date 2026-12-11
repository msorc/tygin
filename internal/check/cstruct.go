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
//   - every int-like or bool field is also an index of the same name
//     (the parser declares them), so a field read knows its value and a
//     contract names a field like an index: 'requires r.w > 0',
//     'ensures q.quot * d + q.rem == n';
//   - field types are limited to what has one C form: int (int64_t),
//     nat, u8..i32, u64, bool (C's bool), float (double), f32 (C's
//     float), str (const char *) and other extern structs, held by
//     value. A fixed-width field's range is part of the struct's
//     invariant, so it is known of every value.
//
// The C layout is the C compiler's for those member types in that order
// (cgen emits the struct itself), so it matches any C struct declared
// with the same member types. Float and f32 fields carry their values
// as slots, like a record's (floatslot.go).

import (
	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// cstructNote lists what an extern struct's fields may be.
const cstructNote = "an extern struct's fields are int, nat, u8/u16/u32/i8/i16/i32, u64, bool, float, f32, str or another extern struct, the C types of its members in order"

// cstructField checks the type of a field of an extern struct and ties
// an int or bool field's value to the struct's index of the same name.
func (c *checker) cstructField(def *RecDef, f syntax.FieldDecl, fd *FieldDef) {
	switch t := f.Ty.(type) {
	case *syntax.TInt, *syntax.TNat, *syntax.TU64, *syntax.TBool:
	case *syntax.TFloat, *syntax.TStr:
		return
	case *syntax.TNamed:
		if inner, ok := c.recs.get(t.Name); ok && inner.Decl.CStruct && len(t.Args) == 0 && len(t.TypeArgs) == 0 {
			return
		}
		throw(diag.Errorf(f.Ty.TPos(), "extern struct '%s' cannot hold a field of type %s", def.Decl.Name, syntax.TypeString(f.Ty)).
			Note(cstructNote))
	default:
		throw(diag.Errorf(f.Ty.TPos(), "extern struct '%s' cannot hold a field of type %s", def.Decl.Name, syntax.TypeString(f.Ty)).
			Note(cstructNote))
	}
	var param *static.Var
	for _, p := range def.Params {
		if p.Display == f.Name {
			param = p
		}
	}
	if param == nil || len(fd.Holes) != 1 {
		errf(f.Pos, "internal error: extern struct field '%s' has no index", f.Name)
	}
	m := map[string]static.Term{fd.Holes[0].ID: param}
	fd.Ty = substTy(fd.Ty, m)
	for i, h := range fd.Hyps {
		fd.Hyps[i] = static.Subst(h, m)
		def.Inv = append(def.Inv, fd.Hyps[i]) // known of every value
	}
	fd.Holes = nil
}

// isCStruct reports whether name is an extern struct.
func (c *checker) isCStruct(name string) bool {
	def, ok := c.recs.get(name)
	return ok && def != nil && def.Decl != nil && def.Decl.CStruct
}

// cstructSym adds the indices of an extern struct value (its int and
// bool fields) to s, so a contract can name them: 'p.x' for 'p: vec2'.
func (c *checker) cstructSym(s sym, t TyRec) sym {
	if !t.Copy {
		return s
	}
	def := c.recs.at(t.Name)
	s.idx = map[string]static.Term{}
	for i, p := range def.Params[:len(def.Params)-def.Extra] {
		s.idx[p.Display] = t.Idx[i]
	}
	return s
}
