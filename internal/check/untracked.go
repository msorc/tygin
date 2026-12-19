package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Why a path has no static meaning.
//
// A contract names a part of a record or enum value by its path
// ('r.value.n', 'o.value.code', 'p.items'). The path means something
// when the value's type holds that part: an index, or a slot (slots.go).
// untracked follows a path that means nothing through the types and
// says where it leaves what the type records, and what to write.

// whyOf is the sym.why of a value of type t.
func (c *checker) whyOf(t Ty) func(syntax.Expr, []string) *diag.Error {
	return func(e syntax.Expr, parts []string) *diag.Error { return c.untracked(e, t, parts) }
}

// untracked explains why e, the path parts from a value of type t, has
// no static meaning.
func (c *checker) untracked(e syntax.Expr, t Ty, parts []string) *diag.Error {
	pos, whole := e.Info().Pos, describe(e)
	root := strings.TrimSuffix(whole, "."+strings.Join(parts, "."))
	inField, inRec := "", "" // the first record field on the way with a part that its record does not track, and the record
	for i := 0; i < len(parts); i++ {
		p := parts[i]
		at := strings.Join(append([]string{root}, parts[:i]...), ".")
		var fd FieldDef
		switch tt := t.(type) {
		case TyRec:
			def := c.recs.at(tt.Name)
			f, ok := def.field(p)
			ix := declaredIndex(def, p)
			if !ok {
				if ix != nil {
					return c.freshPart(pos, whole, at, inField, inRec,
						fmt.Sprintf("its type there is written without indices ('%s'): name the index where the value is held, as in '%s(%s)' with '%s' an index of the holder", tt.Name, tt.Name, p, p))
				}
				err := diag.Errorf(pos, "'%s' (%s) has no field or index '%s'", at, tt.Name, p)
				var all []string
				for _, v := range def.Params[:len(def.Params)-def.Extra] {
					all = append(all, v.Display)
				}
				if len(all) > 0 {
					err.Note("its indices: %s", strings.Join(all, ", "))
				}
				for _, f := range def.Fields {
					all = append(all, f.Name)
				}
				return didYouMean(err, all, p)
			}
			if v := scalarOf(f.Ty); ix != nil && i == len(parts)-1 && v != nil && v != static.Term(ix) {
				return diag.Errorf(pos, "'%s' is unclear: '%s' has an index '%s' and a field '%s' that does not carry it", whole, tt.Name, p, p).
					Note("declare the field '%s: int(%s)', or give one of them another name", p, p)
			}
			fd = f
			if len(f.Holes) > 0 && inField == "" && (i < len(parts)-1 || scalarOf(f.Ty) == nil) {
				inField, inRec = strings.Join(append([]string{root}, parts[:i+1]...), "."), tt.Name
			}
			if i == len(parts)-1 && scalarOf(f.Ty) != nil && inField == "" {
				what := "int"
				if scalarOf(f.Ty).Sort() == static.SBool {
					what = "bool"
				}
				return diag.Errorf(pos, "the type of '%s' does not record its field '%s', so '%s' has no static value", at, p, whole).
					Note("make it an index of the type: 'type %s(%s) { %s: %s(%s) .. }'", tt.Name, p, p, what, p)
			}
		case TyEnum:
			def := c.enums.at(tt.Name)
			vs := def.Variants
			if v := def.variant(p); v != nil && i < len(parts)-1 {
				vs = []*VariantDef{v}
				i++
				p = parts[i]
			}
			found := false
			for _, v := range vs {
				for _, f := range v.Fields {
					if f.Name == p && !found {
						fd, found = f, true
					}
				}
			}
			if !found && inField != "" && !def.Tagged {
				for _, ix := range def.Params[:len(def.Params)-def.Extra] {
					if ix.Display == p {
						return c.freshPart(pos, whole, at, inField, inRec,
							fmt.Sprintf("its type there is written without indices ('%s'): name the index where the value is held, as in '%s(%s)' with '%s' an index of the holder", tt.Name, tt.Name, p, p))
					}
				}
			}
			if !found {
				return diag.Errorf(pos, "'%s' (%s) has no payload or index '%s'", at, tt.Name, p)
			}
			if et, ok := fd.Ty.(TyEnum); ok && et.Name == tt.Name {
				return diag.Errorf(pos, "'%s' is inside another %s held by '%s', and only the outer value's payloads are known", whole, tt.Name, at).
					Note("'match' on the value, or give %s an index that says what you need of the inner one", tt.Name)
			}
		default:
			return diag.Errorf(pos, "'%s' (%s) has no fields", at, shape(t))
		}
		t = fd.Ty
	}
	switch t.(type) {
	case TyInt, TyU64, TyBool, TyFloat, TyI128:
		return c.freshPart(pos, whole, whole, inField, inRec, "")
	case TyRec:
		throwIf(true, diag.Errorf(pos, "'%s' is a whole record, which has no static value", whole).
			Note("name its indices, its int, bool or float parts, or its arrays: '%s.x'", whole))
	case TyEnum:
		if inField != "" {
			return c.freshPart(pos, whole, whole, inField, inRec, "")
		}
	}
	// In a generic's instance the part may be there because of a type
	// argument ('r.x' of a vec[T] at its archetype, at a str): the clause
	// is dropped there (opaque.go).
	throwIf(true, diag.Errorf(pos, "'%s' is %s, which has no static value", whole, shape(t)).
		Note("a contract can name int, bool, float and enum parts, and the contents and lengths of arrays of ints, bools and simple enums"))
	return nil
}

// freshPart is the error for a part that is tracked nowhere: at is the
// value whose part it is; field the record field (of rec) it lies in,
// if any.
func (c *checker) freshPart(pos diag.Pos, whole, at, field, rec, note string) *diag.Error {
	if field == "" {
		e := diag.Errorf(pos, "'%s' has no static value: the type of '%s' does not record it", whole, at)
		if note != "" {
			e.Note("%s", note)
		}
		return e
	}
	e := diag.Errorf(pos, "'%s' has no static value: the type '%s' does not record what its field '%s' holds (a write may change it)", whole, rec, field[strings.LastIndex(field, ".")+1:])
	if note == "" {
		note = fmt.Sprintf("give '%s' an index that the field carries, or state the fact about the value itself, as a parameter or a result", rec)
	}
	return e.Note("%s", note)
}

// declaredIndex is the index of that name that the record declares.
func declaredIndex(def *RecDef, name string) *static.Var {
	for _, p := range def.Params[:len(def.Params)-def.Extra] {
		if p.Display == name {
			return p
		}
	}
	return nil
}
