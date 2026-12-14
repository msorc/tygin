package check

import (
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Arrays of extern structs.
//
// The contents of an 'arr(vec3, n)' are tracked: an element is one value
// of the struct's sort (static/struct.go), and a contract names its
// fields, 'p[k].x'. A read gives a struct whose slots are the fields of that value, so all that is known of a struct in a
// variable is known of one read from an array.
//
// A struct qualifies when all of it has a static value: no str field.
// Otherwise two elements could differ where no term
// shows it, and same_value would be wrong. Arrays of other structs stay
// as arrays of records are: every read is fresh.
//
// An element is also a place: 'p[i].x = v', 'p[i].pos.x = v' and a call
// 'move(p[i])' that may write what it borrows change the contents. They
// go back through storeElem. A loop or a callee that writes elements only
// that way (deepPlace, rows.go) forgets the contents like one that writes
// 'p[i] = v'.

// structSort is the sort of the values of the extern struct name, if its
// arrays' contents are tracked.
func (c *checker) structSort(name string) (static.Sort, bool) {
	if s, ok := c.structSorts.Load(name); ok {
		return s.(static.Sort), true
	}
	if !c.isCStruct(name) {
		return 0, false
	}
	def := c.recs.at(name)
	c.recSlots(def, nil) // also makes the generic instances that its fields name
	if def.slotBusy || !c.allStatic(def.Decl) {
		return 0, false
	}
	names := structPaths(def)
	fields := make([]static.StructField, len(def.Params))
	for i, p := range def.Params {
		fields[i] = static.StructField{Name: names[i], Sort: p.S}
	}
	s := static.StructSort(name, fields)
	c.structSorts.Store(name, s)
	return s, true
}

// allStatic reports whether every field of the struct td has a slot: all
// but strs.
func (c *checker) allStatic(td *syntax.TypeDecl) bool {
	if len(td.Fields) == 0 {
		return false
	}
	for _, f := range td.Fields {
		switch t := f.Ty.(type) {
		case *syntax.TFloat:
		case *syntax.TInt, *syntax.TNat, *syntax.TU64, *syntax.TI128, *syntax.TBool:
		case *syntax.TNamed:
			if !c.isCStruct(t.Name) || !c.allStatic(c.recs.at(t.Name).Decl) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// structPaths gives, for each index and slot of a struct, the path of the
// field it is the value of: 'x', 'pos.x'.
func structPaths(def *RecDef) []string {
	names := make([]string, len(def.Params))
	for i, p := range def.Params {
		names[i] = p.Display
	}
	for q, j := range def.Slots {
		names[j] = q
	}
	return names
}

// structElem is the struct whose value is the term v, an array's element.
func (fs *fstate) structElem(v static.Term) TyRec {
	r := structValue(v)
	for _, h := range fs.c.tyInvariants(r) {
		fs.assume(h) // the ranges of fixed-width fields
	}
	return r
}

// structValue is the struct whose value is the term v.
func structValue(v static.Term) TyRec {
	fields := v.Sort().StructFields()
	idx := make([]static.Term, len(fields))
	for i := range fields {
		idx[i] = static.Field(v, i)
	}
	return TyRec{v.Sort().StructName(), idx, true}
}

// storeElem records a write into the struct element ie of an array: the
// indices and slots in upd change. It returns the record to re-prove, if
// the array is a record's field (storeIntoRow); keep sees that record
// before the write.
func (fs *fstate) storeElem(ie *syntax.IndexE, upd map[int]static.Term, keep func(*binding)) *rowPlace {
	return fs.storeIntoRow(ie, func(el static.Term) static.Term {
		fields := make([]static.Term, len(el.Sort().StructFields()))
		for i := range fields {
			fields[i] = static.Field(el, i)
			if t, ok := upd[i]; ok {
				fields[i] = t
			}
		}
		return static.Struct(el.Sort(), fields)
	}, keep)
}

// trackedElem is the struct sort of the element that the place e is or is
// inside of ('p[i]', 'p[i].pos.x'), when its array's contents are tracked.
func (fs *fstate) trackedElem(e syntax.Expr) (*syntax.IndexE, static.Sort, bool) {
	ie := elemRoot(e)
	if ie == nil || fs.rowIdx[ie] == nil {
		return nil, 0, false // index records every read of a tracked element
	}
	r, ok := fs.elemReads[ie]
	if !ok {
		return nil, 0, false
	}
	s, ok := fs.c.structSort(r.Name)
	return ie, s, ok
}

// assignElemField records 'p[i].x = v' and 'p[i].pos = w', checked already
// (assignField), in the contents of p.
func (fs *fstate) assignElemField(fe *syntax.FieldE, vt Ty, pos diag.Pos) {
	ie, s, ok := fs.trackedElem(fe)
	if !ok {
		return
	}
	var parts []string
	for x := syntax.Expr(fe); x != syntax.Expr(ie); {
		f := x.(*syntax.FieldE)
		parts = append([]string{f.Field}, parts...)
		x = f.X
	}
	path := strings.Join(parts, ".")
	upd := map[int]static.Term{}
	for i, f := range s.StructFields() {
		if f.Name == path {
			upd[i] = fs.storedAs(f.Sort, vt)
		} else if rest, ok := strings.CutPrefix(f.Name, path+"."); ok {
			upd[i] = fs.fresh("", f.Sort)
			if r, isRec := vt.(TyRec); isRec {
				for j, q := range structPaths(fs.c.recs.at(r.Name)) {
					if q == rest {
						upd[i] = r.Idx[j]
					}
				}
			}
		}
	}
	if rp := fs.storeElem(ie, upd, nil); rp != nil {
		fs.reprove(rp.b, rp.before, rp.parts, pos)
	}
}

// structIdx is the term of the struct value t, if it has one.
func (c *checker) structIdx(t TyRec) static.Term {
	if s, ok := c.structSort(t.Name); ok {
		return static.Struct(s, t.Idx)
	}
	return nil
}

// convWhole converts e where the whole value of a struct may stand: an
// argument of same_value, the v of a[i := v]. Elsewhere a contract names a
// struct's fields.
func convWhole(e syntax.Expr, look lookupFn, implicit implicitFn) static.Term {
	switch e := e.(type) {
	case *syntax.VarE:
		if s, ok := look(e.Name); ok && s.whole != nil {
			return s.whole
		}
	case *syntax.IndexE:
		return convElem(e, look, implicit)
	case *syntax.FieldE:
		if t := wholeAt(e, look, ""); t != nil {
			return t
		}
	case *syntax.CallE:
		if e.Name == "old" && len(e.Args) == 1 {
			if t := wholeAt(e.Args[0], look, "old "); t != nil {
				return t
			}
		}
	}
	return conv(e, look, implicit)
}

// wholeAt is the value of the struct at the path e, 'o.value' or
// 'r.at.pos' (before the call, when when is "old "), nil if there is none
// with a static value.
func wholeAt(e syntax.Expr, look lookupFn, when string) static.Term {
	root, parts := fieldPath(e)
	if root == nil {
		return nil
	}
	s, ok := look(when + root.Name)
	if !ok {
		return nil
	}
	if len(parts) == 0 {
		return s.whole
	}
	if s, ok = lookField(s, parts); !ok || s.structOf == 0 {
		return nil
	}
	sf := s.structOf.StructFields()
	fields := make([]static.Term, len(sf))
	for i, f := range sf {
		v, ok := lookField(s, strings.Split(f.Name, "."))
		if !ok || v.term == nil {
			return nil
		}
		fields[i] = v.term
	}
	return static.Struct(s.structOf, fields)
}

// convElemField converts 'p[k].x' and 'old(p)[k].pos.x': a field of an
// element of contents. ok is false when e is not of that form.
func convElemField(e *syntax.FieldE, look lookupFn, implicit implicitFn) (t static.Term, ok bool) {
	ie := elemRoot(e)
	if ie == nil {
		return nil, false
	}
	if v, isVar := ie.Arr.(*syntax.VarE); isVar {
		if s, found := look(v.Name); found && s.opaque {
			throwIf(true, diag.Errorf(e.Pos, "'%s' has no static value: the elements of '%s' are not tracked", describe(e), v.Name).
				Note("contracts name fields of the elements of an extern struct array, when the struct has no str field").
				Note("an element of an array of records is known by the record's invariant: state the fact there, 'type t requires x >= 0.0 { x: float }'"))
		}
	}
	arr := conv(ie.Arr, look, implicit)
	if !arr.Sort().IsStructArray() {
		return nil, false
	}
	el := convElem(ie, look, implicit)
	path := strings.TrimPrefix(describe(e), describe(ie)+".")
	part := false
	for i, f := range el.Sort().StructFields() {
		if f.Name == path {
			return static.Field(el, i), true
		}
		part = part || strings.HasPrefix(f.Name, path+".")
	}
	if part {
		throw(diag.Errorf(e.Pos, "'%s' is a whole struct; in a static expression name one of its fields, like '%s.%s'", describe(e), describe(e), firstUnder(el.Sort(), path)))
	}
	errf(e.Pos, "%s has no field '%s'", el.Sort(), path)
	return nil, false
}

// firstUnder is the first field below path in the struct sort s.
func firstUnder(s static.Sort, path string) string {
	for _, f := range s.StructFields() {
		if rest, ok := strings.CutPrefix(f.Name, path+"."); ok {
			return rest
		}
	}
	return ""
}

// wholeStruct is the error for an element p[k] of an array of structs
// where a contract needs a number: dropped in an instance of a generic,
// like any clause about values without one (opaque.go).
func wholeStruct(e *syntax.IndexE, s static.Sort) {
	throwIf(true, diag.Errorf(e.Pos, "'%s' is a whole %s; in a static expression name a field, like '%s.%s'", describe(e), s, describe(e), s.StructFields()[0].Name).
		Note("same_value(a, b) compares two whole structs"))
}
