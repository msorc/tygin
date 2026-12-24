package check

import (
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Arrays of extern structs and of records.
//
// The contents of an 'arr(vec3, n)' are tracked: an element is one value
// of the struct's sort (static/struct.go), and a contract names its
// fields, 'p[k].x'. A read gives a struct whose slots are the fields of that value, so all that is known of a struct in a
// variable is known of one read from an array.
//
// A struct qualifies when all of it has a static value: no str field.
// Otherwise two elements could differ where no term
// shows it, and same_value would be wrong. A record qualifies when each
// field is a scalar, a simple enum, a text, an array with contents or such a
// record (scalarRec). In arrays of other structs and records every read is
// fresh.
//
// Records stay linear: a[i] is a place (linarr.go), whole elements move
// only through replace, arr_push and arr_pop, which record what they
// store. Their invariants hold for every element that exists, since each
// write in place proves the element's again (assignField, writtenArgs);
// so a read in bounds assumes it (structElem), but contents alone say
// nothing of it (snapElem).
//
// An element is also a place: 'p[i].x = v', 'p[i].pos.x = v' and a call
// 'move(p[i])' that may write what it borrows change the contents. They
// go back through storeElem. A loop or a callee that writes elements only
// that way (deepPlace, rows.go) forgets the contents like one that writes
// 'p[i] = v'.

// structSort is the sort of the values of the extern struct or record name, if its
// arrays' contents are tracked.
func (c *checker) structSort(name string) (static.Sort, bool) {
	if s, ok := c.structSorts.Load(name); ok {
		return s.(static.Sort), true
	}
	def, ok := c.recs.get(name)
	if !ok || def == nil || def.Decl == nil {
		return 0, false
	}
	if def.Decl.CStruct {
		c.recSlots(def, nil) // also makes the generic instances that its fields name
		if def.slotBusy || !c.allStatic(def.Decl) {
			return 0, false
		}
	} else {
		if _, no := c.noStructSort.Load(name); no {
			return 0, false
		}
		if !c.scalarRec(def.Decl) {
			// Kept: a record's slots and the types of its values are made at
			// different times, and must agree.
			c.noStructSort.Store(name, true)
			return 0, false
		}
		c.recSlots(def, nil)
	}
	names := structPaths(def)
	fields := make([]static.StructField, len(def.Params))
	for i, p := range def.Params {
		fields[i] = static.StructField{Name: names[i], Sort: p.S, Enum: p.Names}
		if ed := def.ParamEnums[i]; ed != nil {
			fields[i].Enum = ed.names()
		}
	}
	s := static.StructSort(name, fields)
	c.structSorts.Store(name, s)
	return s, true
}

// scalarRec reports whether an element of an array of the record td is one
// value, like an extern struct's: each field is a scalar, a simple enum, a
// text, an array with contents (arrSlot) or such a record without indices, and
// each index of td is the value of just one field ('price: int(p)', 'state:
// State(s)'; carriers). Another record holds something that no field of a
// solver datatype stands for (a str, a payload, an index that is no field), so
// its arrays stay untracked. A record cannot hold itself through an array
// (rejected before), so this ends.
func (c *checker) scalarRec(td *syntax.TypeDecl) bool {
	if len(td.Fields) == 0 {
		return false
	}
	if _, ok := carriers(td); !ok && len(td.Params) > 0 {
		return false
	}
	for i := range td.Fields {
		at := &td.Fields[i].Ty
		if t, ok := (*at).(*syntax.TNamed); ok && c.earlyGeneric(t) {
			*at = c.resolveType(t) // as recSlots would
		}
		switch t := (*at).(type) {
		case *syntax.TInt, *syntax.TNat, *syntax.TBool, *syntax.TU64, *syntax.TI128, *syntax.TFloat:
		case *syntax.TArr:
			if !c.arrSlot(t) {
				return false
			}
		case *syntax.TNamed:
			if t.Name == "text" {
				continue
			}
			if len(t.TypeArgs) > 0 {
				return false
			}
			if c.tagElem(t.Name) {
				continue
			}
			if _, ok := c.structSort(t.Name); !ok || len(c.recs.at(t.Name).Decl.Params) > 0 {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// arrSlot reports whether an array field of type t has a slot (recSlots).
func (c *checker) arrSlot(t *syntax.TArr) bool {
	if _, _, ok := c.slotElem(t.Elem); ok {
		return true
	}
	if _, isRow := t.Elem.(*syntax.TArr); isRow {
		return true
	}
	e, ok := t.Elem.(*syntax.TNamed)
	return ok && e.Name == "text" && len(e.Args) == 0
}

// carriers maps each index of the record td to the field whose value it
// is. ok is false when an index is not the value of exactly one field, or
// a field has another index than a bare name ('int(p + 1)').
func carriers(td *syntax.TypeDecl) (of map[string]string, ok bool) {
	of = map[string]string{}
	for _, f := range td.Fields {
		var idx syntax.Expr
		switch t := f.Ty.(type) {
		case *syntax.TInt:
			idx = t.Idx
		case *syntax.TBool:
			idx = t.Idx
		case *syntax.TU64:
			idx = t.Idx
		case *syntax.TI128:
			idx = t.Idx
		case *syntax.TNamed:
			if len(t.Args) > 1 {
				return nil, false
			}
			if len(t.Args) == 1 {
				idx = t.Args[0]
			}
		}
		if idx == nil {
			continue
		}
		v, isVar := idx.(*syntax.VarE)
		if !isVar || of[v.Name] != "" {
			return nil, false
		}
		of[v.Name] = f.Name
	}
	for _, p := range td.Params {
		if of[p.Name] == "" {
			return nil, false
		}
	}
	return of, len(of) == len(td.Params)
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
	var of map[string]string
	if !def.Decl.CStruct {
		of, _ = carriers(def.Decl)
	}
	for i, p := range def.Params {
		names[i] = p.Display
		if f := of[p.Display]; f != "" && i < len(def.Params)-def.Extra {
			names[i] = f // 'price' for the p of 'price: int(p)'
		}
	}
	for q, j := range def.Slots {
		names[j] = q
	}
	return names
}

// structElem is the struct or record whose value is the term v, an
// element of an array that exists (its index is in bounds). A record's
// invariant holds for it: whatever stored it there proved it.
func (fs *fstate) structElem(v static.Term) TyRec {
	r := structValue(v)
	r.Copy = fs.c.isCStruct(r.Name)
	for _, h := range fs.c.tyInvariants(r) {
		fs.assume(h) // for a struct, the ranges of fixed-width fields
	}
	return r
}

// snapElem is the element v of static contents, read in erased code: a
// plain value, whatever its type. Contents have entries at every index, so
// nothing says that a record's invariant holds for this one.
func (fs *fstate) snapElem(v static.Term) TyRec {
	if fs.c.isCStruct(v.Sort().StructName()) {
		return fs.structElem(v)
	}
	return structValue(v)
}

// structValue is the struct whose value is the term v, a value of proofs:
// copied freely.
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

// contentsNow is the term of the contents of the array at the place arr,
// as they are now, or nil if they are not tracked. The indices on the way
// are those of the last read of the place (fs.rowIdx).
func (fs *fstate) contentsNow(arr syntax.Expr) static.Term {
	switch x := arr.(type) {
	case *syntax.VarE:
		if b := fs.lookupBinding(x.Name); b != nil {
			if a, ok := b.ty.(TyArr); ok {
				return a.Data
			}
		}
	case *syntax.IndexE:
		if row := fs.elemTerm(x); row != nil && !row.Sort().IsStruct() {
			return static.RowCells(row)
		}
	case *syntax.FieldE:
		var r TyRec
		root, parts := fieldPath(x)
		if root == nil {
			ie := elemRoot(x)
			if ie == nil {
				return nil
			}
			el := fs.elemTerm(ie)
			if el == nil || !el.Sort().IsStruct() {
				return nil
			}
			r, parts = structValue(el), elemPath(x)
		} else {
			b := fs.lookupBinding(root.Name)
			if b == nil {
				return nil
			}
			if sb, rest, _, ok := fs.tupleStandIn(b, parts); ok {
				b, parts = sb, rest
			}
			if a, ok := b.ty.(TyArr); ok && len(parts) == 0 {
				return a.Data
			}
			rec, ok := b.ty.(TyRec)
			if !ok {
				return nil
			}
			r = rec
		}
		def, ok := fs.c.recs.get(r.Name)
		if !ok || def == nil {
			return nil // a tuple's struct
		}
		if j, ok := def.Slots[strings.Join(parts, ".")]; ok {
			return r.Idx[j]
		}
	}
	return nil
}

// elemTerm is the value that the element ie has now, if its array's
// contents are tracked.
func (fs *fstate) elemTerm(ie *syntax.IndexE) static.Term {
	i := fs.rowIdx[ie] // index keeps it for every read of such an element
	if i == nil {
		return nil
	}
	data := fs.contentsNow(ie.Arr)
	if data == nil || !writtenInside(data.Sort()) {
		return nil
	}
	return static.Select(data, i)
}

// elemNow is what the element ie, read as r, is now: a value computed since
// may have written into it.
func (fs *fstate) elemNow(ie *syntax.IndexE, r TyRec) TyRec {
	el := fs.elemTerm(ie)
	if el == nil || !el.Sort().IsStruct() || el.Sort().StructName() != r.Name {
		return r
	}
	return TyRec{r.Name, structValue(el).Idx, r.Copy}
}

// elemPath is the path of fields from the element that the place fe goes
// through to fe: 'pos', 'x' for 'p[i].pos.x'.
func elemPath(fe *syntax.FieldE) []string {
	var parts []string
	for x, ok := fe, true; ok; x, ok = x.X.(*syntax.FieldE) {
		parts = append([]string{x.Field}, parts...)
	}
	return parts
}

// putElem stores the indices js of b, the stand-in for the element ie
// (elemStandIn), into ie's array, if its contents are tracked. A write
// inside an element that did not come here would leave the old value in
// place for the checker.
func (fs *fstate) putElem(ie *syntax.IndexE, b *binding, js []int, keep func(*binding)) *rowPlace {
	r, ok := b.ty.(TyRec)
	if !ok || fs.elemTerm(ie) == nil {
		return nil
	}
	upd := map[int]static.Term{}
	for _, j := range js {
		upd[j] = r.Idx[j]
	}
	return fs.storeElem(ie, upd, keep)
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

// elemField is what the place e inside an element of contents ('p[k].x',
// 'old(p)[k].name') means in a static expression: the field of a record
// with that value. ok is false when e is not of that form, or its array's
// contents are not tracked.
func elemField(e syntax.Expr, look lookupFn, implicit implicitFn) (s sym, ok bool) {
	fe, isField := e.(*syntax.FieldE)
	if !isField {
		return sym{}, false
	}
	ie := elemRoot(fe)
	if ie == nil {
		return sym{}, false
	}
	if v, isVar := ie.Arr.(*syntax.VarE); isVar {
		if s, found := look(v.Name); !found || s.arrData == nil && s.term == nil {
			return sym{}, false // the caller has the error for it
		}
	}
	k, _ := look(checkerKey)
	arr := conv(ie.Arr, look, implicit)
	if k.c == nil || !arr.Sort().IsStructArray() {
		return sym{}, false
	}
	el := convElem(ie, look, implicit)
	if def, ok := k.c.recs.get(el.Sort().StructName()); !ok || def == nil {
		return sym{}, false // a tuple
	}
	return lookField(k.c.recParamSym(structValue(el)), elemPath(fe))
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
				Note("contracts name fields of the elements of an array of records unless a field is a str or an enum with payloads").
				Note("an element of another array of records is known by the record's invariant: state the fact there, 'type t requires x >= 0.0 { x: float }'"))
		}
	}
	arr := conv(ie.Arr, look, implicit)
	if !arr.Sort().IsStructArray() {
		return nil, false
	}
	if s, ok := elemField(e, look, implicit); ok {
		switch {
		case s.term != nil:
			return s.term, true
		case s.rows && !s.grid:
			noRows(s, e.Pos, describe(e))
		case s.arrData != nil:
			return s.arrData, true
		case s.isText:
			throwIf(true, fieldBytes(e.Pos, describe(e), ""))
		case s.opaque || s.arrLen != nil:
			throwIf(true, diag.Errorf(e.Pos, "'%s' is not an int, bool, float or simple-enum array inside '%s'", describe(e), describe(ie)))
		}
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
