// Package check implements Tygin's type checker: integer-indexed
// dependent types discharged by SMT, linear arrays, lemmas, and
// termination metrics.
package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Ty is an internal (elaborated) type.
type Ty interface{ isTy() }

// TyInt is an int equal to Idx. Fixed names the fixed-width type
// ("u8", ...) the value was received as (a parameter, result, field or
// element of that type, to_W/wrap_W), so a plain 'var' of it keeps the
// range; arithmetic gives a plain int ("").
type TyInt struct {
	Idx   static.Term
	Fixed string
}

type TyBool struct{ Idx static.Term } // a bool equal to Idx
type TyUnit struct{}
type TyStr struct{}

// TyFloat is a C double, or with W32 an f32 (a C float). Idx is its
// value, a term of sort SFloat (SF32), or nil for "some float" (float.go;
// types in signatures and field templates). The two widths never mix.
type TyFloat struct {
	Idx static.Term
	W32 bool
}
type TyArr struct { // a heap array of Len elements; linear unless borrowed
	Elem Elem
	Len  static.Term
	Data static.Term // the contents, when tracked (dataSort; nil otherwise)
}

// TyData is the contents of an array (an SMT array term) as a lemma or
// axiom parameter: 'a: arr(int)' without a length. It is erased and
// owns nothing, so it is copied freely and only used statically.
// Len is its length when known: a 'seq(int)' parameter of a lemma
// (len(s)), or a ghost snapshot of an array or a slice; nil otherwise.
type TyData struct{ Idx, Len static.Term }

func (TyData) isTy() {}

// dataSort reports the sort of an array's contents, if they are tracked:
// int, bool and float arrays, texts (bytes), arrays of simple enums, whose
// contents are their tags (ints; each read assumes the tag range), and
// arrays of extern structs (structarr.go).
func (c *checker) dataSort(el Elem) (static.Sort, bool) {
	switch el.Kind {
	case syntax.RInt, syntax.RByte, syntax.RU64, syntax.RI128: // a text's bytes are ints in 0..255
		return static.SArrInt, true
	case syntax.RBool:
		return static.SArrBool, true
	case syntax.RFloat:
		return static.SArrFloat, true
	case syntax.RF32:
		return static.SArrF32, true
	case syntax.RRec:
		if s, ok := c.structSort(el.Name); ok {
			return static.ArrayOf(s), true // structarr.go
		}
	case syntax.REnum:
		if c.tagElem(el.Name) {
			return static.SArrInt, true
		}
	case syntax.RTup: // scalar parts: a struct per element (tuparr.go)
		if s, ok := c.tupStructSort(el); ok {
			return static.ArrayOf(s), true
		}
	case syntax.RArr: // an array of arrays or texts: the rows (rows.go)
		if s, ok := c.rows2D(el); ok {
			return s, true // contents and lengths
		}
		return static.SArrInt, true // the lengths only
	}
	return 0, false
}

// tagElem reports whether the enum name is simple (tag-indexed, no
// payloads), so that an array of it has tracked contents: the tags.
// It reads the declaration, so it works before the enum's payloads are
// elaborated (record slots are made first, group.go).
func (c *checker) tagElem(name string) bool {
	def, ok := c.enums.get(name)
	if !ok || def == nil || def.Decl == nil || def.Arch != nil || def.Dyn != "" {
		return false
	}
	return len(def.Decl.Variants) > 0 && simpleDecl(def.Decl)
}

// simpleDecl reports whether an enum declaration is simple: indexed by
// its tag (no index parameters) and without payloads.
func simpleDecl(ed *syntax.EnumDecl) bool {
	if len(ed.Params) > 0 {
		return false
	}
	for _, v := range ed.Variants {
		if len(v.Fields) > 0 {
			return false
		}
	}
	return true
}

// markElems gives the contents var v of an array of a simple enum its
// variant names, so a counterexample shows [1: Blue, others: Red].
func (c *checker) markElems(v *static.Var, el Elem) {
	if v.Names == nil && el.Kind == syntax.REnum && c.tagElem(el.Name) {
		v.Names = c.enums.at(el.Name).names()
	}
}

// tagElemType is tagElem for an element written as a type: a plain
// name without indices or type arguments.
func (c *checker) tagElemType(t syntax.TypeExpr) (string, bool) {
	n, ok := t.(*syntax.TNamed)
	if !ok || len(n.Args) > 0 || len(n.TypeArgs) > 0 || !c.tagElem(n.Name) {
		return "", false
	}
	return n.Name, true
}

// Elem is an array element type. Elements carry no indices: int, bool,
// str, an enum (Name), a record (Name) or a text (textItem), each read
// with fresh indices. Arrays of linear values (linear enums, records,
// texts) never copy an element: a[i] is a place that borrows it, and
// replace(a, i, v) swaps one out (linarr.go).
//
// A function value is an element too (Kind RFn, Name the type's key,
// which starts with its kind): copyable ones like ints, linear ones
// ('own fn', 'once fn') like records.
type Elem struct {
	Kind syntax.RKind // RInt, RBool, RStr, RFloat, REnum, RRec, RFn, or RArr for a row (rows.go)
	Name string       // for REnum and RRec; "text" or "arr(int)" for a row; the key for RFn
}

// textItem is the element of an array of texts, arr(text, n).
var textItem = Elem{Kind: syntax.RArr, Name: "text"}

// linElem reports whether array elements of kind el are linear (a
// linear enum, a record or a text).
func (c *checker) linElem(el Elem) bool {
	switch el.Kind {
	case syntax.RRec:
		return !c.isCStruct(el.Name) // an extern struct is copied (cstruct.go)
	case syntax.RArr:
		return true
	case syntax.REnum:
		def, ok := c.enums.get(el.Name)
		return ok && def != nil && def.Linear
	case syntax.RFn:
		return syntax.FnKeyKind(el.Name) != ""
	case syntax.RTup:
		return c.tupLinElem(el) // tuparr.go
	}
	return false
}

// elemRT is the runtime type of an element.
func elemRT(el Elem) *syntax.RType {
	if el == textItem {
		return &syntax.RType{Kind: syntax.RArr, Elem: &syntax.RType{Kind: syntax.RByte}}
	}
	if isRow(el) {
		return &syntax.RType{Kind: syntax.RArr, Elem: elemRT(innerOf(el))}
	}
	if tr, ok := syntax.DynKey(el.Name); ok && el.Kind == syntax.REnum {
		return &syntax.RType{Kind: syntax.RDyn, Name: tr}
	}
	if el.Kind == syntax.RFn { // a tl_fn; Name is its kind (cgen: drops)
		return &syntax.RType{Kind: syntax.RFn, Name: syntax.FnKeyKind(el.Name)}
	}
	if el.Kind == syntax.RTup { // tuparr.go
		ps := tupParts(el)
		rt := &syntax.RType{Kind: syntax.RTup, Elems: make([]*syntax.RType, len(ps))}
		for i, p := range ps {
			rt.Elems[i] = elemRT(p)
		}
		return rt
	}
	return &syntax.RType{Kind: el.Kind, Name: el.Name}
}

// elemOfTy is the element type for a value of type t, if arrays can
// hold such values.
func elemOfTy(t Ty) (Elem, bool) {
	if f, ok := t.(TyFn); ok {
		return Elem{Kind: syntax.RFn, Name: f.key}, true
	}
	return elemOfRT(rtOf(t))
}

// TyRec is a value of a user record type; linear unless borrowed,
// except an extern struct (Copy), which is a plain C value (cstruct.go).
type TyRec struct {
	Name string
	Idx  []static.Term
	Copy bool
}

// TyEnum is a value of a sum type. For an enum indexed by its tag
// (declared without parameters) Idx is [tag]; otherwise Idx holds the
// declared indices. Lin is set for a linear enum (one whose payloads
// hold itself or another linear enum): its values live on the heap and
// are used up exactly once, like arrays. Other enums are copied freely.
type TyEnum struct {
	Name string
	Idx  []static.Term
	Lin  bool
}

// TyTup is a tuple of results.
type TyTup struct{ Elems []Ty }

func (TyRec) isTy()  {}
func (TyEnum) isTy() {}
func (TyChan) isTy() {}
func (TyTup) isTy()  {}

func isLinear(t Ty) bool {
	switch t := t.(type) {
	case TyRec:
		return !t.Copy
	case TyArr, TyChan, TyFile, TyHandle:
		return true
	case TyEnum:
		return t.Lin
	case TyFn:
		return t.lin()
	case TyTup:
		for _, e := range t.Elems {
			if isLinear(e) {
				return true
			}
		}
	}
	return false
}

func (TyInt) isTy()   {}
func (TyBool) isTy()  {}
func (TyUnit) isTy()  {}
func (TyNever) isTy() {}
func (TyStr) isTy()   {}
func (TyFloat) isTy() {}
func (TyArr) isTy()   {}

func elemName(e Elem) string {
	switch e.Kind {
	case syntax.RBool:
		return "bool"
	case syntax.RStr:
		return "str"
	case syntax.RFloat:
		return "float"
	case syntax.RF32:
		return "f32"
	case syntax.RU64:
		return "u64"
	case syntax.RI128:
		return "i128"
	case syntax.REnum, syntax.RRec:
		return e.Name
	case syntax.RByte:
		return "byte"
	case syntax.RArr: // "text" or "arr(int)" (rows.go)
		return e.Name
	case syntax.RFn, syntax.RTup:
		return e.Name
	}
	if e.Name != "" { // u8, i32, ... (fixed.go)
		return e.Name
	}
	return "int"
}

// elemOfRT is the element type for a value of runtime type rt, if
// arrays can hold such values.
func elemOfRT(rt *syntax.RType) (Elem, bool) {
	switch rt.Kind {
	case syntax.RInt, syntax.RBool, syntax.RStr, syntax.RFloat, syntax.RF32, syntax.REnum, syntax.RRec, syntax.RU64, syntax.RI128:
		return Elem{rt.Kind, rt.Name}, true
	case syntax.RDyn: // a trait object is an element like a linear enum
		return Elem{syntax.REnum, syntax.DynName(rt.Name)}, true
	case syntax.RTup:
		return tupElemOfRT(rt) // tuparr.go
	case syntax.RArr:
		if rt.Elem != nil && rt.Elem.Kind == syntax.RByte {
			return textItem, true
		}
		if rt.Elem != nil {
			if in, ok := elemOfRT(rt.Elem); ok { // rows of texts, records, rows: arr(arr(text))
				return rowItem(in), true // an array of arrays (rows.go)
			}
		}
	}
	return Elem{}, false
}

func tyString(t Ty) string {
	switch t := t.(type) {
	case TyInt:
		return fmt.Sprintf("int(%s)", t.Idx)
	case TyBool:
		return fmt.Sprintf("bool(%s)", t.Idx)
	case TyUnit:
		return "unit"
	case TyStr:
		return "str"
	case TyFloat:
		return floatName(t.W32)
	case TyU64:
		return fmt.Sprintf("u64(%s)", t.Idx)
	case TyI128:
		return fmt.Sprintf("i128(%s)", t.Idx)
	case TyArr:
		if t.Elem.Kind == syntax.RByte {
			return fmt.Sprintf("text(%s)", t.Len)
		}
		return fmt.Sprintf("arr(%s, %s)", elemName(t.Elem), t.Len)
	case TyFile:
		return t.Name()
	case TyHandle:
		return t.Name
	case TyData:
		return t.Idx.Sort().String()
	case TyRec:
		// The contents of the arrays inside are indices too, but they are
		// not written in types, so they are not shown.
		return indexed(t.Name, noContents(t.Idx))
	case TyEnum:
		return indexed(archDisplay(t.Name), noContents(t.Idx))
	case TyChan:
		return t.String()
	case TyTup:
		parts := make([]string, len(t.Elems))
		for i, x := range t.Elems {
			parts[i] = tyString(x)
		}
		return "(" + strings.Join(parts, ", ") + ")"
	case TyFn:
		return t.text
	case TyErr:
		return "<error>"
	}
	return "?"
}

// typeText is tyString for messages: the values of the payloads of an
// ordinary enum are indices that no type writes ('reply', not 'reply(3,
// 0)'), so they are left out. A generic enum's say what the instance
// holds ('option[int](Some, 3)').
func (c *checker) typeText(t Ty) string {
	var shown func(t Ty) Ty
	shown = func(t Ty) Ty {
		switch t := t.(type) {
		case TyEnum:
			if def := c.enums.at(t.Name); def != nil && def.Generic == "" && len(t.Idx) == len(def.Params) {
				return TyEnum{t.Name, t.Idx[:len(t.Idx)-def.Extra], t.Lin}
			}
		case TyTup:
			es := make([]Ty, len(t.Elems))
			for i, x := range t.Elems {
				es[i] = shown(x)
			}
			return TyTup{es}
		}
		return t
	}
	return tyString(shown(t))
}

// noContents drops the indices that are array contents (slots).
func noContents(idx []static.Term) []static.Term {
	var out []static.Term
	for _, x := range idx {
		if !x.Sort().IsArray() && !x.Sort().Is2D() {
			out = append(out, x)
		}
	}
	return out
}

func indexed(name string, idx []static.Term) string {
	if len(idx) == 0 {
		return name
	}
	parts := make([]string, len(idx))
	for i, x := range idx {
		parts[i] = x.String()
	}
	return name + "(" + strings.Join(parts, ", ") + ")"
}

// shape names the type without indices, for mismatch messages.
func shape(t Ty) string {
	switch t := t.(type) {
	case TyInt:
		return "int"
	case TyU64:
		return "u64"
	case TyI128:
		return "i128"
	case TyBool:
		return "bool"
	case TyArr:
		if t.Elem.Kind == syntax.RByte {
			return "text"
		}
		return "arr(" + elemName(t.Elem) + ", _)"
	case TyRec:
		return t.Name
	case TyEnum:
		return archDisplay(t.Name)
	case TyChan:
		return t.shape()
	case TyFn:
		return t.shape
	case TyNever:
		return "'" + t.by + "', whose type is not known here"
	case TyTup:
		parts := make([]string, len(t.Elems))
		for i, x := range t.Elems {
			parts[i] = shape(x)
		}
		return "(" + strings.Join(parts, ", ") + ")"
	}
	return tyString(t)
}

func rtOf(t Ty) *syntax.RType {
	switch t := t.(type) {
	case TyInt:
		return &syntax.RType{Kind: syntax.RInt}
	case TyBool:
		return &syntax.RType{Kind: syntax.RBool}
	case TyUnit:
		return &syntax.RType{Kind: syntax.RUnit}
	case TyStr:
		return &syntax.RType{Kind: syntax.RStr}
	case TyFloat:
		return floatRT(t.W32)
	case TyU64:
		return &syntax.RType{Kind: syntax.RU64}
	case TyI128:
		return &syntax.RType{Kind: syntax.RI128}
	case TyArr:
		return &syntax.RType{Kind: syntax.RArr, Elem: elemRT(t.Elem)}
	case TyFile:
		return &syntax.RType{Kind: syntax.RFile, Name: t.Kind}
	case TyHandle:
		return &syntax.RType{Kind: syntax.RHandle, Name: t.Name}
	case TyRec:
		return &syntax.RType{Kind: syntax.RRec, Name: t.Name}
	case TyEnum:
		if tr, ok := syntax.DynKey(t.Name); ok {
			return &syntax.RType{Kind: syntax.RDyn, Name: tr}
		}
		return &syntax.RType{Kind: syntax.REnum, Name: t.Name}
	case TyChan:
		name := "recv"
		if t.Send {
			name = "send"
		}
		if t.Task {
			name = "task"
		}
		return &syntax.RType{Kind: syntax.RChan, Name: name, Elem: t.msgRT()}
	case TyTup:
		r := &syntax.RType{Kind: syntax.RTup}
		for _, e := range t.Elems {
			r.Elems = append(r.Elems, rtOf(e))
		}
		return r
	case TyFn:
		return t.rt
	}
	return &syntax.RType{}
}

func substTy(t Ty, m map[string]static.Term) Ty {
	switch t := t.(type) {
	case TyInt:
		return TyInt{Idx: static.Subst(t.Idx, m), Fixed: t.Fixed}
	case TyBool:
		return TyBool{static.Subst(t.Idx, m)}
	case TyU64:
		return TyU64{static.Subst(t.Idx, m)}
	case TyI128:
		return TyI128{static.Subst(t.Idx, m)}
	case TyFloat:
		if t.Idx != nil {
			return TyFloat{static.Subst(t.Idx, m), t.W32}
		}
		return t
	case TyData:
		var n static.Term
		if t.Len != nil {
			n = static.Subst(t.Len, m)
		}
		return TyData{Idx: static.Subst(t.Idx, m), Len: n}
	case TyArr:
		var data static.Term
		if t.Data != nil {
			data = static.Subst(t.Data, m)
		}
		return TyArr{t.Elem, static.Subst(t.Len, m), data}
	case TyRec:
		return TyRec{t.Name, substAll(t.Idx, m), t.Copy}
	case TyEnum:
		return TyEnum{t.Name, substAll(t.Idx, m), t.Lin}
	case TyChan:
		if t.Count != nil {
			t.Count = static.Subst(t.Count, m)
		}
		return t
	case TyTup:
		es := make([]Ty, len(t.Elems))
		for i, x := range t.Elems {
			es[i] = substTy(x, m)
		}
		return TyTup{es}
	}
	return t
}

func substAll(ts []static.Term, m map[string]static.Term) []static.Term {
	out := make([]static.Term, len(ts))
	for i, x := range ts {
		out[i] = static.Subst(x, m)
	}
	return out
}

// RecDef is an elaborated record type. Field types and invariants are
// terms over Params.
type RecDef struct {
	Decl       *syntax.TypeDecl
	Params     []*static.Var
	ParamEnums []*EnumDef // the enum sort of each parameter, or nil
	Inv        []static.Term
	Fields     []FieldDef
	// Req are the conjuncts of the declared 'requires', which start at
	// Inv[reqAt] (vacuous.go).
	Req   []reqPart
	reqAt int
	// For an instance of a generic record: the template and arguments.
	Generic  string
	TypeArgs map[string]syntax.TypeExpr
	// Extra counts the trailing Params that are not declared: the
	// contents of array fields (see Slots) and the indices of fields
	// whose type is a type parameter (see promote).
	Extra int
	// Slots maps the path of an int/bool array inside the record
	// ("items", or "book.limits" through a record field) to the index
	// of Params that holds its contents (see recSlots). Paths lists them
	// in order.
	Slots map[string]int
	Paths []string
	// Rows marks the slots that hold the rows' lengths of an array of
	// arrays or texts rather than contents (rows.go).
	Rows map[string]bool
	// Cells marks those whose rows' contents say all of them (rowSym).
	Cells map[string]bool
	// Frozen lists, in order, the slots (also in Slots) of the enums held
	// in the record ("b.Full.a" for a field b: box): read-only, since a
	// payload never changes in place, so writes and calls leave them be.
	// So are lengths, the indices of a record in a field, and the bytes
	// of the texts, whose paths ("code", "item.code") Texts lists too.
	Frozen []string
	Texts  []string
	// slotBusy is set while recSlots works on the record.
	slotBusy bool
	look     lookupFn // for the invariant, which is elaborated after spec fns
	// instance: an instance of a generic record, whose invariant drops
	// conjuncts about contents it does not track (opaque.go): InvDropped.
	instance   bool
	InvDropped []syntax.Expr
}

// FieldDef is a record field or a variant's payload field. Ty is a
// template over the owner's indices; Holes are its unconstrained parts
// ('int' rather than 'int(p)') and get fresh variables at every use.
// Hyps (such as 'nat' being >= 0) are proved when a value is built and
// assumed when it is read.
type FieldDef struct {
	Name  string
	Ty    Ty
	Holes []*static.Var
	Hyps  []static.Term // the range of a nat or u8, i32, ... field
	Fixed string        // "u8", "i32", ... for a fixed-width field ("" for nat)
}

func inst(params []*static.Var, idx []static.Term) map[string]static.Term {
	m := map[string]static.Term{}
	for i, v := range params {
		m[v.ID] = idx[i]
	}
	return m
}

func (r *RecDef) inst(idx []static.Term) map[string]static.Term { return inst(r.Params, idx) }

func (r *RecDef) field(name string) (FieldDef, bool) {
	for _, f := range r.Fields {
		if f.Name == name {
			return f, true
		}
	}
	return FieldDef{}, false
}

// EnumDef is an elaborated enum. A tag-indexed enum has a single
// parameter, its tag, and variant j's Where is 'tag == j'.
type EnumDef struct {
	Decl       *syntax.EnumDecl
	Name       string
	Params     []*static.Var
	ParamEnums []*EnumDef
	Tagged     bool
	Variants   []*VariantDef
	// Simple enums (tag-indexed, no payloads) support ==, < (by tag) and print.
	Simple bool
	// Inv constrains the declared indices (ranges of enum-sorted ones,
	// and n >= 0 for an index declared 'n: nat').
	Inv []static.Term
	// Linear: a payload holds this enum itself or another linear enum.
	Linear bool
	// For an instance of a generic enum: the template and arguments.
	Generic  string
	TypeArgs map[string]syntax.TypeExpr
	// Extra counts the trailing Params that are not declared: the
	// indices of payloads whose type is a type parameter (see promote).
	Extra int
	// Arch is set for the archetype of a bounded type parameter
	// (bounds.go): no variants, no indices.
	Arch *archInfo
	// Dyn is the trait of a trait object's type 'dyn Tr' (dyn.go): no
	// variants, no indices, linear.
	Dyn string
	// DynFixed are the associated types a trait object fixes, by name
	// ('dyn Iter[Item = int]': Item is int), resolved.
	DynFixed map[string]syntax.TypeExpr
	// Slots maps the path of an array in a payload ("Full.a"; "Full.o.items"
	// inside a record payload; "Full.a.len" for the length of an 'arr(int)')
	// to the index of Params that holds its contents or length (see
	// enumSlots). They are counted in Extra; Paths lists them in order.
	Slots map[string]int
	Paths []string
	// Scalars lists, in order, the slots that hold a payload's int or
	// bool value ("Failed.code"), the variant of an enum in a payload, or
	// an index of a record or enum there ("Full.b@n"). They reach the
	// enum that holds this one in a payload, and a record that holds it
	// in a field, as slots written with the field (recSlots).
	Scalars []string
	// slots is the state of enumSlots: slotsPending for a shell of a type
	// group whose slots are not made yet, slotsBusy while they are made.
	slots int
}

type VariantDef struct {
	Enum   *EnumDef
	Name   string
	Tag    int
	Fields []FieldDef
	// Locals are the variant's own indices: names in its payload types
	// that are not enum parameters, like m in 'Cons(tail: list(m))'.
	// Fields and Where may mention them; they are solved from the payload
	// when a value is built, and are fresh in each 'match' arm.
	Locals []*static.Var
	Where  static.Term // over Enum.Params and Locals
}

func (e *EnumDef) inst(idx []static.Term) map[string]static.Term { return inst(e.Params, idx) }

func (e *EnumDef) names() []string {
	out := make([]string, len(e.Variants))
	for i, v := range e.Variants {
		out[i] = v.Name
	}
	return out
}

func (e *EnumDef) variant(name string) *VariantDef {
	for _, v := range e.Variants {
		if v.Name == name {
			return v
		}
	}
	return nil
}

func (v *VariantDef) tagConst() static.Term {
	return static.EnumC{V: int64(v.Tag), Name: v.Name}
}

func (v *VariantDef) fieldNames() []string {
	out := make([]string, len(v.Fields))
	for i, f := range v.Fields {
		out[i] = f.Name
	}
	return out
}

// TruncDiv models C's truncating division (static.TruncDiv: shown as
// "a / b", expanded over SMT's Euclidean div for the solver).
func TruncDiv(a, b static.Term) static.Term { return static.TruncDiv(a, b) }

// TruncMod is C's % : a - b*trunc(a/b), shown as "a % b".
func TruncMod(a, b static.Term) static.Term { return static.TruncMod(a, b) }

// ParamSig is an elaborated parameter.
type ParamSig struct {
	Name   string
	Ty     Ty
	Borrow bool
	// Post is the contents of a borrowed array after the call, for a
	// function that may write to it (nil: the call leaves it unchanged).
	Post *static.Var
	// PostIdx is the same for a borrowed record: for each index that is
	// the contents of an array inside it (RecDef.Slots), its value after
	// the call (nil entries for the other indices).
	PostIdx []*static.Var
}

// Sig is an elaborated function signature. All static terms are over
// Statics (universal) and, for RetTy/Ens, RetVars (existential).
type Sig struct {
	Decl    *syntax.FnDecl
	Index   int
	Statics []*static.Var
	Names   map[string]*static.Var // user-visible static names (for f[n = e] and assertions)
	Hyps    []static.Term
	HypWhy  map[int]string // Hyps entries that come from a parameter's type (nat, u8, ...), for messages
	// Req are the conjuncts of the user's 'requires', which start at
	// Hyps[reqAt] (vacuous.go).
	Req     []reqPart
	reqAt   int
	EnsWhy  map[string]string // range facts of a result type (nat, u8, ...) by term text, for messages
	Params  []ParamSig
	RetTy   Ty
	RetVars []*static.Var
	Ens     []static.Term
	// EnsPos are the positions of the user's 'ensures' conjuncts, the
	// last len(EnsPos) clauses of Ens (in an instance of a generic some
	// conjuncts may be dropped, opaque.go).
	EnsPos []diag.Pos
	// Dropped are the 'ensures' conjuncts dropped in this instance.
	Dropped []syntax.Expr
	// ReqDropped are the 'requires' conjuncts dropped in this instance
	// (callers do not prove them; a dyn call must never meet one, dyn.go).
	ReqDropped []syntax.Expr
	// Slices are the bounds obligations of the slices a[i..j] in the
	// 'requires' and 'ensures', proved at the start of the body
	// (sigSlices, spec.go).
	Slices []sliceGoal
	Dec    []static.Term // lexicographic measure tuple; empty: none
	// Inferred counts the clauses of Ens, just before the user's
	// 'ensures', that an instance of a generic gets from passThrough.
	Inferred int
	// Arch: an instance whose type arguments mention archetypes
	// (bounds.go); it is checked but never compiled. ArchRoot: the
	// instance that checks a bounded generic against its bounds.
	Arch, ArchRoot bool
	// from is the function whose body first needed this instance, and gen
	// the generic it is an instance of (growing, generic.go).
	from *Sig
	gen  *syntax.FnDecl
	// Partial: some 'requires', 'ensures' or 'decreases' clause had an
	// error and was left out (nil: none). See partialSig.
	Partial *partialSig
}

// partialSig records the clauses of a signature that had errors
// (sig.go). The errors are reported once, with the declaration; the
// clauses are dropped, so callers neither prove nor assume them, and
// the goals that could depend on them are not reported (poison).
type partialSig struct {
	errs []*diag.Error
	// req: the statics a dropped 'requires' may constrain; the body
	// treats them as poison.
	req []*static.Var
	// ens: an 'ensures' was dropped; what a call learns about its
	// results and written arguments is poison at the caller.
	ens bool
	// dec: the 'decreases' measure was dropped (all of it): calls in the
	// recursive group are not checked for termination.
	dec bool
	// types: a parameter or result type had an error (reported, the
	// value is TyErr); errors in the clauses after it are not reported.
	types bool
}
