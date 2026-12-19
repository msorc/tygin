package check

import (
	"fmt"
	"strconv"
	"strings"
	"sync"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Arrays of tuples.
//
// A tuple element is an Elem of kind RTup named by its type text
// ('(int, int)'); its parts are elements themselves (tupleElems), so
// they carry no indices: 'arr((int(k), int), n)' is an error, and facts
// about the parts are stated with 'forall k :: a[k].0 <= a[k].1'.
//
// When every part is a scalar with a static value (ints, fixed widths,
// u64, i128, bools, floats, simple enums, and tuples of those) the
// contents are tracked exactly like an array of extern structs
// (structarr.go): an element is one value of a struct sort whose fields
// are the parts' paths ("0", "1", "1.0"), 'a[i]' reads the parts of that
// value, 'a[i] = (x, y)' and 'a[i].0 = v' store into it, and contracts
// name 'a[k].0'. Other tuples are elements like records: linear when a
// part is (arr_empty, arr_push, replace, borrowed in place: 'a[i].1[j]',
// 'len(a[i].1)'), and read with fresh parts.

// tupleElems maps the name of a tuple element type to its parts. Names
// are the type's text, so the map is the same for every checker.
var tupleElems sync.Map // string -> []Elem

// tupElem is the element type of tuples with the given parts.
func tupElem(parts []Elem) Elem {
	names := make([]string, len(parts))
	for i, p := range parts {
		names[i] = elemName(p)
	}
	key := "(" + strings.Join(names, ", ") + ")"
	tupleElems.LoadOrStore(key, parts)
	return Elem{Kind: syntax.RTup, Name: key}
}

// tupParts are the parts of the tuple element el.
func tupParts(el Elem) []Elem {
	v, ok := tupleElems.Load(el.Name)
	if !ok {
		panic("check: unknown tuple element " + el.Name)
	}
	return v.([]Elem)
}

// tupElemOf is the element type of the tuple type t: its parts must be
// written without indices.
func (c *checker) tupElemOf(t *syntax.TTuple) Elem {
	parts := make([]Elem, len(t.Elems))
	for i, e := range t.Elems {
		indexed := false
		switch e := e.(type) {
		case *syntax.TInt:
			indexed = e.Idx != nil
		case *syntax.TBool:
			indexed = e.Idx != nil
		case *syntax.TU64:
			indexed = e.Idx != nil
		case *syntax.TI128:
			indexed = e.Idx != nil
		case *syntax.TRef:
			errf(e.Pos, "a part of a tuple cannot be borrowed: a tuple holds its parts")
		case *syntax.TUnit:
			errf(e.Pos, "an array element cannot hold unit")
		}
		if indexed {
			throw(diag.Errorf(e.TPos(), "array elements are written without indices: arr(%s, n)", syntax.TypeString(t)).
				Note("each element has values of its own; state what holds for all of them with 'forall k :: 0 <= k && k < n ==> a[k].%d ...'", i))
		}
		parts[i] = c.arrElemOf(e)
	}
	return tupElem(parts)
}

// tupElemOfRT is the element type of tuples of runtime type rt.
func tupElemOfRT(rt *syntax.RType) (Elem, bool) {
	parts := make([]Elem, len(rt.Elems))
	for i, e := range rt.Elems {
		p, ok := elemOfRT(e)
		if !ok {
			if e.Kind != syntax.RFn {
				return Elem{}, false
			}
			p = Elem{Kind: syntax.RFn, Name: e.Name}
		}
		parts[i] = p
	}
	return tupElem(parts), true
}

// tupLinElem reports whether tuples of the element type el are linear.
func (c *checker) tupLinElem(el Elem) bool {
	for _, p := range tupParts(el) {
		if c.linElem(p) {
			return true
		}
	}
	return false
}

// tupStructSort is the sort of an element of a tracked array of tuples
// el, if every part has a static value.
func (c *checker) tupStructSort(el Elem) (static.Sort, bool) {
	if s, ok := c.structSorts.Load(el.Name); ok {
		return s.(static.Sort), true
	}
	var fields []static.StructField
	var walk func(el Elem, prefix string) bool
	walk = func(el Elem, prefix string) bool {
		for i, p := range tupParts(el) {
			path := strconv.Itoa(i)
			if prefix != "" {
				path = prefix + "." + path
			}
			var s static.Sort
			switch p.Kind {
			case syntax.RTup:
				if !walk(p, path) {
					return false
				}
				continue
			case syntax.RInt, syntax.RU64, syntax.RI128:
				s = static.SInt
			case syntax.RBool:
				s = static.SBool
			case syntax.RFloat:
				s = static.SFloat
			case syntax.RF32:
				s = static.SF32
			case syntax.REnum:
				if !c.tagElem(p.Name) {
					return false
				}
				s = static.SInt
			default:
				return false
			}
			fields = append(fields, static.StructField{Name: path, Sort: s})
		}
		return true
	}
	if !walk(el, "") || len(fields) == 0 {
		return 0, false
	}
	s := static.StructSort(wideName(el), fields)
	c.structSorts.Store(el.Name, s)
	return s, true
}

// wideName is the name of the element type el with int for a fixed width: an
// i32 and an int are one sort, and so are the tuples that hold them.
func wideName(el Elem) string {
	switch el.Kind {
	case syntax.RInt:
		return "int"
	case syntax.RTup:
		names := make([]string, 0, 2)
		for _, p := range tupParts(el) {
			names = append(names, wideName(p))
		}
		return "(" + strings.Join(names, ", ") + ")"
	}
	return elemName(el)
}

// tupFromStruct is the tuple whose parts are the fields of the struct
// value v of a tracked tuple element el: the ranges of fixed widths and
// enum tags are assumed.
func (fs *fstate) tupFromStruct(el Elem, v static.Term) TyTup {
	j := 0
	var build func(el Elem) TyTup
	build = func(el Elem) TyTup {
		ps := tupParts(el)
		es := make([]Ty, len(ps))
		for i, p := range ps {
			if p.Kind == syntax.RTup {
				es[i] = build(p)
				continue
			}
			x := static.Field(v, j)
			j++
			switch {
			case p.Kind == syntax.RBool:
				es[i] = TyBool{x}
			case p.Kind == syntax.RFloat || p.Kind == syntax.RF32:
				es[i] = TyFloat{x, p.Kind == syntax.RF32}
			case p == u64Elem:
				fs.assume(u64Range(x))
				es[i] = TyU64{x}
			case p == i128Elem:
				fs.assume(i128Range(x))
				es[i] = TyI128{x}
			case p.Kind == syntax.REnum:
				t := TyEnum{p.Name, []static.Term{x}, false}
				for _, h := range fs.c.tyInvariants(t) {
					fs.assume(h)
				}
				es[i] = t
			default:
				if w := fixedElem(p); w != "" {
					fs.assume(fixedRange(w, x))
				}
				es[i] = TyInt{Idx: x, Fixed: fixedElem(p)}
			}
		}
		return TyTup{es}
	}
	return build(el)
}

// tupStructOf is the struct value (of sort s) of the scalar tuple vt; a
// part without a term (some float) gets a fresh one.
func (fs *fstate) tupStructOf(s static.Sort, vt TyTup) static.Term {
	var terms []static.Term
	var walk func(t TyTup)
	walk = func(t TyTup) {
		for _, e := range t.Elems {
			if inner, ok := e.(TyTup); ok {
				walk(inner)
				continue
			}
			terms = append(terms, elemIdx(e))
		}
	}
	walk(vt)
	fields := s.StructFields()
	out := make([]static.Term, len(fields))
	for i, f := range fields {
		if i < len(terms) && terms[i] != nil && terms[i].Sort() == f.Sort {
			out[i] = terms[i]
		} else {
			out[i] = fs.fresh("", f.Sort)
		}
	}
	return static.Struct(s, out)
}

// tupElemValue is a tuple read from an untracked array: fresh parts.
func (fs *fstate) tupElemValue(el Elem, display string) TyTup {
	ps := tupParts(el)
	es := make([]Ty, len(ps))
	for i, p := range ps {
		es[i] = fs.elemValue(p, fmt.Sprintf("%s.%d", display, i))
	}
	return TyTup{es}
}

// fitsTupElem reports whether the tuple vt may be stored as an element
// of type el (part by part; fixed widths are proved to fit).
func (fs *fstate) fitsTupElem(vt Ty, el Elem, pos diag.Pos, what string) bool {
	t, ok := vt.(TyTup)
	ps := tupParts(el)
	if !ok || len(t.Elems) != len(ps) {
		return false
	}
	for i, p := range ps {
		if !fs.fitsElem(t.Elems[i], p, nil, pos, fmt.Sprintf("part %d of %s", i, what)) {
			return false
		}
	}
	return true
}

// assignElemTuplePart checks 'a[i].0 = v' (also 'a[i].1.0 = v'): a part
// of a tuple element, written in place. In a tracked array the element's
// value gets the part's new value.
func (fs *fstate) assignElemTuplePart(s *syntax.AssignFieldS, ie *syntax.IndexE, steps []int) {
	const what = "cannot assign this part"
	fs.parWrite(s.Place.X, s.Pos) // parallel.go
	root := fs.placeRoot(ie, what)
	a := fs.borrow(ie.Arr)
	pt := fs.fieldPlace(s.Place)
	if hasErr(pt) {
		fs.taint++
		return
	}
	if isLinear(pt) {
		throw(diag.Errorf(s.Pos, "cannot assign the part '%s': it holds %s, and the old value would be dropped without being used up", describe(s.Place), shape(pt)).
			Note("swap the element out with replace(%s, i, v), or change the part in place (%s[j] = v)", describe(ie.Arr), describe(s.Place)))
	}
	_, gone := fs.consumed[root]
	vt := fs.inferTy(s.Val, pt)
	fs.notUsedUpBy(root, gone, describe(s.Place))
	if hasErr(vt) {
		return
	}
	vt = coerceWide(pt, s.Val, vt)
	if shape(vt) != shape(pt) {
		errf(s.Val.Info().Pos, "cannot assign %s to '%s', which holds %s", shape(vt), describe(s.Place), shape(pt))
	}
	if f, ok := pt.(TyFn); ok && vt.(TyFn).key != f.key {
		errf(s.Val.Info().Pos, "cannot assign %s to '%s', which holds %s", fs.c.typeText(vt), describe(s.Place), fs.c.typeText(pt))
	}
	if pi, ok := pt.(TyInt); ok && pi.Fixed != "" {
		fs.proveFit(fixedRange(pi.Fixed, vt.(TyInt).Idx), s.Val, pi.Fixed, s.Val.Info().Pos,
			fmt.Sprintf("'%s' is a %s but the new value may not fit in %s", describe(s.Place), pi.Fixed, rangeText(pi.Fixed)),
			fmt.Sprintf("bound it, or reduce it on purpose with wrap_%s(x)", pi.Fixed))
	}
	if root != nil {
		fs.wrote = append(fs.wrote, root)
	}
	if fs.rowIdx[ie] == nil {
		return // untracked: the next read is fresh
	}
	if a.Data == nil || !static.ElemOf(a.Data.Sort()).IsStruct() {
		return
	}
	path := make([]string, len(steps))
	for i, k := range steps {
		path[i] = strconv.Itoa(k)
	}
	p := strings.Join(path, ".")
	upd := map[int]static.Term{}
	for i, f := range static.ElemOf(a.Data.Sort()).StructFields() {
		if f.Name == p {
			upd[i] = fs.storedAs(f.Sort, vt)
		} else if rest, ok := strings.CutPrefix(f.Name, p+"."); ok {
			// a whole nested tuple: its parts
			upd[i] = fs.fresh("", f.Sort)
			if inner, isTup := vt.(TyTup); isTup {
				steps := strings.Split(rest, ".")
				var part Ty = inner
				for _, st := range steps {
					k, _ := strconv.Atoi(st)
					if tt, ok := part.(TyTup); ok && k < len(tt.Elems) {
						part = tt.Elems[k]
					}
				}
				upd[i] = fs.storedAs(f.Sort, part)
			}
		}
	}
	if rp := fs.storeElem(ie, upd, nil); rp != nil {
		fs.reprove(rp.b, rp.before, rp.parts, s.Pos)
	}
}

// inTupElem reports whether the place e is inside an element of an
// array of tuples ('a[i].1'): such an element has no slots, and what a
// call writes into it is read fresh afterwards.
func inTupElem(e syntax.Expr) bool {
	ie := elemRoot(e)
	return ie != nil && ie != e && ie.RT != nil && ie.RT.Kind == syntax.RTup
}

// storeTupElem records a call that wrote the tuple element ie of a
// tracked array: the parts at the paths in upd get those values.
func (fs *fstate) storeTupElem(ie *syntax.IndexE, upd map[string]static.Term, keep func(*binding)) {
	rp := fs.storeIntoRow(ie, func(el static.Term) static.Term {
		if !el.Sort().IsStruct() {
			return el
		}
		sf := el.Sort().StructFields()
		fields := make([]static.Term, len(sf))
		for i, f := range sf {
			fields[i] = static.Field(el, i)
			if t, ok := upd[f.Name]; ok {
				fields[i] = t
			}
		}
		return static.Struct(el.Sort(), fields)
	}, keep)
	if rp != nil {
		fs.reprove(rp.b, rp.before, rp.parts, ie.Pos)
	}
}

// tupSlotSort is the sort of an element of an array of the tuple type
// t, when its contents are tracked; an ill-formed t (reported where it
// is declared) has none.
func (c *checker) tupSlotSort(t *syntax.TTuple) (s static.Sort, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if _, isFail := r.(fail); !isFail {
				panic(r)
			}
			s, ok = 0, false
		}
	}()
	return c.tupStructSort(c.tupElemOf(t))
}

// msgTupParts rejects a tuple message type with a part that a channel
// cannot carry: a channel endpoint, a task handle, a file or a handle.
func (c *checker) msgTupParts(t *syntax.TTuple) {
	for _, e := range t.Elems {
		switch e := e.(type) {
		case *syntax.TTuple:
			c.msgTupParts(e)
		case *syntax.TNamed:
			if isHandleName(e.Name) || e.Name == "sender" || e.Name == "receiver" || e.Name == "task" || c.externs[e.Name] != nil || syntax.IsDyn(e.Name) {
				throw(diag.Errorf(e.Pos, "channels cannot carry a tuple holding %s", syntax.TypeString(e)).
					Note("send that value on its own channel, or send the other parts"))
			}
		}
	}
}

// msgTupOK reports whether a channel (or a task's join) may carry
// tuples of the element type el: no part is a function value or a
// trait object, which are elements only of arrays.
func (c *checker) msgTupOK(el Elem) bool {
	for _, p := range tupParts(el) {
		switch {
		case p.Kind == syntax.RTup:
			if !c.msgTupOK(p) {
				return false
			}
		case p.Kind == syntax.REnum && syntax.IsDyn(p.Name):
			return false
		}
	}
	return true
}
