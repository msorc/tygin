package check

import (
	"fmt"
	"maps"
	"slices"
	"strconv"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Array contents inside records.
//
// A record owns its fields, and nothing else can reach an array inside
// a record (records are linear; 'v.f' only borrows). So the contents of
// an int/bool array field can be an index of the record, like its other
// indices: a "slot" (RecDef.Slots), appended after the declared indices
// and never written in types. 'p.items[i]' reads the slot, a write
// 'p.items[i] = x' gives the record a new index, and the record's
// invariant may mention the contents ('requires sorted(items, n)').
//
// Writes go through an owned record or a '&T' parameter (not through
// parts bound by a borrowed 'match'). After each write, the invariants
// of the record and of the records on the path to the array are proved
// again, so every record value satisfies its invariant between
// statements; that is what makes it sound to assume them wherever a
// record is read, passed or havocked by a loop. A function that may
// write a '&T' parameter has a post-state for each slot (ParamSig.PostIdx)
// and the invariant as a postcondition; the caller gives the argument
// the new contents. No call may receive two overlapping places (v and
// v.f, or a twice) when it may write one of them.

func (c *checker) elabTypeAs(td *syntax.TypeDecl, instance bool) *RecDef {
	def, look := c.recShell(td, instance)
	c.recSlots(def, nil)
	c.recBody(def, look)
	c.recInvLater(def)
	return def
}

// recShell elaborates a record's indices, but not its fields or its
// invariant, so that other types can refer to it first.
func (c *checker) recShell(td *syntax.TypeDecl, instance bool) (*RecDef, lookupFn) {
	if !instance {
		c.checkTypeName(td.Pos, td.Name)
	}
	def := &RecDef{Decl: td, instance: instance}
	names := map[string]sym{}
	look := c.scoped(names)
	for _, sp := range td.Params {
		if _, dup := names[sp.Name]; dup {
			errf(sp.Pos, "duplicate index '%s'", sp.Name)
		}
		sort, ed := c.staticSort(sp)
		v := c.freshVar(sp.Name, sort)
		def.Params = append(def.Params, v)
		def.ParamEnums = append(def.ParamEnums, ed)
		names[sp.Name] = sym{term: v}
		if ed != nil {
			markTag(v, ed)
			def.Inv = append(def.Inv, rangeOf(ed, v))
		}
	}
	def.look = look
	return def, look
}

// recSlots gives each int/bool/simple-enum array inside a record a slot
// index: the arrays of its own fields and, through fields holding
// records (or generic record instances, made early for this), theirs
// ("book.limits"). Inner records get theirs first (records cannot
// contain themselves). The slots of an enum held in a field ("b.Full.a"
// for b: box, see enumSlots) become slots too, but frozen: a payload
// cannot change in place, so only a new record value changes them.
func (c *checker) recSlots(def *RecDef, visiting map[*RecDef]bool) {
	if def == nil || def.Slots != nil {
		return
	}
	if visiting == nil {
		visiting = map[*RecDef]bool{}
	}
	visiting[def] = true
	def.slotBusy = true
	defer func() { def.slotBusy = false }()
	def.Slots = map[string]int{}
	shown := "" // the next slot's display, if not its path's
	add := func(path string, s static.Sort, names []string, frozen bool) {
		d := slotDisplay(path)
		if shown != "" {
			d, shown = shown, ""
		}
		v := c.freshVar(d, s)
		v.Names = names // variant names of an enum array's tags
		def.Slots[path] = len(def.Params)
		if frozen {
			def.Frozen = append(def.Frozen, path)
		} else {
			def.Paths = append(def.Paths, path)
		}
		def.Params = append(def.Params, v)
		def.ParamEnums = append(def.ParamEnums, nil)
		def.Extra++
	}
	addRows := func(path string, s static.Sort, cells bool) {
		add(path, s, nil, false)
		if def.Rows == nil {
			def.Rows, def.Cells = map[string]bool{}, map[string]bool{}
		}
		def.Rows[path], def.Cells[path] = true, cells
	}
	addText := func(path string) {
		// A text's bytes: it is never written in place, and a text field is
		// never assigned (it is linear), so only a new value of the record
		// has others.
		add(path, static.SArrInt, nil, true)
		def.Texts = append(def.Texts, path)
	}
	var field func(name string, at *syntax.TypeExpr)
	field = func(name string, at *syntax.TypeExpr) {
		if t, ok := (*at).(*syntax.TNamed); ok && c.earlyGeneric(t) {
			// A generic instance (map[int, int], tagged[order],
			// option[order]): made now rather than in recBody, so its
			// slots become slots of this record.
			*at = c.resolveType(t)
		}
		fty := *at
		if tt, ok := fty.(*syntax.TTuple); ok {
			// A tuple: its parts are fields 'f.0', 'f.1', ... (tuples.go).
			for k := range tt.Elems {
				field(fmt.Sprintf("%s.%d", name, k), &tt.Elems[k])
			}
			return
		}
		if s, ok := scalarFieldSlot(def.Decl, fty); ok {
			add(name, s, nil, false) // an int or bool field (floatslot.go)
			return
		}
		switch t := fty.(type) {
		case *syntax.TFloat:
			// A float field: its value (floatslot.go).
			add(name, floatSort(t.W32), nil, false)
		case *syntax.TArr:
			if s, names, ok := c.slotElem(t.Elem); ok {
				add(name, s, names, false)
			} else if e, ok := t.Elem.(*syntax.TNamed); ok && e.Name == "text" && len(e.Args) == 0 {
				addRows(name, static.SArrInt, false) // texts: their lengths (rows.go)
			} else if row, ok := t.Elem.(*syntax.TArr); ok {
				addRows(name, c.rowsSort(row), c.wholeRowType(row)) // arrays: their rows (rows.go)
			}
			if t.Len == nil {
				// 'arr(int)': its length is fixed for the record's value
				// (writes keep it), so it is a frozen slot.
				add(name+".len", static.SInt, nil, true)
			}
		case *syntax.TNamed:
			if len(t.TypeArgs) > 0 {
				return
			}
			if t.Name == "text" {
				addText(name)
				if len(t.Args) == 0 {
					add(name+".len", static.SInt, nil, true) // like an 'arr(int)'
				}
				return
			}
			if ed, ok := c.enums.get(t.Name); ok && ed != nil {
				if ed.slots == slotsPending {
					c.enumSlots(ed)
				}
				if ed.slots == slotsBusy {
					return
				}
				// Its variant (unless an index carries it) and its scalar
				// payloads: written with the field.
				if ed.Tagged && len(ed.Params) > 0 && len(t.Args) == 0 {
					var names []string
					if ed.Decl != nil {
						for _, v := range ed.Decl.Variants {
							names = append(names, v.Name)
						}
					}
					if len(names) == 0 {
						names = ed.names()
					}
					add(name, static.SInt, names, false)
					if v := def.Params[len(def.Params)-1]; len(names) > 0 {
						def.Inv = append(def.Inv, static.And(static.Bin(">=", v, static.Int(0)), static.Bin("<", v, static.Int(int64(len(names))))))
					}
				}
				for _, q := range ed.Scalars {
					p := ed.Params[ed.Slots[q]]
					shown = name + "." + p.Display // 'st.code', not 'st.Failed.code'
					add(name+"."+q, p.S, p.Names, false)
				}
				for _, q := range ed.Paths {
					// A float payload is written with the field; an
					// array's only by a new record value (frozen).
					p := ed.Params[ed.Slots[q]]
					float := static.IsFloatSort(p.S)
					if !strings.HasPrefix(p.Display, "len(") {
						shown = name + "." + p.Display
					}
					add(name+"."+q, p.S, p.Names, !float)
				}
				return
			}
			inner, ok := c.recs.get(t.Name)
			if !ok || inner == nil || visiting[inner] {
				return
			}
			c.recSlots(inner, visiting)
			if len(t.Args) == 0 {
				// 'rest: vec[text]': its indices are left out, but fixed for
				// the record's value, like the length of an 'arr(int)': no
				// write in place changes a record's declared indices through
				// a field (assignField), and the field itself is linear.
				for _, p := range inner.Params[:len(inner.Params)-inner.Extra] {
					add(name+"@"+p.Display, p.S, p.Names, true)
				}
			}
			for _, q := range inner.Paths {
				p := inner.Params[inner.Slots[q]]
				if inner.Rows[q] {
					addRows(name+"."+q, p.S, inner.Cells[q])
				} else {
					if p.Display != slotDisplay(q) && !strings.HasPrefix(p.Display, "len(") {
						shown = name + "." + p.Display
					}
					add(name+"."+q, p.S, p.Names, false)
				}
			}
			for _, q := range inner.Frozen {
				if slices.Contains(inner.Texts, q) {
					addText(name + "." + q)
					continue
				}
				p := inner.Params[inner.Slots[q]]
				if p.Display != slotDisplay(q) && !strings.HasPrefix(p.Display, "len(") {
					shown = name + "." + p.Display
				}
				add(name+"."+q, p.S, p.Names, true)
			}
		}
	}
	for j := range def.Decl.Fields {
		field(def.Decl.Fields[j].Name, &def.Decl.Fields[j].Ty)
	}
}

// earlyGeneric reports whether the field type t is a generic instance
// to make while slots are given (earlyArgs).
func (c *checker) earlyGeneric(t *syntax.TNamed) bool {
	return len(t.TypeArgs) > 0 && (c.genRecs[t.Name] != nil || c.genEnums[t.Name] != nil) && c.earlyArgs(t)
}

// rowsSort is the sort of the contents of an array whose rows are of
// type row, read from the syntax (recSlots runs before types are
// elaborated); it agrees with dataSort's rows2D: rows are
// two-dimensional when their own contents are tracked.
func (c *checker) rowsSort(row *syntax.TArr) static.Sort {
	if s, _, ok := c.slotElem(row.Elem); ok {
		return static.ArrayOf(s)
	}
	switch e := row.Elem.(type) {
	case *syntax.TArr:
		if s, ok := static.RowsOf(c.rowsSort(e)); ok { // rows of rows
			return s
		}
	case *syntax.TNamed:
		if e.Name == "text" && len(e.Args) == 0 && len(e.TypeArgs) == 0 {
			return static.SArr2Int // the texts' lengths
		}
	}
	return static.SArrInt // the lengths only
}

// wholeRowType is wholeCells for a row of type row, read from the syntax.
func (c *checker) wholeRowType(row *syntax.TArr) bool {
	if in, ok := row.Elem.(*syntax.TArr); ok {
		return c.wholeRowType(in)
	}
	_, _, ok := c.slotElem(row.Elem)
	return ok
}

// slotElem tells whether an array of elem has tracked contents, and
// their sort: int, a fixed width, u64, bool, or a simple enum's tags. It
// agrees with dataSort, which answers the same for elaborated types.
func (c *checker) slotElem(elem syntax.TypeExpr) (static.Sort, []string, bool) {
	switch e := elem.(type) {
	case *syntax.TInt:
		if e.Idx == nil {
			return static.SArrInt, nil, true
		}
	case *syntax.TBool:
		if e.Idx == nil {
			return static.SArrBool, nil, true
		}
	case *syntax.TFloat:
		return static.ArrayOf(floatSort(e.W32)), nil, true
	case *syntax.TNat: // u8, i32, ...: ints, each read in its range (fixed.go)
		if e.Fixed != "" {
			return static.SArrInt, nil, true
		}
	case *syntax.TU64, *syntax.TI128: // u64.go: math ints in 0..2^64 - 1
		return static.SArrInt, nil, true
	case *syntax.TNamed: // a simple enum: its tags
		if td := c.genRecs[e.Name]; td != nil && td.CStruct && c.earlyGeneric(e) {
			e = c.resolveType(e).(*syntax.TNamed) // arr(vec[float], n)
		}
		if name, ok := c.tagElemType(e); ok {
			return static.SArrInt, c.enums.at(name).names(), true
		}
		if len(e.Args) == 0 && len(e.TypeArgs) == 0 {
			if s, ok := c.structSort(e.Name); ok {
				return static.ArrayOf(s), nil, true
			}
		}
	case *syntax.TTuple: // scalar parts: a struct per element (tuparr.go)
		if s, ok := c.tupSlotSort(e); ok {
			return static.ArrayOf(s), nil, true
		}
	}
	return 0, nil, false
}

// earlyArgs reports whether the generic record instance n can be made
// while the types of its group are being given slots (recSlots,
// enumSlots): every type that its arguments and its template mention
// must have its slots already (made now if they can be), so that the
// instance's fields see their final indices. A type still being given
// slots (a cycle through an enum) makes the instance late (recBody),
// and the arrays inside it stay untracked through the field.
func (c *checker) earlyArgs(n *syntax.TNamed) bool {
	seen := map[string]bool{}
	var ok func(t syntax.TypeExpr) bool
	ok = func(t syntax.TypeExpr) bool {
		good := true
		syntax.MapTypes(t, func(x syntax.TypeExpr) syntax.TypeExpr {
			nt, isNamed := x.(*syntax.TNamed)
			if !isNamed || !good || seen[nt.Name] {
				return x
			}
			seen[nt.Name] = true
			if ed, isEnum := c.enums.get(nt.Name); isEnum && ed != nil {
				if ed.slots == slotsPending {
					c.enumSlots(ed)
				}
				good = ed.slots != slotsBusy
			} else if rd, isRec := c.recs.get(nt.Name); isRec && rd != nil {
				if rd.Slots == nil && !rd.slotBusy {
					c.recSlots(rd, nil)
				}
				good = !rd.slotBusy
			} else if td := c.genRecs[nt.Name]; td != nil {
				for _, f := range td.Fields {
					good = good && ok(f.Ty)
				}
			} else if ed := c.genEnums[nt.Name]; ed != nil {
				for _, v := range ed.Variants {
					for _, f := range v.Fields {
						good = good && ok(f.Ty)
					}
				}
			}
			return x
		})
		return good
	}
	return ok(c.heldTypes(n))
}

// Array contents inside enum payloads.
//
// A payload is never written in place: a borrowed 'match' binds its
// parts read-only, and an owned 'match' moves them out (a changed array
// goes back only by building a new value). So the contents of an array
// in a payload, and the length of an 'arr(int)' there, can be indices
// of the enum value, like the slots of a record: 'Full(a)' records a's
// contents in its type, and 'match b { Full(x) => x[0] }' reads them.
// A variant without the array leaves them free.

const (
	slotsPending = 1 // a shell of a type group, slots not made yet
	slotsBusy    = 2 // enumSlots is working on it
)

// enumSlots appends to an enum's indices a slot for each array in its
// payloads (its contents if they are tracked, and its length if the
// type leaves it out) and for each array inside a record payload. A
// payload holding another enum (or this one) keeps that enum's slots as
// holes: they are fresh at every read.
func (c *checker) enumSlots(def *EnumDef) {
	if def.Slots != nil || def.slots == slotsBusy || def.Decl == nil {
		return
	}
	def.slots = slotsBusy
	defer func() { def.slots = 0 }()
	def.Slots = map[string]int{}
	put := func(path string, s static.Sort, names []string) {
		// Shown as the payload reads it: 'a' or 'len(a)' for "Full.a" and
		// "Full.a.len", not with the variant's name.
		v := c.freshVar(slotDisplay(path[strings.Index(path, ".")+1:]), s)
		v.Names = names
		def.Slots[path] = len(def.Params)
		def.Params = append(def.Params, v)
		def.ParamEnums = append(def.ParamEnums, nil)
		def.Extra++
	}
	add := func(path string, s static.Sort, names []string) {
		put(path, s, names)
		def.Paths = append(def.Paths, path)
	}
	scalar := func(path string, s static.Sort, names []string) {
		put(path, s, names)
		def.Scalars = append(def.Scalars, path)
	}
	var payload func(path string, fty syntax.TypeExpr)
	payload = func(path string, fty syntax.TypeExpr) {
		if tt, ok := fty.(*syntax.TTuple); ok {
			// A tuple: its parts are payloads 'V.f.0', ... (tuples.go).
			for k := range tt.Elems {
				if t, ok := tt.Elems[k].(*syntax.TNamed); ok && c.earlyGeneric(t) {
					tt.Elems[k] = c.resolveType(t)
				}
				payload(fmt.Sprintf("%s.%d", path, k), tt.Elems[k])
			}
			return
		}
		c.scalarSlots(def, fty, path, scalar)
		switch t := fty.(type) {
		case *syntax.TFloat:
			add(path, floatSort(t.W32), nil) // a float payload's value (floatslot.go)
		case *syntax.TArr:
			if s, names, ok := c.slotElem(t.Elem); ok {
				add(path, s, names)
			}
			if t.Len == nil {
				add(path+".len", static.SInt, nil)
			}
		case *syntax.TNamed:
			if len(t.TypeArgs) > 0 || t.Name == def.Name {
				return
			}
			if ed, ok := c.enums.get(t.Name); ok && ed != nil {
				if ed.slots == slotsPending {
					c.enumSlots(ed)
				}
				if ed.slots == slotsBusy {
					return // a cycle of enums: the inner one's slots stay holes
				}
				for _, q := range ed.Paths {
					p := ed.Params[ed.Slots[q]]
					add(path+"."+q, p.S, p.Names)
				}
				for _, q := range ed.Scalars {
					p := ed.Params[ed.Slots[q]]
					scalar(path+"."+q, p.S, p.Names)
				}
				return
			}
			inner, ok := c.recs.get(t.Name)
			if !ok || inner == nil || inner.slotBusy {
				return
			}
			c.recSlots(inner, nil)
			for _, q := range append(append([]string(nil), inner.Paths...), inner.Frozen...) {
				p := inner.Params[inner.Slots[q]]
				add(path+"."+q, p.S, p.Names)
			}
		}
	}
	for i := range def.Decl.Variants {
		vd := &def.Decl.Variants[i]
		for j := range vd.Fields {
			f := &vd.Fields[j]
			if t, ok := f.Ty.(*syntax.TNamed); ok && c.earlyGeneric(t) {
				f.Ty = c.resolveType(t) // in place, as enumBody would
			}
			payload(vd.Name+"."+f.Name, f.Ty)
		}
	}
}

// scalarSlots gives the payload at path, of type t, the slots of its
// scalar parts: the value of an int or bool, the variant of an enum, and
// the indices of a record or an indexed enum written without them
// ('b: box' for 'type box(n)', and the int fields of an extern struct).
// With them 'Failed(3)' records 3, a 'match' hands it back, and a
// contract names it ('r.code', 'o.value.n').
//
// They are sound for the reason the other slots are: a payload never
// changes in place. A record's field does (through a '&' parameter too,
// and then the caller keeps the type it had), so a record that holds
// the enum in a field carries them as ordinary slots, which writes,
// post-states and loops change together with the field (recSlots).
func (c *checker) scalarSlots(def *EnumDef, t syntax.TypeExpr, path string, add func(path string, s static.Sort, names []string)) {
	switch t := t.(type) {
	case *syntax.TInt:
		if t.Idx == nil {
			add(path, static.SInt, nil)
		}
	case *syntax.TNat:
		add(path, static.SInt, nil)
	case *syntax.TU64:
		if t.Idx == nil {
			add(path, static.SInt, nil)
		}
	case *syntax.TI128:
		if t.Idx == nil {
			add(path, static.SInt, nil)
		}
	case *syntax.TBool:
		if t.Idx == nil {
			add(path, static.SBool, nil)
		}
	case *syntax.TNamed:
		if len(t.TypeArgs) > 0 || len(t.Args) > 0 || t.Name == def.Name {
			return
		}
		if ed, ok := c.enums.get(t.Name); ok && ed != nil {
			if ed.Tagged && len(ed.Params) > 0 {
				add(path, static.SInt, ed.names())
				return
			}
			for _, p := range ed.Params[:len(ed.Params)-ed.Extra] {
				add(path+"@"+p.Display, p.S, p.Names)
			}
		} else if rd, ok := c.recs.get(t.Name); ok && rd != nil {
			for _, p := range rd.Params[:len(rd.Params)-rd.Extra] {
				add(path+"@"+p.Display, p.S, p.Names)
			}
		}
	}
}

// slotDisplay names a slot's variable: "len(a)" for the length slot
// "a.len", "b.n" for the index slot "b@n", else the path.
func slotDisplay(path string) string {
	path = strings.ReplaceAll(path, "@", ".")
	if rest, ok := strings.CutSuffix(path, ".len"); ok {
		return "len(" + rest + ")"
	}
	return path
}

// subDisplay names an index d of a value shown as prefix: "v.n", or
// "len(v.items)" for the length slot "len(items)".
func subDisplay(prefix, d string) string {
	if rest, ok := strings.CutPrefix(d, "len("); ok && strings.HasSuffix(rest, ")") {
		return "len(" + prefix + "." + rest
	}
	return prefix + "." + d
}

// namePayloads shows the payload indices of an enum value of type t,
// called name, as contracts name them: 'r.code', 'len(r.xs)'. Only the
// variables in fresh are renamed (nil: all of them).
func (c *checker) namePayloads(t Ty, name string, fresh map[string]bool) {
	et, ok := t.(TyEnum)
	if !ok {
		return
	}
	def := c.enums.at(et.Name)
	for i := len(def.Params) - def.Extra; i < len(et.Idx); i++ {
		if v, ok := et.Idx[i].(*static.Var); ok && (fresh == nil || fresh[v.ID]) {
			v.Display = subDisplay(name, def.Params[i].Display)
		}
	}
}

// takeSlot replaces the hole h of the field fd by the slot of path in
// slots (an index of params), if there is one.
func takeSlot(slots map[string]int, params []*static.Var, fd *FieldDef, path string, h static.Term) static.Term {
	v, isVar := h.(*static.Var)
	j, ok := slots[path]
	if !isVar || !ok {
		return h
	}
	for k, x := range fd.Holes {
		if x == v {
			fd.Holes = append(fd.Holes[:k:k], fd.Holes[k+1:]...)
			return params[j]
		}
	}
	return h
}

// slotField puts the slots of path (a field of a record, or "V.f" of a
// payload) into its elaborated field fd: the contents (and, for an enum,
// a left-out length) of an array, the slots of a record.
func (c *checker) slotField(slots map[string]int, params []*static.Var, fd *FieldDef, path string) {
	scalar := func(path string, h static.Term) static.Term {
		t := takeSlot(slots, params, fd, path, h)
		if v, ok := h.(*static.Var); ok && t != h {
			for i, hyp := range fd.Hyps { // the range of a nat or u8 payload
				fd.Hyps[i] = static.Subst(hyp, map[string]static.Term{v.ID: t})
			}
		}
		return t
	}
	declared := func(idx []static.Term, ps []*static.Var) {
		for i, p := range ps {
			idx[i] = scalar(path+"@"+p.Display, idx[i])
		}
	}
	switch t := fd.Ty.(type) {
	case TyTup:
		// Each part as a field of its own ('f.0', 'f.1'; tuples.go).
		es := make([]Ty, len(t.Elems))
		for i, e := range t.Elems {
			sub := FieldDef{Name: fd.Name, Ty: e, Holes: fd.Holes, Hyps: fd.Hyps}
			c.slotField(slots, params, &sub, fmt.Sprintf("%s.%d", path, i))
			fd.Holes, fd.Hyps, es[i] = sub.Holes, sub.Hyps, sub.Ty
		}
		fd.Ty = TyTup{es}
	case TyInt:
		t.Idx = scalar(path, t.Idx)
		fd.Ty = t
	case TyBool:
		t.Idx = scalar(path, t.Idx)
		fd.Ty = t
	case TyU64:
		t.Idx = scalar(path, t.Idx)
		fd.Ty = t
	case TyI128:
		t.Idx = scalar(path, t.Idx)
		fd.Ty = t
	case TyFloat:
		if j, ok := slots[path]; ok && t.Idx == nil {
			t.Idx = params[j]
			fd.Ty = t
		}
	case TyArr:
		if t.Data != nil {
			t.Data = takeSlot(slots, params, fd, path, t.Data)
		}
		t.Len = takeSlot(slots, params, fd, path+".len", t.Len)
		fd.Ty = t
	case TyRec:
		inner := c.recs.at(t.Name)
		idx := append([]static.Term(nil), t.Idx...)
		for q, j := range inner.Slots {
			idx[j] = takeSlot(slots, params, fd, path+"."+q, idx[j])
		}
		declared(idx, inner.Params[:len(inner.Params)-inner.Extra])
		fd.Ty = TyRec{t.Name, idx, t.Copy}
	case TyEnum:
		inner := c.enums.at(t.Name)
		idx := append([]static.Term(nil), t.Idx...)
		for q, j := range inner.Slots {
			idx[j] = takeSlot(slots, params, fd, path+"."+q, idx[j])
		}
		if inner.Tagged && len(idx) > 0 {
			idx[0] = scalar(path, idx[0])
		} else {
			declared(idx, inner.Params[:len(inner.Params)-inner.Extra])
		}
		fd.Ty = TyEnum{t.Name, idx, t.Lin}
	}
}

// recBody elaborates a record's fields. A field may hold an array, a
// linear enum or another record, which the record then owns. The
// contents of the arrays inside are slots rather than holes.
func (c *checker) recBody(def *RecDef, look lookupFn) {
	td := def.Decl
	for j := range td.Fields {
		td.Fields[j].Ty = c.resolveType(td.Fields[j].Ty)
	}
	seen := map[string]bool{}
	for _, f := range td.Fields {
		if seen[f.Name] {
			errf(f.Pos, "duplicate field '%s'", f.Name)
		}
		seen[f.Name] = true
		fd := c.elabField(f, look, nil, "record fields")
		if td.CStruct {
			c.cstructField(def, f) // cstruct.go
		}
		free := fd.Ty
		c.slotField(def.Slots, def.Params, &fd, f.Name)
		if td.CStruct {
			cstructFacts(def, free, &fd) // cstruct.go
		}
		def.Fields = append(def.Fields, fd)
	}
}

// recInvLater elaborates a record's invariant now, or once the spec
// fns are known (they are elaborated after the types).
func (c *checker) recInvLater(def *RecDef) {
	if def == nil {
		return
	}
	if c.specsReady {
		c.recInv(def)
		return
	}
	c.lateInv = append(c.lateInv, def)
}

// recInv elaborates a record's invariant. Besides the indices it may
// name the int/bool arrays inside the record, meaning their contents.
func (c *checker) recInv(def *RecDef) {
	idx := make([]static.Term, len(def.Params))
	for i, p := range def.Params {
		idx[i] = p
	}
	fields := c.fieldSyms(def, idx)
	look := func(n string) (sym, bool) {
		if s, ok := fields[n]; ok {
			return s, true
		}
		return def.look(n)
	}
	if def.instance {
		look = withBoolInt(look) // boolint.go
	}
	def.reqAt = len(def.Inv)
	for _, r := range def.Decl.Requires {
		def.InvDropped = append(def.InvDropped, keepTracked(def.instance, r, func(r syntax.Expr) {
			t := conv(r, look, nil)
			wantSort(r, t, static.SBool)
			def.Inv = append(def.Inv, t)
			def.Req = append(def.Req, reqParts(r, t)...)
		})...)
	}
}

// recSym is what a variable of record type means in a static
// expression: the contents of its arrays by field path (p.items), and
// its declared indices by name (v.n for v: vec(n, c)), so that a loop
// invariant can speak about a 'var' record whose indices change.
func (c *checker) recSym(t TyRec) sym {
	def := c.recs.at(t.Name)
	s := sym{other: tyString(t), fields: c.fieldSyms(def, t.Idx), idx: map[string]static.Term{}, opaqueVal: true, whole: c.structIdx(t)} // a whole record: dropped in an instance (opaque.go)
	for i, p := range def.Params[:len(def.Params)-def.Extra] {
		s.idx[p.Display] = t.Idx[i]
		if f, ok := s.fields[p.Display]; ok && f.term != nil && !static.IsFloatSort(f.term.Sort()) {
			delete(s.fields, p.Display) // 'v.n' is the index
		}
	}
	s.why, s.val = c.whyOf(t), t
	return s
}

// recParamSym is what a record parameter or result means in a contract:
// the same, except that an index hidden by a field of its name (an
// 'n: int' that is not 'int(n)') is left out: 'r.n' would mean one thing
// in the contract and another in the program.
func (c *checker) recParamSym(t TyRec) sym {
	s := c.recPartSym(t, 0)
	s.opaqueVal, s.why, s.whole, s.val = true, c.whyOf(t), c.structIdx(t), t
	return s
}

// recPartSym is the static meaning of a record value t: its tracked
// fields and its declared indices (recParamSym).
func (c *checker) recPartSym(t TyRec, depth int) sym {
	def := c.recs.at(t.Name)
	s := sym{other: "a " + t.Name, fields: c.fieldSymsAt(def, t.Idx, depth)}
	s.structOf, _ = c.structSort(t.Name)
	for i, p := range def.Params[:len(def.Params)-def.Extra] {
		if fd, ok := def.field(p.Display); ok && scalarOf(fd.Ty) != static.Term(p) {
			continue
		}
		if s.idx == nil {
			s.idx = map[string]static.Term{}
		}
		s.idx[p.Display] = t.Idx[i]
	}
	return s
}

// scalarSort reports whether s is the sort of a scalar field's value: a
// slot of any other sort is the contents of an array.
func scalarSort(s static.Sort) bool {
	return static.IsFloatSort(s) || s == static.SInt || s == static.SBool
}

// scalarOf is the static value of an int, a bool or an enum's variant,
// or nil.
func scalarOf(t Ty) static.Term {
	switch t := t.(type) {
	case TyInt:
		return t.Idx
	case TyBool:
		return t.Idx
	case TyU64:
		return t.Idx
	case TyI128:
		return t.Idx
	}
	return nil
}

// fieldSyms is what the fields of a record value with indices idx mean
// in a static expression: its arrays' contents, by field, nested for
// fields holding records (nil if it has no slots).
func (c *checker) fieldSyms(def *RecDef, idx []static.Term) map[string]sym {
	return c.fieldSymsAt(def, idx, 0)
}

// fieldSymsAt is fieldSyms at a nesting depth through enum payloads
// (bounded: a record may reach itself through an enum).
func (c *checker) fieldSymsAt(def *RecDef, idx []static.Term, depth int) map[string]sym {
	out := map[string]sym{}
	c.opaqueFields(def, out, func(p []string) static.Term { return c.slotLen(def, idx, p) }, nil)
	// What the record's indices fix of its fields: the arrays in the
	// payloads of an enum ('p.e.xs') and its variant, the indices of a
	// record ('p.b.n' for 'b: box(n)'), the value of an 'int(n)'.
	if depth <= 4 && len(idx) == len(def.Params) {
		for _, f := range def.Fields {
			var s sym
			switch t := f.Ty.(type) {
			case TyEnum:
				s = c.enumPartSym(t, depth+1)
			case TyTup:
				s = c.tupFieldSym(t, depth+1) // tuples.go
			case TyRec:
				inner := c.recPartSym(t, depth+1)
				s = sym{other: "a " + t.Name, idx: inner.idx}
				for k, g := range inner.fields {
					if holdsIndex(g) || c.enumField(c.recs.at(t.Name), k) { // the indices of a record in it ('p.b.v.n'), an enum's variant and payloads
						if s.fields == nil {
							s.fields = map[string]sym{}
						}
						s.fields[k] = g
					}
				}
			default:
				s = sym{term: scalarOf(t)}
			}
			if s, ok := instSym(s, def.Params, idx); ok {
				for k, g := range out[f.Name].fields { // arrays marked by opaqueFields
					if _, ok := s.fields[k]; !ok {
						if s.fields == nil {
							s.fields = map[string]sym{}
						}
						s.fields[k] = g
					}
				}
				out[f.Name] = s
			}
		}
	}
	if len(def.Paths) == 0 && len(def.Texts) == 0 {
		if len(out) == 0 {
			return nil
		}
		return out
	}
	for _, path := range slices.Concat(def.Paths, def.Texts) {
		parts := strings.Split(path, ".")
		if c.inEnumField(def, parts) {
			continue // the variant and payloads of an enum field: as its type says (above)
		}
		data := idx[def.Slots[path]]
		var leaf sym
		if scalarSort(data.Sort()) {
			leaf = sym{term: data} // a scalar field's value (floatslot.go)
		} else {
			leaf = sym{arrData: data, arrLen: c.slotLen(def, idx, parts), rows: def.Rows[path]}
			leaf.grid = leaf.rows && data.Sort().Is2D() // rows.go
			leaf.cells = def.Cells[path]
		}
		m := out
		for i, p := range parts {
			if i == len(parts)-1 {
				m[p] = leaf
				break
			}
			s, ok := m[p]
			if !ok || s.fields == nil {
				s = sym{other: "a record", fields: map[string]sym{}, idx: s.idx}
				m[p] = s
			}
			m = s.fields
		}
	}
	c.markStructs(def, out)
	return out
}

// holdsIndex reports whether s or a field in it names an index.
func holdsIndex(s sym) bool {
	for _, f := range s.fields {
		if holdsIndex(f) {
			return true
		}
	}
	return len(s.idx) > 0
}

// slotShown is how the slot at path q of def is named after a value:
// its path, except inside an enum held by a field, whose payloads are
// named without the variant ('st.code' for "st.Failed.code").
func slotShown(def *RecDef, q string) string {
	if d := def.Params[def.Slots[q]].Display; d != slotDisplay(q) && !strings.HasPrefix(d, "len(") {
		return d
	}
	return q
}

// enumField reports whether the field name of def holds an enum.
func (c *checker) enumField(def *RecDef, name string) bool {
	fd, ok := def.field(name)
	if !ok {
		return false
	}
	_, isEnum := fd.Ty.(TyEnum)
	return isEnum
}

// inEnumField reports whether the slot path parts of def lies in an enum
// held by a field, at any depth ('st' or 'st.Failed.code', 'o.st').
func (c *checker) inEnumField(def *RecDef, parts []string) bool {
	for _, p := range parts {
		fd, ok := def.field(p)
		if !ok {
			return false
		}
		switch t := fd.Ty.(type) {
		case TyEnum:
			return true
		case TyRec:
			def = c.recs.at(t.Name)
		default:
			return false
		}
	}
	return false
}

// markStructs sets structOf in the syms of def's fields that hold extern
// structs, also inside other records.
func (c *checker) markStructs(def *RecDef, syms map[string]sym) {
	for _, f := range def.Fields {
		t, ok := f.Ty.(TyRec)
		s := syms[f.Name]
		if !ok || s.fields == nil {
			continue
		}
		s.structOf, _ = c.structSort(t.Name)
		syms[f.Name] = s
		c.markStructs(c.recs.at(t.Name), s.fields)
	}
}

// opaqueFields marks the arrays inside a record (nested through record
// fields) whose contents are not tracked, and all texts (fieldSymsAt then
// gives those with a slot their bytes), so that a clause naming one
// in an instance of a generic is dropped rather than an error
// (opaque.go). Their lengths are known where an index or a slot holds
// them: length gives that of the array at a path, under which def's own
// fields lie. Tracked paths overwrite these entries.
func (c *checker) opaqueFields(def *RecDef, out map[string]sym, length func(path []string) static.Term, under []string) {
	if len(under) > 8 {
		return
	}
	for _, f := range def.Fields {
		switch t := f.Ty.(type) {
		case TyArr:
			if t.Data == nil || isText(t) {
				out[f.Name] = sym{opaque: true, isText: isText(t), arrLen: length(append(under[:len(under):len(under)], f.Name))}
			}
		case TyRec:
			inner := map[string]sym{}
			c.opaqueFields(c.recs.at(t.Name), inner, length, append(under[:len(under):len(under)], f.Name))
			if len(inner) > 0 {
				out[f.Name] = sym{other: "a record", fields: inner}
			}
		}
	}
}

// slotLen is the length of the array at path inside a record with
// indices idx, or nil if the indices do not fix it ('arr(int)').
func (c *checker) slotLen(def *RecDef, idx []static.Term, parts []string) static.Term {
	m := inst(def.Params, idx)
	for i := 0; i < len(parts); i++ {
		fd, ok := def.field(parts[i])
		if !ok {
			return nil
		}
		holes := map[string]bool{}
		for _, h := range fd.Holes {
			holes[h.ID] = true
		}
		free := func(t static.Term) bool {
			fv := map[string]*static.Var{}
			static.FreeVars(t, fv)
			for id := range fv {
				if holes[id] {
					return false
				}
			}
			return true
		}
		t := substTy(fd.Ty, m)
		for tt, isTup := t.(TyTup); isTup && i+1 < len(parts); tt, isTup = t.(TyTup) {
			k, err := strconv.Atoi(parts[i+1]) // a part of a tuple field (tuples.go)
			if err != nil || k >= len(tt.Elems) {
				return nil
			}
			t, i = tt.Elems[k], i+1
		}
		if i == len(parts)-1 {
			if a, ok := t.(TyArr); ok && free(a.Len) {
				return a.Len
			}
			return nil
		}
		r, ok := t.(TyRec)
		if !ok {
			return nil
		}
		for _, x := range r.Idx {
			if !free(x) {
				return nil
			}
		}
		def = c.recs.at(r.Name)
		m = inst(def.Params, r.Idx)
	}
	return nil
}

// fieldPath splits a place x.f.g into its root variable and the field
// names (nil, nil if e is not a place).
func fieldPath(e syntax.Expr) (*syntax.VarE, []string) {
	var parts []string
	for {
		switch x := e.(type) {
		case *syntax.VarE:
			for i, j := 0, len(parts)-1; i < j; i, j = i+1, j-1 {
				parts[i], parts[j] = parts[j], parts[i]
			}
			return x, parts
		case *syntax.FieldE:
			parts = append(parts, x.Field)
			e = x.X
		default:
			return nil, nil
		}
	}
}

// lookField resolves the fields path of s (a record's sym), which may
// end in an index of the record or enum it reaches ('o.value.n').
func lookField(s sym, parts []string) (sym, bool) {
	for i, p := range parts {
		f, ok := s.fields[p]
		if !ok {
			if t, isIdx := s.idx[p]; isIdx && i == len(parts)-1 {
				return sym{term: t}, true
			}
			return sym{}, false
		}
		s = f
	}
	return s, true
}

// convField converts a field path in a static expression: the contents
// of an array inside a record or a payload, or the value of a scalar
// there. old says it is inside old(...).
func convField(e syntax.Expr, look lookupFn, old bool) (sym, bool) {
	root, parts := fieldPath(e)
	if root == nil || len(parts) == 0 {
		return sym{}, false
	}
	name := root.Name
	if old {
		name = "old " + name
	}
	s, ok := look(name)
	if !ok || s.fields == nil && (len(parts) == 1 || s.why == nil) {
		return sym{}, false
	}
	f, ok := lookField(s, parts)
	if ok && f.term != nil {
		return f, true // a float field's value (floatslot.go), an int payload, an index
	}
	if !ok || f.arrData == nil {
		// A payload typed by a type parameter: a clause that names one
		// without a static value is dropped in an instance (opaque.go).
		opaque := s.opaqueIdx[parts[0]] && len(parts) == 1
		if opaque && f.variants == nil && f.arrLen == nil {
			return sym{}, false
		}
		if ok && f.variants != nil {
			last := parts[len(parts)-1]
			throwIf(opaque, diag.Errorf(e.Info().Pos, "'%s' is ambiguous: the variants %s each have a field '%s'", describe(e), strings.Join(f.variants, " and "), last).
				Note("name the variant: '%s.%s.%s'", strings.Join(append([]string{root.Name}, parts[:len(parts)-1]...), "."), f.variants[0], last))
		}
		if ok && f.arrLen != nil {
			return f, true // an array whose contents are not tracked: len(c.t) only
		}
		if s.why != nil && !(ok && f.opaque) {
			throw(s.why(e, parts))
		}
		if ok && f.isText {
			throwIf(true, fieldBytes(e.Info().Pos, describe(e), ""))
		}
		throwIf(ok && f.opaque, diag.Errorf(e.Info().Pos, "'%s' is not an int, bool, float or simple-enum array inside '%s'", describe(e), root.Name).
			Note("in a static expression, a field path names the contents of an array field, like sorted(p.items, n)"))
	}
	return f, true
}

// instSym instantiates the static meaning s of a field template (its
// terms over params and the field's holes) at the indices idx of a
// value. A term that mentions anything but params (a hole, a variant's
// own index: fresh at every read) is dropped, leaving the contents
// opaque or the length unknown. It reports whether anything is left.
func instSym(s sym, params []*static.Var, idx []static.Term) (sym, bool) {
	m := inst(params, idx)
	known := map[string]bool{}
	for _, p := range params {
		known[p.ID] = true
	}
	clean := func(t static.Term) static.Term {
		if t == nil {
			return nil
		}
		fv := map[string]*static.Var{}
		static.FreeVars(t, fv)
		for id := range fv {
			if !known[id] {
				return nil
			}
		}
		return static.Subst(t, m)
	}
	var walk func(s sym) (sym, bool)
	walk = func(s sym) (sym, bool) {
		if s.fields != nil || s.idx != nil {
			out := map[string]sym{}
			for k, f := range s.fields {
				if g, ok := walk(f); ok {
					out[k] = g
				}
			}
			for k, f := range out { // an ambiguous payload name none of whose meanings is left
				if f.variants != nil && !slices.ContainsFunc(f.variants, func(v string) bool { _, ok := out[v].fields[k]; return ok }) {
					delete(out, k)
				}
			}
			ix := map[string]static.Term{}
			for k, t := range s.idx {
				if t = clean(t); t != nil {
					ix[k] = t
				}
			}
			s.fields, s.idx, s.term = out, ix, clean(s.term)
			return s, len(out) > 0 || len(ix) > 0 || s.term != nil
		}
		if s.variants != nil {
			return s, true
		}
		if s.opaque && s.arrData == nil && s.arrLen == nil {
			return s, true
		}
		if s.arrData == nil && s.arrLen == nil { // a scalar's value
			s.term = clean(s.term)
			return s, s.term != nil
		}
		s.arrData, s.arrLen = clean(s.arrData), clean(s.arrLen)
		if s.arrData == nil {
			s.opaque, s.rows, s.grid, s.cells = true, false, false, false
		}
		return s, true
	}
	return walk(s)
}

// payloadSyms is what 'c.f' means in a static expression for a value c
// of the enum def with indices idx: the arrays in its payloads, by
// field name ('c.xs', or 'c.Full.xs' naming the variant, which a field
// name that several variants declare needs), nested through record and
// enum payloads ('c.o.items'). Only what the value's indices hold is
// reachable: the slots (contents, and the length of an 'arr(int)') and
// lengths written over the enum's own indices. The slots of a variant
// other than the value's are unconstrained, so a contract about them
// says nothing (sound: no fact ties them to anything). Nil when no
// payload holds an array.
func (c *checker) payloadSyms(def *EnumDef, idx []static.Term, depth int) map[string]sym {
	if def == nil || depth > 4 || len(def.Variants) == 0 || len(idx) != len(def.Params) {
		return nil
	}
	cleanSym := func(s sym) (sym, bool) { return instSym(s, def.Params, idx) }
	byVar := map[string]map[string]sym{}
	declared := map[string][]string{}
	for _, v := range def.Variants {
		fm := map[string]sym{}
		for _, fd := range v.Fields {
			var s sym
			switch t := fd.Ty.(type) {
			case TyArr:
				s = c.rowSym(t.Elem, sym{arrData: t.Data, arrLen: t.Len, isText: isText(t)})
			case TyFloat:
				if t.Idx == nil {
					continue
				}
				s = sym{term: t.Idx} // a float payload's value (floatslot.go)
			case TyRec:
				s = c.recPartSym(t, depth+1)
			case TyEnum:
				if t.Name == def.Name {
					continue // a recursive field: its indices are holes
				}
				s = c.enumPartSym(t, depth+1)
			case TyTup:
				s = c.tupFieldSym(t, depth+1) // tuples.go
			default:
				s = sym{term: scalarOf(t)} // an int or bool payload (scalarSlots)
			}
			s, ok := cleanSym(s)
			if !ok {
				continue
			}
			fm[fd.Name] = s
			declared[fd.Name] = append(declared[fd.Name], v.Name)
		}
		if len(fm) > 0 {
			byVar[v.Name] = fm
		}
	}
	if len(byVar) == 0 {
		return nil
	}
	out := map[string]sym{}
	for vn, fm := range byVar {
		out[vn] = sym{other: "the variant " + vn, fields: fm}
	}
	for f, vs := range declared {
		if _, clash := out[f]; clash {
			continue // a variant of that name: write 'c.V.f'
		}
		if len(vs) == 1 {
			out[f] = byVar[vs[0]][f]
		} else {
			out[f] = sym{variants: vs}
		}
	}
	return out
}

// enumPartSym is the static meaning of an enum value t held in a payload
// or a field: its variant (or its declared indices) and its payloads.
func (c *checker) enumPartSym(t TyEnum, depth int) sym {
	def := c.enums.at(t.Name)
	s := sym{other: "a " + t.Name, fields: c.payloadSyms(def, t.Idx, depth)}
	if def.Tagged && len(t.Idx) > 0 {
		s.term = t.Idx[0]
		return s
	}
	for i, p := range def.Params[:len(def.Params)-def.Extra] {
		if s.idx == nil {
			s.idx = map[string]static.Term{}
		}
		s.idx[p.Display] = t.Idx[i]
		delete(s.fields, p.Display)
	}
	return s
}

// payloadPath reports whether e, in erased code, is a path into the
// payloads of an enum variable ('c.xs', 'c.Full.xs', 'c.o.items') or of an
// enum in an array's element ('a[i].st.code'), which exists only in proofs:
// it is converted as a static expression. So is an index of an element
// ('a[i].n').
func (fs *fstate) payloadPath(e syntax.Expr) bool {
	fe, ok := e.(*syntax.FieldE)
	if !ok || (!fs.ghost && fs.erased == 0) {
		return false
	}
	root, parts := fieldPath(fe)
	ie := elemRoot(fe)
	var t Ty
	if root != nil {
		b := fs.lookupBinding(root.Name)
		if b == nil {
			return false
		}
		t = b.ty
	} else {
		if ie == nil {
			return false
		}
		var el static.Term
		if fs.c.tryFail(func() { el = convElem(ie, fs.look, nil) }) != nil || !el.Sort().IsStruct() {
			return false
		}
		if def, ok := fs.c.recs.get(el.Sort().StructName()); !ok || def == nil {
			return false // a tuple of scalars
		}
		t, parts = structValue(el), elemPath(fe)
	}
	// Walk the record fields down to an enum ('r.h.xs' with h: cell).
	for i, p := range parts {
		switch tt := t.(type) {
		case TyEnum:
			s := fs.c.enumSym(tt)
			if s.fields == nil {
				return false
			}
			_, ok := lookField(s, parts[i:])
			return ok
		case TyRec:
			def := fs.c.recs.at(tt.Name)
			fd, ok := def.field(p)
			if !ok {
				// An index of a record in a field ('p.b.n'); of the
				// variable itself ('p.n') it is read by infer.
				return (i > 0 || ie != nil) && i == len(parts)-1 && fs.c.recPartSym(tt, 0).idx[p] != nil
			}
			t = substTy(fd.Ty, inst(def.Params, tt.Idx))
		default:
			return false
		}
	}
	return false
}

// fieldContents reports whether e is a tracked array inside a record,
// read in erased code (where 'p.items' alone means its contents).
func (fs *fstate) fieldContents(e *syntax.FieldE) bool {
	if !fs.ghost && fs.erased == 0 {
		return false
	}
	root, parts := fieldPath(e)
	if root == nil {
		return false
	}
	s, ok := fs.look(root.Name)
	if !ok || s.fields == nil {
		return false
	}
	f, ok := lookField(s, parts)
	return ok && f.arrData != nil
}

// ---- writes ----

// fieldTarget checks that the array or record at the place fe may be
// changed: it must be inside an owned record or a '&' parameter, not a
// part bound by a borrowed 'match'. It returns the root binding and the
// path.
func (fs *fstate) fieldTarget(fe *syntax.FieldE, what string) (*binding, []string) {
	root, parts := fieldPath(fe)
	if root == nil {
		if ie := elemRoot(fe); ie != nil {
			throw(diag.Errorf(fe.Pos, "%s: '%s' is inside the array element '%s', which a call cannot change through a field", what, describe(fe), describe(ie)).
				Note("write it directly ('%s[k] = v'), pass the whole element '%s', or take it out with 'let x = replace(%s, i, v);', change it and put it back", describe(fe), describe(ie), describe(ie.Arr)))
		}
		errf(fe.Pos, "%s: '%s' is not inside a variable", what, describe(fe))
	}
	b := fs.lookupBinding(root.Name) // checked by the caller's borrow
	if b.view {
		throw(diag.Errorf(fe.Pos, "%s: '%s' is inside '%s', a part of a borrowed value, which is read-only", what, describe(fe), root.Name).
			Note("match on an owned value (or take a '&' parameter) to get a record you can change"))
	}
	return b, parts
}

// slotOf is the slot index of the array at path in the record bound by
// b, or an error if its contents are not tracked there.
func (fs *fstate) slotOf(b *binding, parts []string, e syntax.Expr, what string) int {
	r, ok := b.ty.(TyRec)
	if !ok {
		errf(e.Info().Pos, "%s: '%s' is not inside a record", what, describe(e))
	}
	def := fs.c.recs.at(r.Name)
	j, ok := def.Slots[strings.Join(parts, ".")]
	if !ok {
		throw(diag.Errorf(e.Info().Pos, "%s: the contents of '%s' are not tracked through its fields, so it is read-only", what, describe(e)).
			Note("arrays inside an enum payload are read-only through a field; take the value apart to change them"))
	}
	return j
}

// setSlots gives the record bound by b new contents for some slots.
func (fs *fstate) setSlots(b *binding, upd map[int]static.Term) {
	r := b.ty.(TyRec)
	def := fs.c.recs.at(r.Name)
	idx := append([]static.Term(nil), r.Idx...)
	for j := range idx { // in order: the names of fresh terms are in the proof cache's keys
		t, ok := upd[j]
		if !ok {
			continue
		}
		if _, isVar := t.(*static.Var); !isVar {
			nv := fs.fresh(subDisplay(b.name, def.Params[j].Display), t.Sort())
			nv.Names = def.Params[j].Names
			fs.assume(static.Eq(nv, t))
			t = nv
		}
		idx[j] = t
	}
	b.ty = TyRec{r.Name, idx, r.Copy}
	fs.wrote = append(fs.wrote, b)
}

// reprove proves, after a write through the place b.parts (an array, or
// a record a callee wrote), the invariants of the record bound by b and
// of the records on the path to the place (not the place itself: a
// callee proves a record's invariant before it returns). before is b's
// type just before the write. They are assumed afterwards.
func (fs *fstate) reprove(b *binding, before TyRec, parts []string, pos diag.Pos) {
	after := b.ty.(TyRec)
	def := fs.c.recs.at(after.Name)
	place := b.name + "." + strings.Join(parts, ".")
	check := func(def *RecDef, t TyRec, of string) {
		for i, inv := range fs.c.tyInvariants(t) {
			fs.prove(inv, pos, fmt.Sprintf("writing '%s' may break the invariant of %s", place, of),
				fmt.Sprintf("'type %s' requires %s", def.Decl.Name, def.Inv[i]),
				"a record's invariant must hold again right after each write into it")
			fs.assume(inv)
		}
	}
	check(def, after, fmt.Sprintf("'%s' (%s)", b.name, after.Name))
	mb, ma := def.inst(before.Idx), def.inst(after.Idx)
	for k, p := range parts[:len(parts)-1] {
		fd, _ := def.field(p)
		// The record's other indices are fixed values, the same before
		// and after the write: shared fresh names, with the facts that
		// held before it.
		for _, h := range fd.Holes {
			v := fs.fresh(h.Display, h.S)
			v.Names = h.Names
			mb[h.ID], ma[h.ID] = v, v
		}
		for _, h := range fd.Hyps {
			fs.assume(static.Subst(h, mb))
		}
		tb, ok1 := substTy(fd.Ty, mb).(TyRec)
		ta, ok2 := substTy(fd.Ty, ma).(TyRec)
		if !ok1 || !ok2 {
			return
		}
		for _, h := range fs.c.tyInvariants(tb) {
			fs.assume(h)
		}
		def = fs.c.recs.at(ta.Name)
		check(def, ta, fmt.Sprintf("'%s.%s' (%s)", b.name, strings.Join(parts[:k+1], "."), ta.Name))
		mb, ma = def.inst(tb.Idx), def.inst(ta.Idx)
	}
}

// writeField checks 'v.f[i] = x' (the place is s.Arr).
func (fs *fstate) writeField(s *syntax.AssignIdxS, fe *syntax.FieldE) {
	const what = "cannot write into this array"
	own := fs.parPlace(s.Arr) // parallel.go
	a := fs.borrow(s.Arr)
	b, parts := fs.fieldTarget(fe, what)
	if sb, rest, commit, ok := fs.tupleStandIn(b, parts); ok {
		// Into a part of a tuple ('t.1[i] = v', 't.0.items[i] = v'):
		// written through a stand-in for the part (tuples.go).
		defer commit()
		b, parts = sb, rest
	}
	if fs.c.linElem(a.Elem) {
		throw(fs.c.archElem(linStoreErr(s, a), TyEnum{Name: a.Elem.Name}))
	}
	j := -1
	if a.Data != nil && len(parts) > 0 {
		j = fs.slotOf(b, parts, fe, what)
	}
	_, gone := fs.consumed[b]
	i := fs.wantInt(s.Idx, fs.infer(s.Idx))
	fs.boundsCheck(s.Idx.Info().Pos, s.Arr, i, a, &s.RTCheck, &s.RTProved)
	fs.inRegion(own, i, s.Idx.Info().Pos)
	vt := fs.inferExpect(s.Val, fs.wantElem(a.Elem))
	if !fs.fitsElem(vt, a.Elem, s.Val, s.Val.Info().Pos, "the value") {
		errf(s.Val.Info().Pos, "cannot store %s in an array of %s", shape(vt), elemName(a.Elem))
	}
	fs.notUsedUpBy(b, gone, describe(fe)+"[...]")
	if cur, isArr := b.ty.(TyArr); isArr && len(parts) == 0 && cur.Data != nil {
		// The array part of a tuple itself.
		cur.Data = static.Store(cur.Data, i, fs.stored(a, vt))
		b.ty = fs.named(b.name, cur, len(fs.vars))
		return
	}
	if j < 0 {
		return // contents not tracked (str or enum elements)
	}
	before, ok := b.ty.(TyRec)
	if !ok {
		return
	}
	cur := before.Idx[j] // now: the value may have written the array too
	fs.setSlots(b, map[int]static.Term{j: static.Store(cur, i, fs.stored(a, vt))})
	fs.reprove(b, before, parts, s.Pos)
}

// ---- calls ----

// argPlace is an argument that names a place: a variable or a field
// path in it.
type argPlace struct {
	b     *binding
	parts []string
	arg   syntax.Expr
	i     int  // the parameter
	at    int  // len(fs.wrote) when it was borrowed
	write bool // the callee may write it
}

// writableArg checks an argument the callee may write through its
// borrowed parameter p.
func (fs *fstate) writableArg(arg syntax.Expr, p ParamSig, fn string) {
	what := fmt.Sprintf("'%s' may write its parameter '%s'", fn, p.Name)
	fs.parWrite(arg, arg.Info().Pos) // parallel.go
	fs.writesPlace(arg, arg.Info().Pos)
	arg = viewBase(arg) // view.go: who may write a part may write it there
	switch a := arg.(type) {
	case *syntax.VarE:
		if fs.readOnly(a) {
			throw(fs.readOnlyErr(a, a.Pos, what))
		}
	case *syntax.IndexE:
		// An element: the array must be one we may change.
		if root := rootVar(a); root != nil && fs.readOnly(root) {
			throw(fs.readOnlyErr(root, a.Pos, what))
		}
	case *syntax.FieldE:
		if inTupElem(a) {
			fs.placeRoot(elemRoot(a), what)
			return // inside a tuple element: read fresh (tuparr.go)
		}
		b, parts := fs.elemStandIn(a, what)
		if b == nil {
			b, parts = fs.fieldTarget(a, what)
		}
		if sb, rest, _, ok := fs.tupleStandIn(b, parts); ok {
			if len(rest) == 0 {
				return // a part of a tuple: tracked as a whole (tuples.go)
			}
			b, parts = sb, rest
		}
		switch t := p.Ty.(type) {
		case TyArr:
			if t.Data != nil {
				fs.slotOf(b, parts, a, what)
			}
		case TyRec:
			inner := fs.c.recs.at(t.Name)
			for _, q := range inner.Paths {
				fs.slotOf(b, append(append([]string(nil), parts...), strings.Split(q, ".")...), a, what)
			}
		}
	}
}

// noOverlap rejects a call that receives two overlapping places (a and
// a, or v and v.f) when it may write one of them: through the other
// parameter the callee would read contents it does not know changed.
func (fs *fstate) noOverlap(e *syntax.CallE, places []argPlace) {
	prefix := func(a, b []string) bool {
		if len(a) > len(b) {
			a, b = b, a
		}
		for i := range a {
			if a[i] != b[i] {
				return false
			}
		}
		return true
	}
	for i, x := range places {
		for _, y := range places[i+1:] {
			if x.b != y.b || !(x.write || y.write) || !prefix(x.parts, y.parts) {
				continue
			}
			if fs.viewsApart(x, y, e.Name) { // view.go
				continue
			}
			w := x
			if !w.write {
				w = y
			}
			throw(diag.Errorf(y.arg.Info().Pos, "'%s' and '%s' overlap, and '%s' may write '%s'", describe(x.arg), describe(y.arg), e.Name, describe(w.arg)).
				Note("through the other parameter it would see stale contents; pass the two in separate calls"))
		}
	}
}

// elemStandIn is, for a field path fe through an array element
// ('a[i].items', 'a[i].inner.items'), a binding standing for the
// element as it is now, and the path from it to fe
// (nil if fe does not go through an element). The array must be one we
// may change (placeRoot; what words the error, "" when already
// checked).
func (fs *fstate) elemStandIn(fe *syntax.FieldE, what string) (*binding, []string) {
	var parts []string
	var x syntax.Expr = fe
	for {
		f, ok := x.(*syntax.FieldE)
		if !ok {
			break
		}
		parts = append([]string{f.Field}, parts...)
		x = f.X
	}
	ie, ok := x.(*syntax.IndexE)
	if !ok {
		return nil, nil
	}
	if what != "" {
		fs.placeRoot(ie, what)
	}
	rec, ok := fs.elemReads[ie]
	if !ok {
		return nil, nil
	}
	return &binding{name: describe(ie), ty: fs.elemNow(ie, rec)}, parts
}

// writtenArgs gives the places a callee may write their contents after
// the call: fresh values for the callee's post-states (m maps each
// post-state to its value, for the 'ensures'). It returns what must be
// re-proved once the 'ensures' are assumed.
func (fs *fstate) writtenArgs(e *syntax.CallE, callee *Sig, m map[string]static.Term) func() {
	type redo struct {
		b     *binding
		parts []string
		pos   diag.Pos
		elem  *syntax.IndexE // b stands for this element
	}
	var todo []redo
	// What each record was before the call: one call may write several
	// places in it, and only the state before all of them is real.
	before := map[*binding]TyRec{}
	keep := func(b *binding) {
		if _, ok := before[b]; !ok {
			before[b], _ = b.ty.(TyRec)
		}
	}
	// The same for the elements that arguments are inside of. Two arguments
	// may be parts of one element, so what is proved again in the end is the
	// element as all writes leave it, not a stand-in that saw one of them.
	were := map[*syntax.IndexE]TyRec{}
	for _, arg := range e.Args {
		for ie := elemRoot(viewBase(arg)); ie != nil; ie = elemRoot(ie.Arr) {
			if r, ok := fs.elemReads[ie]; ok {
				were[ie] = fs.elemNow(ie, r)
			}
		}
	}
	redoAll := func(rp *rowPlace, pos diag.Pos) {
		for ; rp != nil; rp = rp.up {
			if rp.elem != nil {
				before[rp.b] = were[rp.elem]
			}
			todo = append(todo, redo{rp.b, rp.parts, pos, rp.elem})
		}
	}
	for i, p := range callee.Params {
		arg := e.Args[i]
		// Through a view, the callee writes a part of the array (view.go):
		// the parameter's contents are that part of the new ones.
		view, isView := fs.viewOf(arg)
		if isView {
			arg = view.base
		}
		stat := m
		if isView {
			stat = nil
		}
		post := func(now static.Term) {
			if isView {
				now = static.Seg(now, view.lo, view.hi)
			}
			m[p.Post.ID] = now
		}
		if ie, ok := arg.(*syntax.IndexE); ok && p.Post != nil {
			// A row lent in place (f(g[r])): the row of a two-dimensional
			// g gets the callee's post-state, with its length (rows.go).
			nv := fs.fresh(describe(arg), p.Post.S)
			post(nv)
			rp := fs.storeIntoRow(ie, func(row static.Term) static.Term {
				n, cells := static.RowLen(row), static.RowCells(row)
				if isView {
					fs.outside(view, nv, cells, n)
				}
				fs.keepWritten(nv, cells, n, callee, i, "", stat)
				return static.Row(nv, n)
			}, keep)
			redoAll(rp, arg.Info().Pos)
			continue
		}
		root, parts := fieldPath(arg)
		var b *binding
		var in *syntax.IndexE // the element that b stands for
		if root != nil {
			b = fs.lookupBinding(root.Name)
		} else if fe, ok := arg.(*syntax.FieldE); ok && (p.Post != nil || p.PostIdx != nil) {
			// A place inside an array element: written through a
			// stand-in for the element, which goes back into its array.
			if b, parts = fs.elemStandIn(fe, ""); b != nil {
				in = elemRoot(fe)
			}
		}
		// changed notes that the slots js of b, at parts, have new values.
		changed := func(js []int) {
			var up *rowPlace
			if in != nil {
				up = fs.putElem(in, b, js, keep)
				before[b] = were[in]
			}
			if len(parts) > 0 {
				todo = append(todo, redo{b, parts, arg.Info().Pos, in})
			}
			redoAll(up, arg.Info().Pos)
		}
		if ie, ok := arg.(*syntax.IndexE); ok && p.PostIdx != nil {
			if r, ok := fs.elemReads[ie]; ok && fs.elemTerm(ie) != nil { // f(a[i]) itself
				b, parts, in = &binding{name: describe(ie), ty: fs.elemNow(ie, r)}, nil, ie
			}
		}
		var commit func() // a part of a tuple goes back into it (tuples.go)
		if b != nil {
			if sb, rest, cm, ok := fs.tupleStandIn(b, parts); ok {
				b, parts, commit = sb, rest, cm
			}
		}
		if p.Post != nil {
			nv := fs.fresh(describe(arg), p.Post.S)
			post(nv)
			if b == nil {
				continue
			}
			if a, ok := b.ty.(TyArr); ok && len(parts) == 0 {
				fs.c.markElems(nv, a.Elem)
				fs.keepWritten(nv, a.Data, a.Len, callee, i, "", stat)
				if isView && a.Data != nil {
					fs.outside(view, nv, a.Data, a.Len)
				}
				a.Data = nv
				b.ty = a
				fs.wrote = append(fs.wrote, b)
			} else if r, ok := b.ty.(TyRec); ok && len(parts) > 0 {
				j, ok := fs.c.recs.at(r.Name).Slots[strings.Join(parts, ".")]
				if ok {
					keep(b)
					fs.keepWritten(nv, r.Idx[j], fs.c.slotLen(fs.c.recs.at(r.Name), r.Idx, parts), callee, i, "", stat)
					if isView {
						fs.outside(view, nv, r.Idx[j], fs.c.slotLen(fs.c.recs.at(r.Name), r.Idx, parts))
					}
					fs.setSlots(b, map[int]static.Term{j: nv})
					changed([]int{j})
				}
			}
		}
		if pt, isTup := p.Ty.(TyTup); isTup && p.PostIdx != nil {
			// A borrowed tuple: its free leaves get the post-states.
			upd := map[int]static.Term{}
			byPath := map[string]static.Term{}
			for j, l := range fs.c.tupLeaves(pt, "") {
				pv := p.PostIdx[j]
				if pv == nil {
					continue
				}
				shown := describe(arg) + "." + l.path
				nv := fs.fresh(shown, pv.S)
				nv.Names = pv.Names
				m[pv.ID] = nv
				if scalarSort(pv.S) && callee.Decl != nil {
					fs.explain(nv, fmt.Sprintf("'%s' (called on line %d) may write '%s', so the caller knows of it only what the 'ensures' of '%s' says",
						e.Name, e.Pos.Line, shown, e.Name))
				}
				upd[j] = nv
				byPath[l.path] = nv
			}
			if ie, ok := arg.(*syntax.IndexE); ok && fs.rowIdx[ie] != nil {
				fs.storeTupElem(ie, byPath, keep) // an element of an array of tuples (tuparr.go)
			}
			if b != nil && len(parts) == 0 {
				if cur, ok := b.ty.(TyTup); ok {
					b.ty = fs.c.setLeaves(cur, upd)
					fs.wrote = append(fs.wrote, b)
				}
			}
		} else if p.PostIdx != nil {
			r, _ := p.Ty.(TyRec)
			inner := fs.c.recs.at(r.Name)
			upd := map[int]static.Term{}
			var rt TyRec
			var rdef *RecDef
			if b != nil {
				rt, _ = b.ty.(TyRec)
				if rt.Name != "" {
					rdef = fs.c.recs.at(rt.Name)
				}
			}
			for _, q := range inner.Paths {
				pv := p.PostIdx[inner.Slots[q]]
				if pv == nil {
					continue // not written (rowsOnly, recPost)
				}
				shown := describe(arg) + "." + slotShown(inner, q)
				nv := fs.fresh(shown, pv.S)
				nv.Names = pv.Names
				m[pv.ID] = nv
				if scalarSort(pv.S) && callee.Decl != nil {
					fs.explain(nv, fmt.Sprintf("'%s' (called on line %d) may write '%s', so the caller knows of it only what the 'ensures' of '%s' says",
						e.Name, e.Pos.Line, shown, e.Name))
				}
				if rdef == nil {
					continue
				}
				path := q
				if len(parts) > 0 {
					path = strings.Join(parts, ".") + "." + q
				}
				if j, ok := rdef.Slots[path]; ok {
					fs.keepWritten(nv, rt.Idx[j], fs.c.slotLen(rdef, rt.Idx, strings.Split(path, ".")), callee, i, q, stat)
					upd[j] = nv
				}
			}
			if len(upd) > 0 {
				keep(b)
				fs.setSlots(b, upd)
				changed(slices.Collect(maps.Keys(upd)))
			}
		}
		if commit != nil {
			commit()
		}
	}
	return func() {
		for _, r := range todo {
			if r.elem != nil {
				r.b.ty = fs.elemNow(r.elem, r.b.ty.(TyRec))
			}
			fs.reprove(r.b, before[r.b], r.parts, r.pos)
		}
	}
}

// recPost adds, for a function that may write the record it borrows as
// p, a post-state for each slot and the invariant of the record it
// leaves as a postcondition (added by elabSig).
//
// With rowsOnly (the function writes the record only through elements
// of its arrays) only the slots of two-dimensional arrays of rows
// (rows.go) and of arrays of structs (structarr.go) change.
//
// A slot that d, whose parameter i this is, never writes keeps its
// value and has no post-state (fieldpaths.go).
func (c *checker) recPost(ps *ParamSig, r TyRec, rowsOnly bool, d *syntax.FnDecl, i int) {
	def := c.recs.at(r.Name)
	if len(def.Paths) == 0 {
		return
	}
	if rowsOnly {
		any := false
		for _, q := range def.Paths {
			any = any || writtenInside(r.Idx[def.Slots[q]].Sort())
		}
		if !any {
			return
		}
	}
	ps.PostIdx = make([]*static.Var, len(r.Idx))
	for _, q := range def.Paths {
		j := def.Slots[q]
		if rowsOnly && !writtenInside(r.Idx[j].Sort()) {
			continue
		}
		if !c.writesSlot(d, i, q) {
			continue
		}
		shown := ps.Name + "." + slotShown(def, q)
		ps.PostIdx[j] = c.freshVar(shown, r.Idx[j].Sort())
		ps.PostIdx[j].Names = def.Params[j].Names
		if v, ok := r.Idx[j].(*static.Var); ok {
			v.Display = "old(" + shown + ")"
		}
	}
}

// postRec is the type of a borrowed record parameter after the call.
func postRec(ps ParamSig) TyRec {
	r := ps.Ty.(TyRec)
	idx := append([]static.Term(nil), r.Idx...)
	for j, v := range ps.PostIdx {
		if v != nil {
			idx[j] = v
		}
	}
	return TyRec{r.Name, idx, r.Copy}
}

// hasContents reports whether writes may change a value of type t in
// place: an int/bool array, or a record holding one.
func (fs *fstate) hasContents(t Ty) bool {
	switch t := t.(type) {
	case TyArr:
		return t.Data != nil
	case TyRec:
		return len(fs.c.recs.at(t.Name).Paths) > 0
	}
	return false
}
