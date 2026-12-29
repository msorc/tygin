package check

import (
	"fmt"
	"slices"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// ---- elaboration ----

func (c *checker) checkTypeName(pos diag.Pos, name string) {
	switch name {
	case "int", "bool", "nat", "unit", "str", "float", "arr", "sender", "receiver", "task", "text", "file", "conn", "listener", "udp", "process", "seq":
		errf(pos, "'%s' is a built-in type", name)
	}
	if syntax.IsFixed(name) {
		errf(pos, "'%s' is a built-in type", name)
	}
	if c.recs.at(name) != nil || c.enums.at(name) != nil || c.externs[name] != nil {
		errf(pos, "type '%s' is defined twice", name)
	}
}

// staticSort resolves an index sort: int, bool, or an enum (an int
// that ranges over the enum's variants).
func (c *checker) staticSort(sp syntax.StaticParam) (static.Sort, *EnumDef) {
	switch sp.Sort {
	case "int":
		return static.SInt, nil
	case "bool":
		return static.SBool, nil
	case "type":
		errf(sp.Pos, "only functions take type parameters")
	case "nat":
		errf(sp.Pos, "only enum indices can be declared 'nat'; use int and a 'requires' here")
	}
	ed, ok := c.enums.get(sp.Sort)
	if !ok {
		err := diag.Errorf(sp.Pos, "unknown sort '%s' for index '%s'; use int, bool or an enum declared earlier", sp.Sort, sp.Name).
			Note("for a type parameter write '%s: type', or give it bounds: Eq, Ord, Copy, Show", sp.Name)
		err.Ask = &diag.Ask{Name: sp.Sort, Kind: "bound", Args: -1} // 'T: Ordered'
		throw(err)
	}
	if !ed.Tagged {
		errf(sp.Pos, "'%s' has its own indices, so it cannot be used as a sort; only enums like 'enum State { A, B }' can", sp.Sort)
	}
	return static.SInt, ed
}

// rangeOf says that t is the tag of one of ed's variants.
func rangeOf(ed *EnumDef, t static.Term) static.Term {
	return static.And(static.Bin(">=", t, static.Int(0)), static.Bin("<", t, static.Int(int64(len(ed.Variants)))))
}

// markTag makes counterexamples print variant names for a tag variable.
func markTag(t static.Term, ed *EnumDef) {
	if v, ok := t.(*static.Var); ok && v.Names == nil {
		v.Names = ed.names()
	}
}

// scoped looks a name up in names, then among the variants of
// tag-indexed enums, which are static constants.
func (c *checker) scoped(names map[string]sym) lookupFn {
	return func(n string) (sym, bool) {
		if x, ok := names[n]; ok {
			return x, true
		}
		return c.constSym(n)
	}
}

func (c *checker) constSym(n string) (sym, bool) {
	if n == checkerKey {
		return sym{c: c}, true
	}
	if s := c.specs[n]; s != nil {
		return sym{spec: s}, true
	}
	if c.externFns[n] {
		return sym{extern: true, other: "an extern fn"}, true
	}
	if c.isHashSpec(n) {
		return sym{other: "a function", call: c.hashSpec}, true
	}
	v := c.variants[n]
	if g := c.genVariants[n]; g != nil && v == nil {
		// A variant of a generic enum: its tag is the same in every
		// instance, so it is a constant like any other variant.
		for i, vd := range g.Variants {
			if vd.Name == n {
				if len(g.Params) > 0 {
					return sym{other: "a variant of the indexed enum " + g.Name}, true
				}
				return sym{term: static.EnumC{V: int64(i), Name: n}}, true
			}
		}
	}
	if v == nil {
		return sym{}, false
	}
	if v.Enum.Tagged {
		return sym{term: v.tagConst()}, true
	}
	return sym{other: "a variant of the indexed enum " + v.Enum.Name}, true
}

// enumSym is what a variable of enum type means in a static
// expression: its tag, when the enum is indexed by its tag.
func (c *checker) enumSym(t TyEnum) sym {
	def := c.enums.at(t.Name)
	fields := c.payloadSyms(def, t.Idx, 0) // c.xs, c.Full.xs, c.code (slots.go)
	why := c.whyOf(t)
	if def.Tagged {
		s := sym{term: t.Idx[0], fields: fields, why: why}
		s.payload, s.opaqueIdx = c.payloadIdx(def, t)
		if !def.Simple {
			s.val = t // a == b compares payloads too (valueeq.go)
		}
		return s
	}
	idx := map[string]static.Term{}
	for i, p := range def.Params[:len(def.Params)-def.Extra] {
		idx[p.Display] = t.Idx[i]
		delete(fields, p.Display) // 'l.n' is the index; 'l.Cons.n' a payload of that name
	}
	s := sym{other: "a " + t.Name, idx: idx, fields: fields, why: why, opaqueVal: def.Arch != nil || def.Dyn != "", val: t}
	s.payload, s.opaqueIdx = c.payloadIdx(def, t)
	return s
}

// payloadIdx names the scalar payloads of a generic enum instance: a
// field typed by a type parameter that is an int, bool, float or simple
// enum there is a promoted index (see promote), so 'o.value' of an
// 'o: option[int]' is the value inside a Some (meaningful only when the
// tag is Some: 'o != None ==> o.value == v'). A field typed by a type
// parameter that holds anything else there (a record, an
// archetype) is in untracked: a clause naming it is dropped in an
// instance (opaque.go) and an error elsewhere.
func (c *checker) payloadIdx(def *EnumDef, t TyEnum) (map[string]static.Term, map[string]bool) {
	if def.Generic == "" {
		return nil, nil
	}
	tmpl := c.genEnums[def.Generic]
	declared := len(def.Params) - def.Extra
	var named map[string]static.Term
	var untracked map[string]bool
	for vi, v := range def.Variants {
		for fi, f := range v.Fields {
			if tmpl == nil || vi >= len(tmpl.Variants) || fi >= len(tmpl.Variants[vi].Fields) ||
				!isTypeParam(tmpl.Variants[vi].Fields[fi].Ty, tmpl.TypeParams) {
				continue
			}
			var term static.Term
			switch ft := f.Ty.(type) {
			case TyInt:
				term = ft.Idx
			case TyBool:
				term = ft.Idx
			case TyFloat:
				term = ft.Idx
			case TyEnum:
				if fd, ok := c.enums.get(ft.Name); ok && fd.Tagged && len(ft.Idx) == 1 {
					term = ft.Idx[0]
				}
			}
			k := -1
			if pv, ok := term.(*static.Var); ok {
				for j := declared; j < len(def.Params) && j < len(t.Idx); j++ {
					if def.Params[j] == pv {
						k = j
					}
				}
			}
			if k < 0 {
				if untracked == nil {
					untracked = map[string]bool{}
				}
				untracked[f.Name] = true
				continue
			}
			if named == nil {
				named = map[string]static.Term{}
			}
			if old, dup := named[f.Name]; dup && old != t.Idx[k] {
				// Two variants name different payloads alike: neither
				// is meant.
				if untracked == nil {
					untracked = map[string]bool{}
				}
				untracked[f.Name] = true
				continue
			}
			named[f.Name] = t.Idx[k]
		}
	}
	for n := range untracked {
		delete(named, n)
	}
	return named, untracked
}

// enumArg rejects a bare integer where an enum-sorted index is expected.
func enumArg(a syntax.Expr, t static.Term, ed *EnumDef) {
	if ed == nil {
		return
	}
	if _, isInt := t.(static.IntC); isInt {
		errf(a.Info().Pos, "expected a %s here (one of %s), found the number %s", ed.Name, strings.Join(ed.names(), ", "), t)
	}
	markTag(t, ed)
}

// bareFn supplies an index the program left out: 'State' for
// 'State(s)', 'reply' for 'reply(ok)'. Parameters get universals,
// results existentials, and fields fresh holes.
type bareFn func(display string, s static.Sort) *static.Var

// namedType elaborates a use of a user type: a record like order(s, p)
// or an enum like State, State(Paid) or reply(ok). With no arguments at
// all, every index comes from bare.
func (c *checker) namedType(t *syntax.TNamed, look lookupFn, implicit implicitFn, bare bareFn) Ty {
	t = c.resolveType(t).(*syntax.TNamed)
	if t.Name == "sender" || t.Name == "receiver" {
		return c.chanType(t, look, implicit)
	}
	if t.Name == "task" {
		return c.taskType(t) // task.go
	}
	if t.Name == "text" || isHandleName(t.Name) {
		return c.textType(t, look, implicit, bare) // text.go
	}
	if c.externs[t.Name] != nil {
		return handleType(t) // ffi.go
	}
	// The last 'extra' indices are never written: they come from bare.
	indices := func(kind string, params []*static.Var, pes []*EnumDef, extra int) []static.Term {
		idx := make([]static.Term, len(params))
		declared := len(params) - extra
		fromBare := func(i int) {
			p := params[i]
			v := bare(p.Display, p.S)
			if pes[i] != nil {
				markTag(v, pes[i])
			} else if v.Names == nil {
				v.Names = p.Names
			}
			idx[i] = v
		}
		if len(t.Args) == 0 && bare != nil {
			for i := range params {
				fromBare(i)
			}
			return idx
		}
		if len(t.Args) != declared {
			errf(t.Pos, "%s '%s' takes %d index argument(s), got %d", kind, t.Name, declared, len(t.Args))
		}
		for i, a := range t.Args {
			idx[i] = convAt(a, look, implicit, params[i].S)
			enumArg(a, idx[i], pes[i])
		}
		for i := declared; i < len(params); i++ {
			fromBare(i)
		}
		return idx
	}
	if def, ok := c.recs.get(t.Name); ok {
		return TyRec{t.Name, indices("type", def.Params, def.ParamEnums, def.Extra), def.Decl.CStruct}
	}
	if def, ok := c.enums.get(t.Name); ok {
		if def.slots == slotsPending {
			c.enumSlots(def) // a shell of the type group being elaborated
		}
		if !def.Tagged {
			return TyEnum{t.Name, indices("enum", def.Params, def.ParamEnums, def.Extra), def.Linear}
		}
		if len(t.Args) > 1 {
			errf(t.Pos, "'%s' takes at most one index (its variant), got %d", t.Name, len(t.Args))
		}
		var tag static.Term
		if len(t.Args) == 0 {
			if bare == nil {
				errf(t.Pos, "write which variant this is, e.g. %s(%s)", t.Name, def.Variants[0].Name)
			}
			tag = bare(t.Name, static.SInt)
		} else {
			tag = convAt(t.Args[0], look, implicit, static.SInt)
			enumArg(t.Args[0], tag, def)
		}
		markTag(tag, def)
		idx := []static.Term{tag}
		for _, p := range def.Params[1:] { // payload indices (promote)
			v := bare(p.Display, p.S)
			if v.Names == nil {
				v.Names = p.Names
			}
			idx = append(idx, v)
		}
		return TyEnum{t.Name, idx, def.Linear}
	}
	if t.Name == "seq" {
		throw(seqMisplaced(t.Pos))
	}
	if c.declared[t.Name] != "" {
		errf(t.Pos, "type '%s' is used before its declaration; declare it earlier (an enum may refer only to itself and to earlier types)", t.Name)
	}
	errf(t.Pos, "unknown type '%s'", t.Name)
	return nil
}

// tyInvariants are the facts every value of type t satisfies.
func (c *checker) tyInvariants(t Ty) []static.Term {
	switch t := t.(type) {
	case TyArr: // text(n), written as a named type
		if isText(t) {
			return []static.Term{static.Bin(">=", t.Len, static.Int(0))}
		}
	case TyRec:
		def := c.recs.at(t.Name)
		m := def.inst(t.Idx)
		var out []static.Term
		for _, inv := range def.Inv {
			out = append(out, static.Subst(inv, m))
		}
		return out
	case TyEnum:
		def := c.enums.at(t.Name)
		if def.Arch != nil || def.Dyn != "" { // no variants: nothing is known
			return nil
		}
		if def.Tagged {
			return []static.Term{rangeOf(def, t.Idx[0])}
		}
		m := def.inst(t.Idx)
		var out []static.Term
		for _, inv := range def.Inv {
			out = append(out, static.Subst(inv, m))
		}
		var some []static.Term
		for _, v := range def.Variants {
			if len(v.Locals) > 0 {
				// 'exists m. n == m + 1' says little and is hard for the
				// solver to prove; the disjunction is dropped (weaker, so
				// still sound). 'match' still learns the clause per arm,
				// with fresh variables for the variant's own indices.
				return out
			}
			some = append(some, static.Subst(v.Where, m))
		}
		return append(out, static.Or(some...))
	case TyChan:
		if t.Count != nil {
			return []static.Term{static.Bin(">=", t.Count, static.Int(0))}
		}
	case TyTup:
		var out []static.Term
		for _, e := range t.Elems {
			out = append(out, c.tyInvariants(e)...)
		}
		return out
	}
	return nil
}

// elabField elaborates a record field or a variant payload field;
// implicit, if set, introduces the unbound names of its indices.
func (c *checker) elabField(f syntax.FieldDecl, look lookupFn, implicit implicitFn, what string) FieldDef {
	fd := FieldDef{Name: f.Name}
	f.Ty = c.resolveType(f.Ty)
	hole := func(s static.Sort) *static.Var {
		v := c.freshVar(f.Name, s)
		fd.Holes = append(fd.Holes, v)
		return v
	}
	switch t := f.Ty.(type) {
	case *syntax.TInt:
		if t.Idx == nil {
			fd.Ty = TyInt{Idx: hole(static.SInt)}
		} else {
			idx := conv(t.Idx, look, implicit)
			wantSort(t.Idx, idx, static.SInt)
			fd.Ty = TyInt{Idx: idx}
		}
	case *syntax.TNat:
		v := hole(static.SInt)
		fd.Hyps = append(fd.Hyps, natRange(t, v))
		fd.Fixed = t.Fixed
		fd.Ty = TyInt{Idx: v, Fixed: t.Fixed}
	case *syntax.TBool:
		if t.Idx == nil {
			fd.Ty = TyBool{hole(static.SBool)}
		} else {
			idx := conv(t.Idx, look, implicit)
			wantSort(t.Idx, idx, static.SBool)
			fd.Ty = TyBool{idx}
		}
	case *syntax.TStr:
		fd.Ty = TyStr{}
	case *syntax.TUnit: // result[unit, E]: Ok(()) carries nothing
		fd.Ty = TyUnit{}
	case *syntax.TFloat:
		fd.Ty = TyFloat{W32: t.W32}
	case *syntax.TU64:
		var v static.Term
		if t.Idx != nil {
			v = conv(t.Idx, look, implicit)
			wantSort(t.Idx, v, static.SInt)
		} else {
			v = hole(static.SInt)
		}
		fd.Hyps = append(fd.Hyps, u64Range(v))
		fd.Fixed = "u64"
		fd.Ty = TyU64{v}
	case *syntax.TI128:
		var v static.Term
		if t.Idx != nil {
			v = conv(t.Idx, look, implicit)
			wantSort(t.Idx, v, static.SInt)
		} else {
			v = hole(static.SInt)
		}
		fd.Hyps = append(fd.Hyps, i128Range(v))
		fd.Fixed = "i128"
		fd.Ty = TyI128{v}
	case *syntax.TArr:
		// An array is owned by the value holding it. Its length is an
		// index expression (or a hole for 'arr(int)'); its contents are
		// not tracked through the field, so every read sees fresh ones.
		k := c.arrElemOf(t.Elem)
		var n static.Term
		if t.Len == nil {
			n = hole(static.SInt)
		} else {
			n = conv(t.Len, look, implicit)
			wantSort(t.Len, n, static.SInt)
		}
		var data static.Term
		if sort, ok := c.dataSort(k); ok {
			data = hole(sort)
		}
		fd.Ty = TyArr{k, n, data}
	case *syntax.TNamed:
		if t.Name == "sender" || t.Name == "receiver" {
			errf(t.Pos, "%s cannot hold channel endpoints in this version", what)
		}
		if t.Name == "task" {
			errf(t.Pos, "%s cannot hold task handles in this version", what)
		}
		fd.Ty = c.namedType(t, look, implicit, func(_ string, s static.Sort) *static.Var { return hole(s) })
	case *syntax.TFn:
		fd.Ty = c.fnType(t) // a function value: copied, holds nothing
	case *syntax.TTuple:
		// An inline record without invariant or owner: each part is
		// elaborated as a field 'f.0', 'f.1', ... of its own, whose holes
		// and facts are the field's (tuples.go).
		es := make([]Ty, len(t.Elems))
		for i, e := range t.Elems {
			if r, ok := e.(*syntax.TRef); ok {
				errf(r.Pos, "a part of a tuple cannot be borrowed: a tuple holds its parts")
			}
			sub := c.elabField(syntax.FieldDecl{Pos: f.Pos, Name: fmt.Sprintf("%s.%d", f.Name, i), Ty: e}, look, implicit, what)
			fd.Holes = append(fd.Holes, sub.Holes...)
			fd.Hyps = append(fd.Hyps, sub.Hyps...)
			es[i] = sub.Ty
		}
		fd.Ty = TyTup{es}
	default:
		errf(f.Ty.TPos(), "%s must be int, nat, bool, str, an array, an enum, a record, a tuple or a function type", what)
	}
	return fd
}

// elabEnumAs elaborates an enum; an instance of a generic enum shares
// its variant names with the other instances, so they are not global.
func (c *checker) elabEnumAs(ed *syntax.EnumDecl, instance bool) *EnumDef {
	def := c.enumShell(ed, instance)
	names := c.enumParams(def)
	c.enumSlots(def) // slots.go
	for i := range ed.Variants {
		for j := range ed.Variants[i].Fields {
			f := &ed.Variants[i].Fields[j]
			f.Ty = c.resolveType(f.Ty) // in place: the C generator reads it too
			if n, ok := f.Ty.(*syntax.TNamed); ok && n.Name == ed.Name {
				def.Linear = true // recursive: values are heap nodes
			}
		}
	}
	c.enumBody(def, names)
	return def
}

// enumShell makes an enum's definition without its payloads: its name,
// its variants (names and tags) and whether it is tag-indexed. Other
// declarations can refer to a shell before its fields are elaborated,
// which is what lets types refer to each other. Outside instances, the
// variant names become global here.
func (c *checker) enumShell(ed *syntax.EnumDecl, instance bool) *EnumDef {
	if !instance {
		c.checkTypeName(ed.Pos, ed.Name)
	}
	def := &EnumDef{Decl: ed, Name: ed.Name, Tagged: len(ed.Params) == 0}
	seen := map[string]bool{}
	for j, vd := range ed.Variants {
		if seen[vd.Name] {
			errf(vd.Pos, "variant '%s' is listed twice", vd.Name)
		}
		seen[vd.Name] = true
		if prev := c.variants[vd.Name]; prev != nil && !instance {
			errf(vd.Pos, "variant '%s' is already defined in enum '%s'; variant names must be unique", vd.Name, prev.Enum.Name)
		}
		if g := c.genVariants[vd.Name]; g != nil && !instance {
			errf(vd.Pos, "variant '%s' is already defined in enum '%s'; variant names must be unique", vd.Name, g.Name)
		}
		if (builtins[vd.Name] || c.declared[vd.Name] != "") && !instance {
			errf(vd.Pos, "variant '%s' clashes with a type or built-in of the same name", vd.Name)
		}
		def.Variants = append(def.Variants, &VariantDef{Enum: def, Name: vd.Name, Tag: j})
	}
	// Known from the declaration already (enumBody sets it again), so a
	// generic instance made before the bodies (recSlots) sees the bound
	// Ord of a simple enum.
	def.Simple = simpleDecl(ed)
	if !instance {
		for _, v := range def.Variants {
			c.variants[v.Name] = v
		}
	}
	return def
}

// enumParams elaborates an enum's indices and returns their names.
func (c *checker) enumParams(def *EnumDef) map[string]sym {
	ed := def.Decl
	names := map[string]sym{}
	if def.Tagged {
		def.Params = []*static.Var{c.freshVar(ed.Name, static.SInt)}
		def.ParamEnums = []*EnumDef{nil}
		markTag(def.Params[0], def)
	}
	for _, sp := range ed.Params {
		if _, dup := names[sp.Name]; dup {
			errf(sp.Pos, "duplicate index '%s'", sp.Name)
		}
		if sp.Sort == "nat" { // enum list(n: nat): an int index that is >= 0
			v := c.freshVar(sp.Name, static.SInt)
			def.Params = append(def.Params, v)
			def.ParamEnums = append(def.ParamEnums, nil)
			names[sp.Name] = sym{term: v}
			def.Inv = append(def.Inv, static.Bin(">=", v, static.Int(0)))
			continue
		}
		sort, pe := c.staticSort(sp)
		v := c.freshVar(sp.Name, sort)
		def.Params = append(def.Params, v)
		def.ParamEnums = append(def.ParamEnums, pe)
		names[sp.Name] = sym{term: v}
		if pe != nil {
			markTag(v, pe)
			def.Inv = append(def.Inv, rangeOf(pe, v))
		}
	}
	return names
}

// enumBody elaborates the payloads and 'where' clauses of an enum whose
// shell and indices are done. Field types are resolved in place first.
func (c *checker) enumBody(def *EnumDef, names map[string]sym) {
	ed := def.Decl
	for i := range ed.Variants {
		for j := range ed.Variants[i].Fields {
			f := &ed.Variants[i].Fields[j]
			f.Ty = c.resolveType(f.Ty)
		}
	}
	for j, vd := range ed.Variants {
		v := def.Variants[j]
		// Names in payload types that are not enum indices are the
		// variant's own (m in 'Cons(tail: list(m)) where n == m + 1').
		vnames := map[string]sym{}
		for k, x := range names {
			vnames[k] = x
		}
		vlook := c.scoped(vnames)
		local := func(name string, pos diag.Pos, s static.Sort) static.Term {
			if c.variants[name] != nil || c.genVariants[name] != nil {
				errf(pos, "'%s' is a variant, not an index", name)
			}
			lv := c.freshVar(name, s)
			v.Locals = append(v.Locals, lv)
			vnames[name] = sym{term: lv}
			return lv
		}
		fseen := map[string]bool{}
		for _, f := range vd.Fields {
			if fseen[f.Name] {
				errf(f.Pos, "duplicate field '%s' in variant '%s'", f.Name, vd.Name)
			}
			fseen[f.Name] = true
			var fd FieldDef
			if n, ok := f.Ty.(*syntax.TNamed); ok && n.Name == def.Name {
				fd = c.selfField(def, f, n, vlook, local)
			} else {
				fd = c.elabField(f, vlook, local, "variant fields")
				c.slotField(def.Slots, def.Params, &fd, vd.Name+"."+f.Name) // slots.go
			}
			if isLinear(fd.Ty) {
				def.Linear = true
			}
			v.Fields = append(v.Fields, fd)
		}
		switch {
		case def.Tagged:
			if vd.Where != nil {
				errf(vd.Where.Info().Pos, "a 'where' clause constrains enum indices, but '%s' has none; declare them like 'enum %s(n) { ... }'", ed.Name, ed.Name)
			}
			v.Where = static.Eq(def.Params[0], v.tagConst())
		case vd.Where != nil:
			w := conv(vd.Where, vlook, nil)
			wantSort(vd.Where, w, static.SBool)
			v.Where = w
		default:
			v.Where = static.Bool(true)
		}
	}
	def.Simple = def.Tagged
	for _, v := range def.Variants {
		if len(v.Fields) > 0 {
			def.Simple = false
		}
	}
	ed.Linear = def.Linear // for the C generator: values are heap nodes
}

// selfField elaborates a payload field whose type is the enum being
// declared, like 'tail: list(m)'. Such an enum is linear.
func (c *checker) selfField(def *EnumDef, f syntax.FieldDecl, t *syntax.TNamed, look lookupFn, implicit implicitFn) FieldDef {
	fd := FieldDef{Name: f.Name}
	idx := make([]static.Term, len(def.Params))
	declared := len(def.Params) - def.Extra
	hole := func(i int) {
		p := def.Params[i]
		v := c.freshVar(f.Name, p.S)
		v.Names = p.Names
		fd.Holes = append(fd.Holes, v)
		idx[i] = v
	}
	switch {
	case def.Tagged && len(t.Args) > 0:
		errf(t.Pos, "write just '%s' here: a recursive field of '%s' can be any variant", def.Name, def.Name)
	case len(t.Args) == 0:
		for i := range def.Params {
			hole(i)
		}
	case len(t.Args) != declared:
		errf(t.Pos, "enum '%s' takes %d index argument(s), got %d", def.Name, declared, len(t.Args))
	default:
		for i, a := range t.Args {
			idx[i] = convAt(a, look, implicit, def.Params[i].S)
			enumArg(a, idx[i], def.ParamEnums[i])
		}
		for i := declared; i < len(def.Params); i++ {
			hole(i) // the slots of the inner value (slots.go)
		}
	}
	fd.Ty = TyEnum{def.Name, idx, true}
	return fd
}

func ctorRef(v *VariantDef) *syntax.CtorRef {
	return &syntax.CtorRef{Enum: v.Enum.Name, Tag: v.Tag, Fields: v.fieldNames()}
}

// ---- values ----

// fieldTy is the type of a field of a value whose owner has indices
// idx: holes become fresh variables, and the field's facts are assumed.
func (fs *fstate) fieldTy(params []*static.Var, idx []static.Term, fd FieldDef, display string) Ty {
	return fs.fieldTyIn(inst(params, idx), fd, display)
}

// assumeLens assumes that the length of the array t, or of every array
// that the tuple t holds, is not negative.
func (fs *fstate) assumeLens(t Ty) {
	switch t := t.(type) {
	case TyArr:
		fs.assume(static.Bin(">=", t.Len, static.Int(0)))
	case TyTup:
		for _, e := range t.Elems {
			fs.assumeLens(e)
		}
	}
}

// fieldTyIn is fieldTy where base maps the owner's indices (and a
// variant's own indices) to terms.
func (fs *fstate) fieldTyIn(base map[string]static.Term, fd FieldDef, display string) Ty {
	m := make(map[string]static.Term, len(base)+len(fd.Holes))
	for k, x := range base {
		m[k] = x
	}
	holes := map[string]bool{}
	for _, h := range fd.Holes {
		v := fs.fresh(display, h.S)
		v.Names = h.Names
		m[h.ID] = v
		holes[v.ID] = true
	}
	t := substTy(fd.Ty, m)
	fs.c.namePayloads(t, display, holes)
	fs.assumeLens(t)
	for _, h := range fd.Hyps {
		fs.assume(static.Subst(h, m))
	}
	for _, h := range fs.c.tyInvariants(t) {
		fs.assume(h)
	}
	return t
}

type fieldVal struct {
	fd  FieldDef
	val syntax.Expr
	pre Ty // the value's type, if already inferred
}

type pendEq struct {
	want, have static.Term
	pos        diag.Pos
	field      string
}

// fillFields checks each value against its field's template. Where a
// template has a bare index variable (or a hole), the value's index
// solves it; any other position becomes an equation to prove later.
func (fs *fstate) fillFields(owner string, params []*static.Var, m map[string]static.Term, vals []fieldVal) []pendEq {
	solvable := map[string]bool{}
	for _, v := range params {
		solvable[v.ID] = true
	}
	var eqs []pendEq
	for _, fv := range vals {
		for _, h := range fv.fd.Holes {
			solvable[h.ID] = true
		}
		got := fv.pre
		if got == nil {
			got = fs.inferTy(fv.val, fv.fd.Ty)
		}
		got = coerceWide(fv.fd.Ty, fv.val, got) // a constant int field value (u64.go)
		pos := fv.val.Info().Pos
		if shape(got) != shape(fv.fd.Ty) {
			errf(pos, "field '%s' of %s should be %s, found %s", fv.fd.Name, owner, shape(fv.fd.Ty), shape(got))
		}
		name := fv.fd.Name
		matchTy(fv.fd.Ty, got, pos, func(want, have static.Term) {
			if v, ok := want.(*static.Var); ok && solvable[v.ID] {
				if _, done := m[v.ID]; !done {
					m[v.ID] = have
					return
				}
			}
			eqs = append(eqs, pendEq{want, have, pos, name})
		})
	}
	return eqs
}

// proveFields discharges the equations and field facts left by fillFields.
func (fs *fstate) proveFields(owner string, m map[string]static.Term, vals []fieldVal, eqs []pendEq) {
	for _, q := range eqs {
		fs.prove(static.Eq(static.Subst(q.want, m), q.have), q.pos,
			fmt.Sprintf("field '%s' does not match the %s's index", q.field, owner))
	}
	for _, fv := range vals {
		for _, h := range fv.fd.Hyps {
			if w := fv.fd.Fixed; w != "" {
				fs.proveFit(static.Subst(h, m), fv.val, w, fv.val.Info().Pos, fmt.Sprintf("field '%s' is %s but the value may not fit in %s", fv.fd.Name, w, rangeText(w)),
					fmt.Sprintf("bound it, or reduce it on purpose with wrap_%s(x)", w))
				continue
			}
			fs.prove(static.Subst(h, m), fv.val.Info().Pos, fmt.Sprintf("field '%s' is nat but may be negative", fv.fd.Name))
		}
	}
}

// staticArgs converts 'T[i = e, ...]' arguments for a type's parameters.
func (fs *fstate) staticArgs(owner string, params []*static.Var, sargs []syntax.StaticArg, m map[string]static.Term) {
	byName := map[string]*static.Var{}
	for _, v := range params {
		byName[v.Display] = v
	}
	for _, sa := range sargs {
		v, ok := byName[sa.Name]
		if !ok {
			errf(sa.Pos, "'%s' has no index named '%s'", owner, sa.Name)
		}
		if sa.Val == nil {
			errf(sa.Pos, "'%s' is an index of '%s', not a type", sa.Name, owner)
		}
		t := conv(sa.Val, fs.look, nil)
		if t.Sort() != v.S {
			errf(sa.Pos, "index '%s' should be %s", sa.Name, v.S)
		}
		m[v.ID] = t
	}
}

// solveWhere fills unsolved indices from conjuncts of a variant's
// 'where' clause of the form 'i == e', 'b' or '!b'.
func solveWhere(where static.Term, params []*static.Var, m map[string]static.Term) {
	isParam := map[string]bool{}
	for _, v := range params {
		isParam[v.ID] = true
	}
	var conj []static.Term
	var flat func(t static.Term)
	flat = func(t static.Term) {
		if a, ok := t.(*static.App); ok && a.Op == "and" {
			for _, x := range a.Args {
				flat(x)
			}
			return
		}
		conj = append(conj, t)
	}
	flat(where)
	open := func(t static.Term) (*static.Var, bool) {
		v, ok := t.(*static.Var)
		if !ok || !isParam[v.ID] {
			return nil, false
		}
		_, done := m[v.ID]
		return v, !done
	}
	closed := func(t static.Term) bool {
		fv := map[string]*static.Var{}
		static.FreeVars(t, fv)
		for id := range fv {
			if _, done := m[id]; isParam[id] && !done {
				return false
			}
		}
		return true
	}
	for progress := true; progress; {
		progress = false
		for _, t := range conj {
			if v, ok := open(t); ok && v.S == static.SBool {
				m[v.ID], progress = static.Bool(true), true
				continue
			}
			a, ok := t.(*static.App)
			if !ok {
				continue
			}
			switch {
			case a.Op == "not":
				if v, ok := open(a.Args[0]); ok && v.S == static.SBool {
					m[v.ID], progress = static.Bool(false), true
				}
			case a.Op == "=":
				if v, ok := open(a.Args[0]); ok && closed(a.Args[1]) {
					m[v.ID], progress = static.Subst(a.Args[1], m), true
				} else if v, ok := open(a.Args[1]); ok && closed(a.Args[0]) {
					m[v.ID], progress = static.Subst(a.Args[0], m), true
				}
			}
		}
	}
}

// construct checks a variant constructor V or V(args).
func (fs *fstate) construct(v *VariantDef, pos diag.Pos, args []syntax.Expr, sargs []syntax.StaticArg) Ty {
	return fs.constructPre(v, pos, args, sargs, nil)
}

// constructPre is construct where pre[i], if given, is the already
// inferred type of args[i].
func (fs *fstate) constructPre(v *VariantDef, pos diag.Pos, args []syntax.Expr, sargs []syntax.StaticArg, pre []Ty) Ty {
	def := v.Enum
	if len(args) != len(v.Fields) {
		if len(v.Fields) == 0 {
			errf(pos, "variant '%s' has no fields; write just '%s'", v.Name, v.Name)
		}
		err := diag.Errorf(pos, "variant '%s' takes %d field(s), got %d", v.Name, len(v.Fields), len(args))
		for _, vd := range def.Decl.Variants {
			if vd.Name == v.Name {
				err = err.Note("its fields: %s", format.Variant(vd))
			}
		}
		if _, unit := v.Fields[0].Ty.(TyUnit); len(args) == 0 && (unit || len(def.Decl.TypeParams) > 0) && len(v.Fields) == 1 {
			err = err.Note("for a payload of type unit write %s(())", baseName(v.Name))
		}
		throw(err)
	}
	m := map[string]static.Term{}
	if len(sargs) > 0 && def.Tagged {
		errf(sargs[0].Pos, "'%s' takes no index arguments: for a %s, the variant itself is the index", v.Name, def.Name)
	}
	fs.staticArgs(def.Name, def.Params, sargs, m)
	vals := make([]fieldVal, len(args))
	for i, a := range args {
		vals[i] = fieldVal{fd: v.Fields[i], val: a}
		if pre != nil {
			vals[i].pre = pre[i]
		}
	}
	// The variant's own indices are solved like the enum's.
	params := append(append([]*static.Var(nil), def.Params...), v.Locals...)
	eqs := fs.fillFields(v.Name, params, m, vals)
	solveWhere(v.Where, params, m)
	for _, l := range v.Locals {
		if _, ok := m[l.ID]; !ok {
			errf(pos, "cannot infer the index '%s' of '%s' from its fields", l.Display, v.Name)
		}
	}
	var missing []string
	idx := make([]static.Term, len(def.Params))
	for i, p := range def.Params {
		t, ok := m[p.ID]
		if !ok && fs.want == def.Name && i < len(fs.wantIdx) && fs.wantIdx[i] != nil {
			// The expected type gives it: '-> pval(i, n)', 'let r: pval(i, n) = ...'.
			t, ok = fs.wantIdx[i], true
			m[p.ID] = t
		}
		if !ok && i >= len(def.Params)-def.Extra {
			// The payload index of another variant: unconstrained.
			v := fs.fresh(p.Display, p.S)
			v.Names = p.Names
			t, ok = v, true
		}
		if !ok {
			missing = append(missing, p.Display+" = ...")
			continue
		}
		idx[i] = t
	}
	if len(missing) > 0 {
		paren := "(...)"
		if len(v.Fields) == 0 {
			paren = ""
		}
		throw(diag.Errorf(pos, "cannot infer the index of this %s", def.Name).
			Note("give it explicitly: %s[%s]%s, or annotate the binding with its indices: let x: %s(...) = ...", v.Name, strings.Join(missing, ", "), paren, def.Name))
	}
	fs.proveFields(def.Name, m, vals, eqs)
	fs.prove(static.Subst(v.Where, m), pos, fmt.Sprintf("variant '%s' cannot be built with these indices", v.Name),
		fmt.Sprintf("'enum %s' declares '%s where %s'", def.Name, v.Name, v.Where))
	for _, inv := range def.Inv {
		fs.prove(static.Subst(inv, m), pos, fmt.Sprintf("this %s has an index out of range", def.Name),
			fmt.Sprintf("'enum %s' requires %s", def.Name, inv))
	}
	return TyEnum{def.Name, idx, def.Linear}
}

// ---- match ----

type branch struct {
	cond  static.Term
	label string      // "the 'then' branch", "the 'Paid' arm"
	path  string      // for notes: "where a[i] > 0 (line 6)", "through the 'Paid' arm of the match on line 9"
	body  syntax.Expr // what gives its value
	run   func(want expect) Ty
}

// branches checks the alternative paths of an 'if' or a 'match'. Each
// path is checked assuming its condition; afterwards the facts learned
// on it survive as 'cond ⇒ facts'. Every path must use up the same
// linear values, except paths that end in 'break' or 'continue' (dead:
// they were checked where they jumped) or in an 'abort' (stop.go). It
// also tells which paths are dead. want is the type expected of them all.
func (fs *fstate) branches(bs []branch, want expect, note string) ([]Ty, []deadKind) {
	mark := len(fs.hyps)
	start := copyConsumed(fs.consumed)
	startDead := fs.dead
	dead := make([]deadKind, len(bs))
	muts := fs.mutables()
	startTy := make([]Ty, len(muts))
	endTy := make([][]Ty, len(bs))
	for k, b := range muts {
		startTy[k] = b.ty
	}
	tys := make([]Ty, len(bs))
	facts := make([]static.Term, len(bs))
	final := make([]map[*binding]diag.Pos, len(bs))
	order, late := fs.branchOrder(bs, want) // sibling.go
	for n, i := range order {
		b := bs[i]
		if n == late {
			if w, ok := siblingWant(tys); ok {
				want = w
			}
		}
		fs.hyps = fs.hyps[:mark]
		fs.consumed = copyConsumed(start)
		fs.dead = startDead
		for k, m := range muts {
			m.ty = startTy[k]
		}
		fs.assume(b.cond)
		inner := len(fs.hyps)
		tys[i] = b.run(want)
		facts[i] = static.And(fs.hyps[inner:]...)
		endTy[i] = make([]Ty, len(muts))
		for k, m := range muts {
			endTy[i][k] = m.ty
		}
		final[i] = fs.consumed
		dead[i] = fs.dead
	}
	fs.hyps = fs.hyps[:mark]
	for i, b := range bs {
		fs.assume(static.Implies(b.cond, facts[i]))
	}
	if l := fs.loop; l != nil && len(bs) > 1 {
		// Kept so a failed measure step can say which path fails.
		g := make([]loopPath, len(bs))
		for i, b := range bs {
			g[i] = loopPath{cond: b.cond, desc: b.path}
		}
		l.paths = append(l.paths, g)
	}
	// A 'var' assigned on some path holds, afterwards, whichever value
	// the path that ran gave it.
	for k, m := range muts {
		if len(bs) == 0 {
			break
		}
		t := endTy[len(bs)-1][k]
		for j := len(bs) - 2; j >= 0; j-- {
			t = joinTy(bs[j].cond, endTy[j][k], t)
		}
		m.ty = fs.named(m.name, t, len(fs.vars))
	}
	// Every path that goes on must leave the same linear values used up.
	// (A var array may be used up before the branches and refilled on a
	// path, so compare the whole sets, not just what each path used.)
	live := -1
	for i := range bs {
		if dead[i] != alive {
			continue
		}
		if live < 0 {
			live = i
		}
		for k := range bs {
			if i == k || dead[k] != alive {
				continue
			}
			for _, x := range byPos(final[i]) {
				if _, ok := final[k][x]; ok || !fs.inScope(x) || fs.lenient[x] {
					continue
				}
				if x.of != nil { // a borrow that deferred code ended
					final[k][x] = final[i][x]
					continue
				}
				// Report it once; afterwards x may be used up or not.
				fs.setLenient(x)
				if _, before := start[x]; before {
					fs.report(diag.Errorf(fs.refilled[x], "'%s' gets a new %s in %s but not in %s", x.name, kindWord(x.ty), bs[k].label, bs[i].label).
						Note("%s", note))
					continue
				}
				if d := fs.deferUses[final[i][x]]; d != nil && d.Err {
					fs.report(diag.Errorf(final[i][x], "'%s' is used up by this 'errdefer' when a '?' returns early, but it is still owned when no '?' does", x.name).
						Note("an 'errdefer' runs only at the early return of a '?': on success, use '%s' up too (return it, hand it on or free it), or write 'defer' to free it at every exit", x.name))
					continue
				}
				fs.report(fs.errdeferNote(fs.c.archLinear(diag.Errorf(final[i][x], "'%s' is used up in %s but not in %s", x.name, bs[i].label, bs[k].label).
					Note("%s", note), x.ty), x))
			}
		}
	}
	fs.dead = startDead
	switch {
	case live >= 0:
		fs.consumed = final[live]
	case len(bs) > 0:
		fs.consumed = final[0]
		fs.dead = slices.Min(dead) // every path jumped away or stopped
	default:
		fs.consumed = start
	}
	return tys, dead
}

func byPos(m map[*binding]diag.Pos) []*binding {
	out := make([]*binding, 0, len(m))
	for b := range m {
		out = append(out, b)
	}
	sort.Slice(out, func(i, j int) bool {
		a, b := m[out[i]], m[out[j]]
		return a.Line < b.Line || (a.Line == b.Line && a.Col < b.Col)
	})
	return out
}

func patternHint(v *VariantDef) string {
	if len(v.Fields) == 0 {
		return v.Name
	}
	return v.Name + "(" + strings.Join(v.fieldNames(), ", ") + ")"
}

// useUp is the statement that ends a linear value of type t named n.
func useUp(t Ty, n string) string {
	switch t := t.(type) {
	case TyFile:
		switch t.Name() {
		case "conn", "listener", "udp":
			return "close_" + t.Name() + "(" + n + ");"
		case "process":
			return "let status = wait_process(" + n + ");"
		}
		return "close_file(" + n + ");"
	case TyChan:
		if t.Task {
			return "let r = join(" + n + ");"
		}
		return "close(" + n + ");"
	}
	return "free(" + n + ");"
}

// wildcardDrop is the error for a '_' arm (at pos) in the match of an
// owned value: it shows the arms to write instead, for the variants that
// the arms before it do not cover.
func wildcardDrop(def *EnumDef, covered map[int]bool, pos diag.Pos, scrut syntax.Expr) *diag.Error {
	var arms []string
	more := 0
	for _, v := range def.Variants {
		if covered[v.Tag] {
			continue
		}
		if len(arms) == 3 {
			more++
			continue
		}
		binds := make([]string, len(v.Fields))
		body := ""
		for i, f := range v.Fields {
			binds[i] = "_"
			if isLinear(f.Ty) {
				binds[i] = f.Name
				body += useUp(f.Ty, f.Name) + " "
			}
		}
		arm := v.Name
		if len(binds) > 0 {
			arm += "(" + strings.Join(binds, ", ") + ")"
		}
		arms = append(arms, arm+" => { "+body+"... }")
	}
	name := archDisplay(def.Name)
	err := diag.Errorf(pos, "a '_' arm would drop this %s without freeing it", name)
	if len(arms) > 0 {
		rest := ""
		if more > 0 {
			rest = fmt.Sprintf(" (and %d more)", more)
		}
		err = err.Note("matching an owned %s uses it up, so write an arm for each variant, which uses up its fields: %s%s", name, strings.Join(arms, ", "), rest)
	} else {
		err = err.Note("the arms above cover every variant: leave the '_' arm out")
	}
	if v, ok := scrut.(*syntax.VarE); ok {
		err = err.Note("to keep '%s' and only look at it, borrow it: a function with a parameter '%s: &%s' may match it with '_'", v.Name, v.Name, name)
	}
	return err
}

func (fs *fstate) match(e *syntax.MatchE) Ty {
	want := fs.expected()
	// A borrowed linear enum is looked into, not moved: its payload
	// fields are borrowed too. Any other scrutinee is used up.
	var st Ty
	borrowed, lent := false, false
	var loan *binding // what a lent scrutinee is lent from (forin.go)
	var root *binding // for a field: the variable that owns it
	var rootGone bool
	var inElem bool // the scrutinee is (inside) an element of an array
	wroteMark := len(fs.wrote)
	scrut := func() Ty {
		switch x := e.Scrut.(type) {
		case *syntax.VarE:
			if b := fs.lookupBinding(x.Name); b != nil && b.borrowed && isLinear(b.ty) {
				fs.use(x)
				borrowed, lent, loan = true, b.lent, b.loan
				x.RT = rtOf(b.ty)
				return b.ty
			}
		case *syntax.FieldE, *syntax.IndexE:
			// A field or an array element is looked into in place, like a
			// borrowed value.
			var t Ty
			if fe, ok := x.(*syntax.FieldE); ok {
				t = fs.fieldPlace(fe)
			} else {
				t = fs.index(x.(*syntax.IndexE))
			}
			borrowed = isLinear(t)
			inElem = elemRoot(x) != nil
			if v := rootVar(x); v != nil {
				root = fs.lookupBinding(v.Name)
				_, rootGone = fs.consumed[root]
			}
			wroteMark = len(fs.wrote)
			if t != nil {
				return t
			}
		}
		return fs.infer(e.Scrut)
	}
	if e.Try != nil {
		st = fs.tryScrut(e, scrut) // try.go
		if st == nil {
			return fs.afterBadTry(e, want)
		}
	} else {
		st = scrut()
	}
	et, ok := st.(TyEnum)
	if !ok {
		errf(e.Scrut.Info().Pos, "'match' takes apart an enum value, but this is %s", shape(st))
	}
	def := fs.c.enums.at(et.Name)
	if def.Arch != nil {
		errf(e.Scrut.Info().Pos, "'match' cannot take apart a value of type parameter '%s'; it may be any type", def.Arch.param)
	}
	if def.Dyn != "" {
		dynMatchErr(e.Scrut.Info().Pos, def.Dyn) // dyn.go
	}
	owned := et.Lin && !borrowed
	e.Owned = owned
	// Each variant's own indices are fresh for this match.
	vmaps := make([]map[string]static.Term, len(def.Variants))
	for _, v := range def.Variants {
		m := def.inst(et.Idx)
		for _, l := range v.Locals {
			m[l.ID] = fs.localVar(v, l, describe(e.Scrut), fmt.Sprintf("'%s' matched on line %d", describe(e.Scrut), e.Pos.Line))
		}
		vmaps[v.Tag] = m
	}
	var tag static.Term
	if def.Tagged {
		tag = et.Idx[0]
	} else {
		// The variant of an indexed enum is not part of its type: name
		// it, and connect each variant to its 'where' clause.
		tg := fs.fresh(describe(e.Scrut), static.SInt) // shown like the source test 'l != Nil'
		markTag(tg, def)
		fs.assume(rangeOf(def, tg))
		for _, v := range def.Variants {
			fs.assume(static.Implies(static.Eq(tg, v.tagConst()), fs.variantFacts(v, vmaps[v.Tag])))
		}
		tag = tg
	}

	covered := map[int]bool{}
	wildcard := false
	var bs []branch
	var conds []static.Term
	var bodies []syntax.Expr
	for _, arm := range e.Arms {
		if wildcard {
			errf(arm.Pos, "this arm can never run: the '_' arm above already matches everything")
		}
		var cond static.Term
		var v *VariantDef
		label := "the '_' arm"
		if arm.Variant == "_" {
			if len(arm.Binds) > 0 {
				errf(arm.Pos, "'_' matches any variant and has no fields")
			}
			if owned {
				throw(wildcardDrop(def, covered, arm.Pos, e.Scrut))
			}
			wildcard = true
			arm.Tag = -1
			var not []static.Term
			for _, w := range def.Variants {
				if covered[w.Tag] {
					not = append(not, static.Bin("distinct", tag, w.tagConst()))
				}
			}
			cond = static.And(not...)
		} else {
			v = def.variant(arm.Variant)
			if v == nil {
				throw(noVariant(arm.Pos, arm.Variant, def).
					Note("%s has: %s (use '_' for a catch-all arm)", def.Name, strings.Join(def.names(), ", ")))
			}
			if covered[v.Tag] {
				errf(arm.Pos, "variant '%s' is matched twice", v.Name)
			}
			covered[v.Tag] = true
			if len(arm.Binds) != len(v.Fields) {
				if len(v.Fields) == 0 {
					errf(arm.Pos, "variant '%s' has no fields; write just '%s'", v.Name, v.Name)
				}
				errf(arm.Pos, "variant '%s' has %d field(s); write %s", v.Name, len(v.Fields), patternHint(v))
			}
			arm.Tag = v.Tag
			arm.Fields = v.fieldNames()
			cond = static.Eq(tag, v.tagConst())
			label = fmt.Sprintf("the '%s' arm", v.Name)
		}
		conds = append(conds, cond)
		bodies = append(bodies, arm.Body)
		bs = append(bs, branch{cond: cond, label: label, path: fmt.Sprintf("through %s of the match on line %d", label, arm.Pos.Line), body: arm.Body, run: func(want expect) Ty {
			saved := fs.scope
			if v != nil && len(arm.Binds) == len(v.Fields) {
				// Show the variant's own indices through the names the arm
				// binds: 't.n' for 'Cons(h, t)', not the declared 'm'.
				for _, l := range v.Locals {
					nv, ok := vmaps[v.Tag][l.ID].(*static.Var)
					if !ok {
						continue
					}
					if d := fs.c.localName(v, l, func(i int) string {
						if arm.Binds[i] == "_" {
							return ""
						}
						return arm.Binds[i]
					}); d != "" {
						nv.Display = d
						delete(fs.explains, nv.ID)
					} else if rel := fs.c.localRelation(v, l, arm.Binds, vmaps[v.Tag]); rel != "" && fs.explains[nv.ID] != "" {
						fs.explains[nv.ID] += "; " + rel
					}
				}
			}
			seen := map[string]bool{}
			for i, b := range arm.Binds {
				if b == "_" {
					if owned && isLinear(v.Fields[i].Ty) {
						binds := slices.Clone(arm.Binds)
						binds[i] = v.Fields[i].Name
						throw(diag.Errorf(arm.BindPos[i], "'_' would drop the field '%s' of '%s' without freeing it", v.Fields[i].Name, v.Name).
							Note("bind it to a name and use it up: %s(%s) => { %s ... }", v.Name, strings.Join(binds, ", "), useUp(v.Fields[i].Ty, binds[i])))
					}
					continue
				}
				if seen[b] {
					errf(arm.BindPos[i], "'%s' is bound twice in this pattern", b)
				}
				seen[b] = true
				mark := len(fs.vars)
				fs.letBind(b, fs.aliasPayload(b, et, fs.fieldTyIn(vmaps[v.Tag], v.Fields[i], b)), arm.BindPos[i], mark)
				if e.Try != nil {
					fs.scope.b.src = e.Try.Value
				}
				if borrowed && isLinear(fs.scope.b.ty) {
					fs.scope.b.borrowed, fs.scope.b.lent, fs.scope.b.loan = true, lent, loan
					fs.scope.b.view = true
				}
			}
			wrote, assigns := len(fs.wrote), fs.assigns
			t := fs.inferExpect(arm.Body, want)
			if e.Try != nil && e.Try.Early && arm != e.Arms[0] {
				// What its cleanup writes, nothing after the '?' sees.
				fs.wrote, fs.assigns = fs.wrote[:wrote], assigns
			}
			for s := fs.scope; s != saved && fs.dead == alive; s = s.up {
				if s.b.linear() {
					if _, ok := fs.consumed[s.b]; !ok {
						throw(fs.c.archLinear(leakErr(s.b), s.b.ty))
					}
				}
			}
			fs.scope = saved
			return t
		}})
	}
	if !wildcard {
		for _, v := range def.Variants {
			if !covered[v.Tag] {
				fs.proveGuard(static.Bin("distinct", tag, v.tagConst()), e.Pos,
					fmt.Sprintf("this 'match' does not cover '%s'", v.Name), &e.RTCheck, &e.RTProved,
					fmt.Sprintf("add an arm '%s => ...' or a catch-all '_ => ...', or make sure this case cannot happen", patternHint(v)))
			}
		}
	}
	tys, dead := fs.branches(bs, want, "every arm must use up the same linear values")
	if at, gone := fs.consumed[root]; root != nil && gone && !rootGone {
		part := "field"
		if inElem {
			part = "element"
		}
		throw(diag.Errorf(at, "'%s' is used up while its %s '%s' is being matched", root.name, part, describe(e.Scrut)).
			Note("the arms borrow parts of '%s'; use it up after the 'match'", root.name))
	}
	if inElem && borrowed && root != nil {
		fs.matchElemWrites(e, root, wroteMark) // linarr.go
	}
	if len(tys) == 0 {
		return TyUnit{}
	}
	if e.Try != nil && e.Try.Early {
		return tys[0] // the other arm has left the function
	}
	t, bad := joinArms(conds, tys, dead, bodies)
	if t == nil {
		errf(e.Arms[bad].Pos, "'match' arms have different types: %s and %s", shape(tys[bad]), shape(tys[bad+1]))
	}
	return t
}

// describe names an expression briefly for messages.
// localName says how the user can read the variant-own index l (m in
// 'Cons(tail: list(m))') of one value: through the field whose type
// carries it, named by name(i) ("t.n" for 'tail: list(m)' bound as t,
// "len(a)" for 'a: arr(int, m)'). It is "" when no field carries l
// directly; the user then only knows it as l's declared name.
func (c *checker) localName(v *VariantDef, l *static.Var, name func(i int) string) string {
	isL := func(t static.Term) bool {
		x, ok := t.(*static.Var)
		return ok && x.ID == l.ID
	}
	for i, f := range v.Fields {
		n := name(i)
		if n == "" {
			continue
		}
		switch t := f.Ty.(type) {
		case TyInt:
			if isL(t.Idx) {
				return n
			}
		case TyBool:
			if isL(t.Idx) {
				return n
			}
		case TyArr:
			if isL(t.Len) {
				return "len(" + n + ")"
			}
		case TyEnum:
			d := c.enums.at(t.Name)
			for k, x := range t.Idx {
				if !isL(x) || d == nil {
					continue
				}
				if d.Tagged {
					return n
				}
				if k < len(d.Params) && d.Params[k].Display != "" {
					return n + "." + d.Params[k].Display
				}
			}
		case TyRec:
			d := c.recs.at(t.Name)
			for k, x := range t.Idx {
				if isL(x) && d != nil && k < len(d.Params)-d.Extra && d.Params[k].Display != "" {
					return n + "." + d.Params[k].Display
				}
			}
		}
	}
	return ""
}

// localRelation says how a bound field's index relates to the variant's
// own index l when it is not l itself ("'r.n' is m + 1"), for the
// fields bound to names in binds; m maps the variant's indices to this
// match's copies.
func (c *checker) localRelation(v *VariantDef, l *static.Var, binds []string, m map[string]static.Term) string {
	for i, f := range v.Fields {
		if i >= len(binds) || binds[i] == "_" {
			continue
		}
		var idx []static.Term
		var names []string
		switch t := f.Ty.(type) {
		case TyEnum:
			if d := c.enums.at(t.Name); d != nil && !d.Tagged {
				idx = t.Idx
				for _, p := range d.Params {
					names = append(names, p.Display)
				}
			}
		case TyArr:
			idx, names = []static.Term{t.Len}, []string{""}
		}
		for k, x := range idx {
			vs := map[string]*static.Var{}
			static.FreeVars(x, vs)
			if _, ok := vs[l.ID]; !ok || k >= len(names) {
				continue
			}
			what := binds[i] + "." + names[k]
			if names[k] == "" {
				what = "len(" + binds[i] + ")"
			}
			return fmt.Sprintf("'%s' is %s", what, static.Subst(x, m))
		}
	}
	return ""
}

// localVar makes the fresh copy of variant v's own index l for one
// value: what is the variable or field the user wrote, where says where
// it is taken apart ("'cur' matched on line 5"). It is shown as the
// field that carries it ("cur.tail.n"); otherwise it keeps l's declared
// name and messages that mention it explain it.
func (fs *fstate) localVar(v *VariantDef, l *static.Var, what, where string) *static.Var {
	disp := fs.c.localName(v, l, func(i int) string { return what + "." + v.Fields[i].Name })
	nv := fs.fresh(l.Display, l.S)
	nv.Names = l.Names
	if disp != "" {
		nv.Display = disp
	} else {
		fs.explain(nv, fmt.Sprintf("'%s' is the index of that name in the declaration of variant '%s', for %s", l.Display, v.Name, where))
	}
	return nv
}

// explain records a note for messages whose goal mentions v.
func (fs *fstate) explain(v *static.Var, note string) {
	if fs.explains == nil {
		fs.explains = map[string]string{}
	}
	fs.explains[v.ID] = note
}

// explainNotes gives the notes for the explained vars in t, by display.
func (fs *fstate) explainNotes(t static.Term) []string {
	if len(fs.explains) == 0 {
		return nil
	}
	vs := map[string]*static.Var{}
	static.FreeVars(t, vs)
	var out []string
	for id := range vs {
		if n, ok := fs.explains[id]; ok {
			out = append(out, n)
		}
	}
	sort.Strings(out)
	return slices.Compact(out) // one note per call, not per part of its result
}

func describe(e syntax.Expr) string {
	if n := syntax.ConstOf(e); n != "" {
		return n
	}
	switch e := e.(type) {
	case *syntax.VarE:
		return e.Name
	case *syntax.CallE:
		return e.Name + "(...)"
	case *syntax.FieldE:
		return describe(e.X) + "." + e.Field
	case *syntax.IndexE:
		i := "i"
		switch x := e.Idx.(type) {
		case *syntax.VarE:
			i = x.Name
		case *syntax.IntE:
			if i = x.Const; i == "" {
				i = fmt.Sprint(x.Val)
			}
		}
		return describe(e.Arr) + "[" + i + "]"
	}
	return "value"
}

// aliasPayload gives a scalar, array or text payload bound by a match
// arm ('Failed(c)', 'Some(t)' of an 'option[text]') its own value, length
// and contents variables, equal to the ones the scrutinee's indices
// hold, so messages say 'c', 'len(t)' and 't[0]' rather than 'r.code' or
// 'o.value'.
// Other types and parts that are not the scrutinee's indices are left as
// they are.
func (fs *fstate) aliasPayload(name string, et TyEnum, t Ty) Ty {
	own := func(x static.Term) *static.Var {
		v, isVar := x.(*static.Var)
		if !isVar {
			return nil
		}
		for _, i := range et.Idx {
			if j, ok := i.(*static.Var); ok && j == v {
				return v
			}
		}
		return nil
	}
	value := func(x static.Term) static.Term {
		v := own(x)
		if v == nil {
			return x
		}
		nv := fs.fresh(name, v.S)
		nv.Names = v.Names
		fs.assume(static.Eq(nv, v))
		return nv
	}
	switch t := t.(type) {
	case TyInt:
		t.Idx = value(t.Idx)
		return t
	case TyU64:
		return TyU64{value(t.Idx)}
	case TyI128:
		return TyI128{value(t.Idx)}
	case TyBool:
		return TyBool{value(t.Idx)}
	}
	a, ok := t.(TyArr)
	if !ok {
		return t
	}
	if v := own(a.Len); v != nil {
		nv := fs.fresh("len("+name+")", static.SInt)
		fs.assume(static.Eq(nv, v))
		a.Len = nv
	}
	if v := own(a.Data); v != nil {
		nv := fs.fresh(name, v.S)
		fs.c.markElems(nv, a.Elem)
		fs.assume(static.Eq(nv, v))
		a.Data = nv
	}
	return a
}
