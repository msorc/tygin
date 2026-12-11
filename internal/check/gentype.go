package check

import (
	"sort"
	"strings"
	"sync"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/format"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Generic enums and records are monomorphized like generic functions:
// option[int] is a copy of 'enum option[T: type]' with T = int, named
// by its key "option[int]". The key is also a valid type name, so an
// instance can be written (and passed as a type argument) as a plain
// TNamed. Instances are created on demand, also while bodies are being
// checked in parallel, so the type tables are guarded.

// table is a map that is safe to read while other goroutines add to it.
type table[T any] struct {
	mu sync.RWMutex
	m  map[string]T
}

func newTable[T any]() *table[T] { return &table[T]{m: map[string]T{}} }

func (t *table[T]) get(n string) (T, bool) {
	t.mu.RLock()
	defer t.mu.RUnlock()
	v, ok := t.m[n]
	return v, ok
}

func (t *table[T]) at(n string) T {
	v, _ := t.get(n)
	return v
}

func (t *table[T]) put(n string, v T) {
	t.mu.Lock()
	t.m[n] = v
	t.mu.Unlock()
}

// putNew stores v unless n is taken, and returns what n holds.
func (t *table[T]) putNew(n string, v T) (T, bool) {
	t.mu.Lock()
	defer t.mu.Unlock()
	if old, ok := t.m[n]; ok {
		return old, false
	}
	t.m[n] = v
	return v, true
}

func (t *table[T]) keys() []string {
	t.mu.RLock()
	defer t.mu.RUnlock()
	out := make([]string, 0, len(t.m))
	for k := range t.m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

// registerGenericTypes records the generic enums and records of a
// program; their bodies are elaborated per instance.
func (c *checker) registerGenericTypes(prog *syntax.Program) {
	tparams := func(sps []syntax.StaticParam) {
		seen := map[string]bool{}
		for _, tp := range sps {
			if seen[tp.Name] {
				errf(tp.Pos, "duplicate type parameter '%s'", tp.Name)
			}
			seen[tp.Name] = true
			if c.declared[tp.Name] != "" {
				errf(tp.Pos, "type parameter '%s' hides the type of the same name", tp.Name)
			}
		}
	}
	for _, ed := range prog.Enums {
		if len(ed.TypeParams) == 0 {
			continue
		}
		c.checkTypeName(ed.Pos, ed.Name)
		if _, dup := c.genEnums[ed.Name]; dup {
			errf(ed.Pos, "type '%s' is defined twice", ed.Name)
		}
		tparams(ed.TypeParams)
		checkSelfRefs(ed)
		c.genEnums[ed.Name] = ed
		seen := map[string]bool{}
		for _, vd := range ed.Variants {
			if seen[vd.Name] {
				errf(vd.Pos, "variant '%s' is listed twice", vd.Name)
			}
			seen[vd.Name] = true
			if c.genVariants[vd.Name] != nil {
				errf(vd.Pos, "variant '%s' is already defined in enum '%s'; variant names must be unique", vd.Name, c.genVariants[vd.Name].Name)
			}
			if builtins[vd.Name] || c.declared[vd.Name] != "" {
				errf(vd.Pos, "variant '%s' clashes with a type or built-in of the same name", vd.Name)
			}
			c.genVariants[vd.Name] = ed
		}
	}
	for _, td := range prog.Types {
		if len(td.TypeParams) == 0 {
			continue
		}
		c.checkTypeName(td.Pos, td.Name)
		tparams(td.TypeParams)
		c.genRecs[td.Name] = td
	}
}

// checkSelfRefs makes sure a generic enum refers to itself only as a
// whole payload type with its own parameters (list[T] in list[T]), so
// every instance has finitely many instances under it.
func checkSelfRefs(ed *syntax.EnumDecl) {
	for _, vd := range ed.Variants {
		for _, f := range vd.Fields {
			var uses []*syntax.TNamed
			syntax.MapTypes(f.Ty, func(x syntax.TypeExpr) syntax.TypeExpr {
				if n, ok := x.(*syntax.TNamed); ok && n.Name == ed.Name {
					uses = append(uses, n)
				}
				return x
			})
			if len(uses) == 0 {
				continue
			}
			top, ok := f.Ty.(*syntax.TNamed)
			same := ok && len(uses) == 1 && top.Name == ed.Name && len(top.TypeArgs) == len(ed.TypeParams)
			for i := 0; same && i < len(top.TypeArgs); i++ {
				an, ok := top.TypeArgs[i].(*syntax.TNamed)
				same = ok && an.Name == ed.TypeParams[i].Name && len(an.TypeArgs) == 0 && len(an.Args) == 0
			}
			if !same {
				errf(uses[0].Pos, "a generic enum refers to itself only as a field type with its own parameters, like '%s'", selfName(ed))
			}
		}
	}
}

func selfName(ed *syntax.EnumDecl) string {
	names := make([]string, len(ed.TypeParams))
	for i, tp := range ed.TypeParams {
		names[i] = tp.Name
	}
	return ed.Name + "[" + strings.Join(names, ", ") + "]"
}

// resolveType rewrites every generic type use inside t (option[int])
// to the name of its instance, creating instances as needed.
func (c *checker) resolveType(t syntax.TypeExpr) syntax.TypeExpr {
	return syntax.MapTypes(t, func(x syntax.TypeExpr) syntax.TypeExpr {
		n, ok := x.(*syntax.TNamed)
		if !ok {
			return x
		}
		if n.Name == "sender" || n.Name == "receiver" || n.Name == "seq" {
			return x // built in: its argument is already resolved
		}
		if syntax.IsDyn(n.Name) {
			c.dynDef(n.Name, n.Pos) // dyn.go
			return x
		}
		if len(n.TypeArgs) == 0 {
			if c.genEnums[n.Name] != nil || c.genRecs[n.Name] != nil {
				errf(n.Pos, "'%s' is generic: give its type arguments, e.g. %s[int]", n.Name, n.Name)
			}
			return x
		}
		key := c.instType(n)
		return &syntax.TNamed{Pos: n.Pos, Name: key, Args: n.Args}
	})
}

// checkTypeArg accepts what a generic type's parameter may stand for:
// int, nat, bool, str, float, an enum, a record or text. An instance
// whose payload or field holds a linear one (a record, a text, a linear
// enum) is linear itself (enumBody, recBody).
func (c *checker) checkTypeArg(t syntax.TypeExpr, of string) {
	switch t := t.(type) {
	case *syntax.TInt:
		if t.Idx == nil {
			return
		}
	case *syntax.TBool:
		if t.Idx == nil {
			return
		}
	case *syntax.TNat, *syntax.TStr, *syntax.TFloat, *syntax.TU64:
		return
	case *syntax.TFn:
		// A function type of any kind: 'fn' values are copied, 'own fn'
		// and 'once fn' ones make the instance linear. Plain, like every
		// type argument (fnTypeArg).
		if _, ok := fnTypeArg(t); !ok {
			throw(fnTypeArgErr(t.Pos, format.TypeString(t)))
		}
		return
	case *syntax.TArr:
		// arr(int): an array of any length, like text. The instance
		// promotes the length to an index; contents are not tracked.
		if t.Len == nil {
			c.arrElemOf(t.Elem)
			return
		}
		throw(diag.Errorf(t.Pos, "a type argument of '%s' is an array written without its length: arr(T)", of).
			Note("the length becomes an index of the instance, so it is known where the value is"))
	case *syntax.TNamed:
		if len(t.Args) == 0 && len(t.TypeArgs) == 0 {
			if _, ok := c.enums.get(t.Name); ok {
				return
			}
			if _, ok := c.recs.get(t.Name); ok || c.declared[t.Name] == "type" || t.Name == "text" {
				return
			}
			if c.declared[t.Name] == "" {
				errf(t.Pos, "unknown type '%s'", t.Name)
			}
		}
	}
	errf(t.TPos(), "a type argument of '%s' is a plain int, nat, bool, str, float, enum, record, text, arr(T) or function type, without indices", of)
}

// instType instantiates a generic enum or record for the (unresolved)
// type arguments in n and returns the instance's name.
func (c *checker) instType(n *syntax.TNamed) string {
	var params []syntax.StaticParam
	ed, isEnum := c.genEnums[n.Name]
	td, isRec := c.genRecs[n.Name]
	switch {
	case isEnum:
		params = ed.TypeParams
	case isRec:
		params = td.TypeParams
	default:
		if c.declared[n.Name] != "" {
			errf(n.Pos, "'%s' is not generic; write it without type arguments", n.Name)
		}
		errf(n.Pos, "unknown type '%s'", n.Name)
	}
	if len(n.TypeArgs) != len(params) {
		errf(n.Pos, "'%s' takes %d type argument(s), got %d", n.Name, len(params), len(n.TypeArgs))
	}
	sub := map[string]syntax.TypeExpr{}
	names := make([]string, len(params))
	args := make([]syntax.TypeExpr, len(params))
	for i, a := range n.TypeArgs {
		a = c.resolveType(a) // inner instances first
		c.checkTypeArg(a, n.Name)
		sub[params[i].Name] = a
		names[i] = syntax.TypeString(a)
		args[i] = a
	}
	c.checkTypeBounds(n.Name, params, args, n.Pos) // traits.go
	key := n.Name + "[" + strings.Join(names, ", ") + "]"
	if isEnum {
		if _, ok := c.enums.get(key); ok {
			return key
		}
		inst := syntax.InstantiateEnum(ed, sub)
		inst.Name = key
		for i := range inst.Variants {
			for j := range inst.Variants[i].Fields {
				f := &inst.Variants[i].Fields[j]
				if self, ok := f.Ty.(*syntax.TNamed); ok && self.Name == ed.Name {
					// list[T] inside list[int] is list[int] itself.
					f.Ty = &syntax.TNamed{Pos: self.Pos, Name: key, Args: self.Args}
					continue
				}
				f.Ty = c.resolveType(f.Ty)
			}
		}
		// Elaborated outside any lock: it only reads the tables. If
		// another goroutine got here first, its copy wins.
		def := c.elabEnumAs(inst, true)
		def.Generic, def.TypeArgs = n.Name, sub
		for i, vd := range ed.Variants {
			for j, f := range vd.Fields {
				if isTypeParam(f.Ty, ed.TypeParams) {
					def.Params, def.ParamEnums = promote(&def.Variants[i].Fields[j], def.Params, def.ParamEnums, &def.Extra)
				}
			}
		}
		// A recursive field (rest: stack[int](m)) was elaborated before
		// the promoted indices existed. The payload index of the node it
		// holds is unconstrained, so it is a hole.
		for _, v := range def.Variants {
			for j := range v.Fields {
				fd := &v.Fields[j]
				if et, ok := fd.Ty.(TyEnum); ok && et.Name == key && len(et.Idx) < len(def.Params) {
					idx := append([]static.Term(nil), et.Idx...)
					for _, p := range def.Params[len(et.Idx):] {
						h := c.freshVar(fd.Name, p.S)
						h.Names = p.Names
						fd.Holes = append(fd.Holes, h)
						idx = append(idx, h)
					}
					fd.Ty = TyEnum{et.Name, idx, et.Lin}
				}
			}
		}
		c.enums.putNew(key, def)
		return key
	}
	if _, ok := c.recs.get(key); ok {
		return key
	}
	inst := syntax.InstantiateType(td, sub)
	inst.Name = key
	for j := range inst.Fields {
		inst.Fields[j].Ty = c.resolveType(inst.Fields[j].Ty)
	}
	def := c.elabTypeAs(inst, true)
	def.Generic, def.TypeArgs = n.Name, sub
	for j, f := range td.Fields {
		if isTypeParam(f.Ty, td.TypeParams) {
			def.Params, def.ParamEnums = promote(&def.Fields[j], def.Params, def.ParamEnums, &def.Extra)
		}
	}
	c.recs.putNew(key, def)
	return key
}

// isTypeParam tells whether t is exactly one of the type parameters.
func isTypeParam(t syntax.TypeExpr, tps []syntax.StaticParam) bool {
	n, ok := t.(*syntax.TNamed)
	if !ok || len(n.TypeArgs) > 0 || len(n.Args) > 0 {
		return false
	}
	for _, tp := range tps {
		if tp.Name == n.Name {
			return true
		}
	}
	return false
}

// promote makes the holes of a field whose declared type is a type
// parameter (Some(value: T) in option[int]) into indices of the
// instance, appended after the declared ones. A value's payload is
// fixed, so an index is as sound as a hole, and it lets the payload's
// index flow: Some(3) is an option[int](Some, 3), and matching it gives
// back an int(3). Constructors solve these indices from the payload; a
// variant without the field leaves them free.
//
// Contents holes are promoted too (a text's bytes, the slots of an enum
// held as T): nothing writes them in place, since a text is immutable
// and an enum's payload is read-only through a borrowed 'match'. (An
// array or record held as T has slots already: enumSlots, recSlots.)
func promote(fd *FieldDef, params []*static.Var, pes []*EnumDef, extra *int) ([]*static.Var, []*EnumDef) {
	for _, h := range fd.Holes {
		params = append(params, h)
		pes = append(pes, nil)
		*extra++
	}
	fd.Holes = nil
	return params, pes
}

// typeArgsOf lists an instance's type arguments in declaration order.
func (c *checker) typeArgsOf(name string) (string, []syntax.TypeExpr) {
	if def, ok := c.enums.get(name); ok && def.Generic != "" {
		out := make([]syntax.TypeExpr, 0, len(def.TypeArgs))
		for _, tp := range c.genEnums[def.Generic].TypeParams {
			out = append(out, def.TypeArgs[tp.Name])
		}
		return def.Generic, out
	}
	if def, ok := c.recs.get(name); ok && def.Generic != "" {
		out := make([]syntax.TypeExpr, 0, len(def.TypeArgs))
		for _, tp := range c.genRecs[def.Generic].TypeParams {
			out = append(out, def.TypeArgs[tp.Name])
		}
		return def.Generic, out
	}
	return "", nil
}

// bindNamed matches a surface type naming a generic type (option[T])
// against an instance name (option[int]) to find type parameters.
func (c *checker) bindNamed(pt *syntax.TNamed, have string, isTP map[string]bool, record func(string, syntax.TypeExpr)) {
	g, args := c.typeArgsOf(have)
	if g != pt.Name || len(args) != len(pt.TypeArgs) {
		return
	}
	for i, a := range pt.TypeArgs {
		switch a := a.(type) {
		case *syntax.TNamed:
			if isTP[a.Name] && len(a.TypeArgs) == 0 {
				record(a.Name, args[i])
			} else if hn, ok := args[i].(*syntax.TNamed); ok && len(a.TypeArgs) > 0 {
				c.bindNamed(a, hn.Name, isTP, record)
			}
		}
	}
}

// typeArgWant is the want key of a known type argument t (nil: none):
// an enum or record instance's name, or a function type's key, so a
// closure given for T = own fn(int) -> int gets that type.
func (c *checker) typeArgWant(t syntax.TypeExpr) string {
	switch t := t.(type) {
	case *syntax.TNamed:
		return t.Name
	case *syntax.TFn:
		return c.fnType(t).key
	}
	return ""
}

// genericVariant builds a variant of a generic enum: Some(5) finds
// T = int from the payload; None needs the expected type (fs.want, from
// an annotation, a parameter, a result type, ...) or None[T = int].
func (fs *fstate) genericVariant(ed *syntax.EnumDecl, name string, pos diag.Pos, args []syntax.Expr, sargs []syntax.StaticArg) (Ty, *VariantDef) {
	want := fs.want
	var vd *syntax.VariantDecl
	for i := range ed.Variants {
		if ed.Variants[i].Name == name {
			vd = &ed.Variants[i]
		}
	}
	isTP := map[string]bool{}
	for _, tp := range ed.TypeParams {
		isTP[tp.Name] = true
	}
	targs := map[string]syntax.TypeExpr{}
	var rest []syntax.StaticArg
	for _, sa := range sargs {
		if isTP[sa.Name] {
			targs[sa.Name] = fs.c.resolveType(fs.c.explicitTypeArg(sa))
		} else {
			rest = append(rest, sa)
		}
	}
	// Expected type first: it fixes every parameter at once.
	if g, wargs := fs.c.typeArgsOf(want); g == ed.Name {
		for i, tp := range ed.TypeParams {
			if _, given := targs[tp.Name]; !given {
				targs[tp.Name] = wargs[i]
			}
		}
	}
	var pre []Ty
	if len(args) == len(vd.Fields) {
		pre = make([]Ty, len(args))
		for i, a := range args {
			// A payload whose type is a parameter: infer it and bind.
			var w string
			if n, ok := vd.Fields[i].Ty.(*syntax.TNamed); ok && n.Name == ed.Name {
				// A recursive field (tail: list[T]) expects this very
				// instance, once its parameters are known.
				var list []syntax.TypeExpr
				for _, tp := range ed.TypeParams {
					if t, ok := targs[tp.Name]; ok {
						list = append(list, t)
					}
				}
				if len(list) == len(ed.TypeParams) {
					w = fs.c.instType(&syntax.TNamed{Pos: pos, Name: ed.Name, TypeArgs: list})
				}
			} else if n, ok := vd.Fields[i].Ty.(*syntax.TNamed); ok && len(n.TypeArgs) == 0 {
				w = n.Name
				if isTP[n.Name] { // T: expected only if T is known already
					w = ""
					w = fs.c.typeArgWant(targs[n.Name])
				}
			}
			pre[i] = fs.inferWant(a, w)
			fs.c.bindTypeArgs(vd.Fields[i].Ty, pre[i], isTP, targs, a.Info().Pos, ed.Name)
		}
	}
	var list []syntax.TypeExpr
	var missing, shown []string
	for _, tp := range ed.TypeParams {
		t, ok := targs[tp.Name]
		if !ok {
			missing = append(missing, tp.Name+" = ...")
			shown = append(shown, tp.Name)
			continue
		}
		list = append(list, t)
		shown = append(shown, syntax.TypeString(t))
	}
	if len(missing) > 0 {
		throw(diag.Errorf(pos, "cannot tell which '%s' this '%s' is", ed.Name, name).
			Note("annotate the binding (let x: %s[%s] = %s) or write %s[%s], giving the missing type(s)", ed.Name, strings.Join(shown, ", "), name, name, strings.Join(missing, ", ")))
	}
	key := fs.c.instType(&syntax.TNamed{Pos: pos, Name: ed.Name, TypeArgs: list})
	def := fs.c.enums.at(key)
	var v *VariantDef
	for _, x := range def.Variants {
		if x.Name == name {
			v = x
		}
	}
	return fs.constructPre(v, pos, args, rest, pre), v
}

// genericRecord finds the type arguments of 'box { v: 5 }' from the
// field values (or the expected type), switches e to the instance and
// returns the inferred field types.
func (fs *fstate) genericRecord(td *syntax.TypeDecl, e *syntax.RecE) map[string]Ty {
	isTP := map[string]bool{}
	for _, tp := range td.TypeParams {
		isTP[tp.Name] = true
	}
	targs := map[string]syntax.TypeExpr{}
	var rest []syntax.StaticArg
	for _, sa := range e.StaticArgs {
		if isTP[sa.Name] {
			targs[sa.Name] = fs.c.resolveType(fs.c.explicitTypeArg(sa))
		} else {
			rest = append(rest, sa)
		}
	}
	e.StaticArgs = rest
	pre := map[string]Ty{}
	for _, fi := range e.Fields {
		for _, f := range td.Fields {
			if f.Name == fi.Name {
				pre[fi.Name] = fs.infer(fi.Val)
				fs.c.bindTypeArgs(f.Ty, pre[fi.Name], isTP, targs, fi.Val.Info().Pos, td.Name)
			}
		}
	}
	var list []syntax.TypeExpr
	for _, tp := range td.TypeParams {
		t, ok := targs[tp.Name]
		if !ok {
			throw(diag.Errorf(e.Pos, "cannot infer type parameter '%s' of '%s' from the fields", tp.Name, td.Name).
				Note("give it explicitly: %s[%s = int] { ... }", td.Name, tp.Name))
		}
		list = append(list, t)
	}
	e.Type = fs.c.instType(&syntax.TNamed{Pos: e.Pos, Name: td.Name, TypeArgs: list})
	return pre
}
