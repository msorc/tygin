package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/syntax"
)

// Trait objects ('dyn Shape').
//
// 'dyn Tr' is a value of some type with an impl of the trait Tr, packed
// with 'dyn Tr(x)'. Which type is not known statically: the value is an
// existential, like a type parameter's archetype inside a bounded
// generic (bounds.go), so the checker treats it the same way: an enum
// named "dyn Tr" with no variants and no indices (EnumDef.Dyn), linear
// whatever it holds (it owns a heap box and is freed with 'free', which
// runs the packed type's own drop), with no '==', order, print, match
// or copy. A call of one of the trait's methods on it ('area(d)', Self
// = dyn Tr) instantiates the method's template, which has no body and
// the trait's contract, exactly as a call on an archetype does; that
// instance is never compiled. The code generator calls the method
// through the object's table (CallE.Dyn).
//
// Sound because every impl refines the trait's contract (implFits): it
// requires at most the trait's 'requires' and ensures at least its
// 'ensures', for every value of its type. Packing checks that the type
// has an impl of Tr and of each supertrait, and records the C names of
// the impl functions the table holds (CallE.DynPack).
//
// A trait is object safe when every method (its supertraits' too) takes
// Self as its first parameter, by value or '&', and nowhere else: then
// the table entry gets the box and the rest of the arguments, whatever
// the packed type is.

// dynTrait tells whether a resolved type is a trait object, and its
// trait.
func dynTrait(t syntax.TypeExpr) (string, bool) {
	if n, ok := t.(*syntax.TNamed); ok && len(n.TypeArgs) == 0 {
		return syntax.DynTrait(n.Name)
	}
	return "", false
}

// dynOf tells whether a value's type is a trait object, and its trait.
func dynOf(t Ty) (string, bool) {
	if e, ok := t.(TyEnum); ok {
		return syntax.DynTrait(e.Name)
	}
	return "", false
}

// dynDef registers (once) the type 'dyn Tr' named name, after checking
// that Tr is an object-safe trait once fixed fixes its associated types
// ('dyn Iter[Item = int]', named so: see dynType).
func (c *checker) dynDef(name string, pos diag.Pos, fixed map[string]syntax.TypeExpr) *EnumDef {
	if def, ok := c.enums.get(name); ok {
		return def
	}
	tr, _ := syntax.DynTrait(name)
	c.dynKnown(tr, pos)
	c.objectSafe(tr, fixed, pos)
	def := &EnumDef{
		Decl:     &syntax.EnumDecl{Pos: pos, Name: name, Linear: true},
		Name:     name,
		Linear:   true,
		Dyn:      tr,
		DynFixed: fixed,
	}
	def, _ = c.enums.putNew(name, def)
	return def
}

// dynKnown rejects 'dyn Tr' when Tr is not a trait.
func (c *checker) dynKnown(tr string, pos diag.Pos) {
	if c.isTrait(tr) {
		return
	}
	switch {
	case syntax.BoundNames[tr]:
		errf(pos, "'dyn %s': '%s' is a built-in bound; 'dyn' takes a trait declared with 'trait %s { ... }'", tr, tr, tr)
	case c.declared[tr] != "" || c.externs[tr] != nil:
		errf(pos, "'dyn %s': '%s' is a type; 'dyn' takes a trait, and packs values of the types that implement it", tr, tr)
	}
	errf(pos, "unknown trait '%s' in 'dyn %s'", tr, tr)
}

// dynAssoc is an associated type of a trait object's trait or of one
// of its supertraits.
type dynAssoc struct {
	trait string
	decl  *syntax.AssocDecl
}

// dynAssocs are the associated types of tr and its supertraits, in
// order: the ones 'dyn tr' must fix.
func (c *checker) dynAssocs(tr string) []dynAssoc {
	var out []dynAssoc
	for _, t := range c.dynTraits(tr) {
		for _, ad := range c.traits[t].decl.Assoc {
			out = append(out, dynAssoc{t, ad})
		}
	}
	return out
}

// dynFixedName is the type name of the trait objects of tr that fix
// the associated types fixed: 'dyn Iter[Item = int]', in declaration
// order, so that one type has one name.
func (c *checker) dynFixedName(tr string, fixed map[string]syntax.TypeExpr) string {
	var parts []string
	for _, a := range c.dynAssocs(tr) {
		if t, ok := fixed[a.decl.Name]; ok {
			parts = append(parts, a.decl.Name+" = "+syntax.TypeString(t))
		}
	}
	if len(parts) == 0 {
		return syntax.DynName(tr)
	}
	return syntax.DynName(tr + "[" + strings.Join(parts, ", ") + "]")
}

// dynType registers the trait object type n as written ('dyn Iter[Item
// = int]', its type arguments resolved) and returns its name.
func (c *checker) dynType(n *syntax.TNamed) string {
	if len(n.ArgNames) == 0 {
		c.dynDef(n.Name, n.Pos, nil)
		return n.Name
	}
	tr, _ := syntax.DynTrait(n.Name)
	c.dynKnown(tr, n.Pos)
	assocs := c.dynAssocs(tr)
	fixed := map[string]syntax.TypeExpr{}
	for i, name := range n.ArgNames {
		pos := n.TypeArgs[i].TPos()
		c.dynAssocName(tr, name, assocs, pos)
		if fixed[name] != nil {
			errf(pos, "'%s' is fixed twice in 'dyn %s[...]'", name, tr)
		}
		fixed[name] = c.dynAssocArg(syntax.StaticArg{Name: name, Ty: n.TypeArgs[i], Pos: pos})
	}
	name := c.dynFixedName(tr, fixed)
	c.dynDef(name, n.Pos, fixed)
	return name
}

// dynAssocName rejects fixing name in 'dyn tr[...]' when neither tr
// nor a supertrait declares it.
func (c *checker) dynAssocName(tr, name string, assocs []dynAssoc, pos diag.Pos) {
	for _, a := range assocs {
		if a.decl.Name == name {
			return
		}
	}
	var names []string
	for _, a := range assocs {
		names = append(names, "'"+a.decl.Name+"'")
	}
	has := "none"
	if len(names) > 0 {
		has = strings.Join(names, ", ")
	}
	throw(diag.Errorf(pos, "trait '%s' has no associated type '%s', so 'dyn %s' cannot fix it", tr, name, tr).
		Note("'dyn %s[...]' fixes the associated types of '%s' and its supertraits: %s", tr, tr, has))
}

// dynAssocArg reads the type an associated type is fixed to, as a type
// argument (no indices).
func (c *checker) dynAssocArg(sa syntax.StaticArg) syntax.TypeExpr {
	defer func() {
		if r := recover(); r != nil {
			if fl, ok := r.(fail); ok && strings.HasPrefix(fl.err.Msg, "a type argument is") {
				fl.err.Note("'%s' of a trait object is fixed like a type argument, to a plain type without indices", sa.Name)
			}
			panic(r)
		}
	}()
	return c.explicitTypeArg(sa)
}

// selfIn tells whether t mentions Self.
func selfIn(t syntax.TypeExpr) bool {
	found := false
	syntax.MapTypes(t, func(x syntax.TypeExpr) syntax.TypeExpr {
		if n, ok := x.(*syntax.TNamed); ok && n.Name == selfParam {
			found = true
		}
		return x
	})
	return found
}

// objectSafe rejects 'dyn Tr' when a method of Tr or of a supertrait
// cannot be called through a table.
func (c *checker) objectSafe(tr string, fixed map[string]syntax.TypeExpr, pos diag.Pos) {
	seen := map[string]string{}
	for _, a := range c.dynAssocs(tr) {
		if prev, ok := seen[a.decl.Name]; ok {
			throw(diag.Errorf(pos, "trait '%s' cannot be used as 'dyn %s': traits '%s' and '%s' both declare the associated type '%s'", tr, tr, prev, a.trait, a.decl.Name).
				Note("'dyn %s[%s = ...]' could not say which one it fixes; use a generic '[T: %s]' instead", tr, a.decl.Name, tr))
		}
		seen[a.decl.Name] = a.trait
		if _, ok := fixed[a.decl.Name]; ok {
			continue
		}
		from := ""
		if a.trait != tr {
			from = fmt.Sprintf(" (from supertrait '%s')", a.trait)
		}
		throw(diag.Errorf(pos, "trait '%s' cannot be used as 'dyn %s': its associated type '%s'%s depends on the packed type", tr, tr, a.decl.Name, from).
			Note("a 'dyn' value hides its type, so it must say what '%s' is (%s): 'dyn %s'", a.decl.Name, lineRef(pos, a.decl.Pos), c.dynExample(tr, fixed)).
			Note("or use a generic '[T: %s]' instead", tr))
	}
	for _, t := range c.dynTraits(tr) {
		for _, m := range c.traits[t].decl.Methods {
			why := ""
			switch {
			case len(m.TypeParams) > 0:
				why = "has type parameters"
			case !mentionsSelf(m):
				from := ""
				if t != tr {
					from = fmt.Sprintf(" of supertrait '%s'", t)
				}
				throw(diag.Errorf(pos, "trait '%s' cannot be used as 'dyn %s': method '%s'%s takes no Self value", tr, tr, bareMethod(m.Name), from).
					Note("a 'dyn' value calls each method through a table, given the packed value; a method without one is called on a type ('%s[Self = int](...)'), never through an object (%s)", m.Name, lineRef(pos, m.Pos)))
			case len(m.Params) == 0 || !isSelfParam(m.Params[0].Ty):
				why = "does not take Self as its first parameter ('s: &Self' or 's: Self')"
			default:
				// Self.Item is fixed by the type: it may appear.
				for _, p := range m.Params[1:] {
					if selfOutsideProj(p.Ty) {
						why = fmt.Sprintf("takes Self again (parameter '%s')", p.Name)
						break
					}
				}
				if why == "" && m.Ret != nil {
					for _, r := range m.Ret.Tys {
						if selfOutsideProj(r) {
							why = "returns Self"
							break
						}
					}
				}
			}
			if why == "" {
				if r := selfRequires(m); r != nil {
					from := ""
					if t != tr {
						from = fmt.Sprintf(" of supertrait '%s'", t)
					}
					throw(diag.Errorf(pos, "trait '%s' cannot be used as 'dyn %s': method '%s'%s requires something of its Self value: %s", tr, tr, bareMethod(m.Name), from, format.ExprString(r)).
						Note("a call through 'dyn' knows only the trait's contract, where a clause about a Self value means nothing (the packed type is unknown), so it could not check this one (%s)", lineRef(pos, m.Pos)).
						Note("state it about the other parameters, or move the check into the impls (a result that says whether it worked)"))
				}
				continue
			}
			from := ""
			if t != tr {
				from = fmt.Sprintf(" of supertrait '%s'", t)
			}
			throw(diag.Errorf(pos, "trait '%s' cannot be used as 'dyn %s': method '%s'%s %s", tr, tr, bareMethod(m.Name), from, why).
				Note("a 'dyn' value calls each method through a table, given the packed value as the first argument; the other parameters and the result cannot depend on the packed type (%s)", lineRef(pos, m.Pos)))
		}
	}
}

// dynExample spells 'dyn tr' with every associated type fixed, for a
// note: the ones fixed already as they are, the others '...'.
func (c *checker) dynExample(tr string, fixed map[string]syntax.TypeExpr) string {
	var parts []string
	for _, a := range c.dynAssocs(tr) {
		t := "..."
		if f, ok := fixed[a.decl.Name]; ok {
			t = archDisplay(syntax.TypeString(f))
		}
		parts = append(parts, a.decl.Name+" = "+t)
	}
	return tr + "[" + strings.Join(parts, ", ") + "]"
}

// selfRequires is the first conjunct of an object-safe method's
// 'requires' that names its Self parameter (nil: none). At Self = dyn
// Tr such a clause cannot be stated, so the instance a dyn call uses
// would drop it (opaque.go) and the call would not check it, while the
// impl the table runs relies on it: a trait with one is not object
// safe.
func selfRequires(m *syntax.FnDecl) syntax.Expr {
	if len(m.Params) == 0 {
		return nil
	}
	self := m.Params[0].Name
	for _, r := range m.Requires {
		for _, c := range conjuncts(r) {
			found := false
			syntax.Walk(c, func(x syntax.Expr) {
				if v, ok := x.(*syntax.VarE); ok && v.Name == self {
					found = true
				}
			})
			if found {
				return c
			}
		}
	}
	return nil
}

// isSelfParam tells whether a parameter type is Self or &Self.
func isSelfParam(t syntax.TypeExpr) bool {
	if r, ok := t.(*syntax.TRef); ok {
		t = r.Inner
	}
	n, ok := t.(*syntax.TNamed)
	return ok && n.Name == selfParam && len(n.Args) == 0 && len(n.TypeArgs) == 0
}

// dynTraits are the traits whose methods 'dyn tr' has: tr and its
// supertraits (built-in bounds are not traits: a dyn value has none).
func (c *checker) dynTraits(tr string) []string {
	var out []string
	for _, t := range c.boundClosure([]string{tr}) {
		if c.isTrait(t) {
			out = append(out, t)
		}
	}
	return out
}

// dynEntry is one method of a trait object's table.
type dynEntry struct {
	trait, method string // the method's (qualified) name
	m             syntax.DynMethod
}

// dynLayout is the method table of 'dyn tr', in a fixed order: the
// methods of tr and then of each supertrait, in declaration order. Each
// method is instantiated at Self = dyn tr (the trait's contract, never
// compiled), which also gives the C types of its other parameters.
func (c *checker) dynLayout(name string, pos diag.Pos) []dynEntry {
	c.dynMu.Lock()
	defer c.dynMu.Unlock()
	if l, ok := c.dynLayouts[name]; ok {
		return l
	}
	tr, _ := syntax.DynTrait(name)
	self := &syntax.TNamed{Pos: pos, Name: name}
	var out []dynEntry
	for _, t := range c.dynTraits(tr) {
		for _, m := range c.traits[t].decl.Methods {
			sig := c.instantiate(c.generics[m.Name], []syntax.TypeExpr{self}, pos, nil)
			if len(sig.ReqDropped) > 0 { // objectSafe (selfRequires) rules this out
				errf(pos, "'dyn %s' cannot check the 'requires' of '%s' through its table", tr, bareMethod(m.Name))
			}
			e := dynEntry{trait: t, method: m.Name, m: syntax.DynMethod{Name: m.Name, Ret: rtOf(sig.RetTy), Consume: !sig.Params[0].Borrow}}
			for _, p := range sig.Params[1:] {
				rt := rtOf(p.Ty)
				if p.Borrow {
					rt = syntax.RefRT(rt)
				}
				e.m.Params = append(e.m.Params, rt)
			}
			out = append(out, e)
		}
	}
	c.dynLayouts[name] = out
	return out
}

// dynCall marks a call of the trait method d on a trait object of trait
// tr for the code generator: which table entry it goes through.
func (fs *fstate) dynCall(e *syntax.CallE, d *syntax.FnDecl, name string) {
	tr, _ := syntax.DynTrait(name)
	if fs.spawning {
		throw(diag.Errorf(e.Pos, "cannot spawn '%s' on a 'dyn %s' value", e.Name, tr).
			Note("spawn a function of your own that takes the value and calls '%s'", e.Name))
	}
	for i, en := range fs.c.dynLayout(name, e.Pos) {
		if en.method == d.Name {
			e.Dyn = &syntax.DynCall{Slot: i + 1, Method: en.m}
			return
		}
	}
	errf(e.Pos, "'%s' is not a method of 'dyn %s'", e.Name, tr) // checkBounds rules this out
}

// dynPack checks 'dyn tr(x)': x is moved into a new trait object. The
// associated types of tr come from the impl of x's type: 'dyn Iter(c)'
// is a 'dyn Iter[Item = int]' when that impl binds Item to int. Ones
// written ('dyn Iter[Item = int](c)') or expected (a 'dyn Iter[Item =
// int]' parameter) must be the impl's.
func (fs *fstate) dynPack(e *syntax.CallE, tr string) Ty {
	fs.noGhost(e)
	if fs.erased > 0 {
		errf(e.Pos, "'dyn %s(..)' builds a runtime value; it cannot be used in assertions and specifications", tr)
	}
	c := fs.c
	c.dynKnown(tr, e.Pos)
	assocs := c.dynAssocs(tr)
	all := map[string]syntax.TypeExpr{}
	for _, a := range assocs {
		all[a.decl.Name] = nil
	}
	c.objectSafe(tr, all, e.Pos) // the associated types are fixed below
	written := map[string]syntax.TypeExpr{}
	for _, sa := range e.StaticArgs {
		if len(assocs) == 0 {
			break
		}
		c.dynAssocName(tr, sa.Name, assocs, sa.Pos)
		if _, ok := written[sa.Name]; ok {
			errf(sa.Pos, "'%s' is fixed twice in 'dyn %s[...]'", sa.Name, tr)
		}
		written[sa.Name] = c.dynAssocArg(sa)
	}
	if len(assocs) == 0 && len(e.StaticArgs) > 0 || len(e.Args) != 1 {
		errf(e.Pos, "'dyn %s(x)' packs one value: the value whose type implements '%s'", tr, tr)
	}
	var expected map[string]syntax.TypeExpr
	if et, ok := syntax.DynTrait(fs.want); ok && et == tr {
		if def, ok := c.enums.get(fs.want); ok {
			expected = def.DynFixed
		}
	}
	arg := e.Args[0]
	t := fs.infer(arg) // moved in
	if hasErr(t) {
		return TyErr{}
	}
	if inner, ok := dynOf(t); ok {
		throw(diag.Errorf(arg.Info().Pos, "this is already a 'dyn %s' value; 'dyn %s(..)' packs a value of a type that implements '%s'", inner, tr, tr).
			Note("a trait object is not packed again; pass it as it is"))
	}
	te, ok := typeArg(t)
	if !ok {
		throw(diag.Errorf(arg.Info().Pos, "cannot pack %s into 'dyn %s'", shape(t), tr).
			Note("a trait object holds a value of a type with an impl: int, bool, str, float, unit, an enum, a record or text"))
	}
	for _, s := range c.dynTraits(tr) {
		if ok, why := c.satisfiesTrait(te, s); !ok {
			err := diag.Errorf(arg.Info().Pos, "type '%s' does not implement trait '%s', so it cannot be packed into 'dyn %s'", archDisplay(syntax.TypeString(te)), s, tr)
			if s != tr {
				err = err.Note("'%s' is a supertrait of '%s': 'dyn %s' has its methods too", s, tr, tr)
			}
			if why != "" {
				err = err.Note("%s", why)
			}
			throw(err)
		}
	}
	var fixed map[string]syntax.TypeExpr
	if len(assocs) > 0 {
		fixed = map[string]syntax.TypeExpr{}
		for _, a := range assocs {
			n := a.decl.Name
			b := c.project(&syntax.TProj{Pos: e.Pos, Base: te, Trait: a.trait, Name: n}, 0)
			want, from := written[n], "written"
			if want == nil {
				want, from = expected[n], "expected"
			}
			if want != nil && !sameTypeArg(want, b) {
				pos := e.Pos
				for _, sa := range e.StaticArgs {
					if sa.Name == n {
						pos = sa.Pos
					}
				}
				ty := archDisplay(syntax.TypeString(te))
				throw(diag.Errorf(pos, "cannot pack '%s' into 'dyn %s' with '%s = %s': its impl of '%s' has 'type %s = %s'", ty, c.dynExample(tr, mergeFixed(fixed, written, expected)), n, archDisplay(syntax.TypeString(want)), a.trait, n, archDisplay(syntax.TypeString(b))).
					Note("a trait object's associated types are its packed type's (%s here); '%s' packs into 'dyn %s[%s = %s]'", from, ty, tr, n, archDisplay(syntax.TypeString(b))))
			}
			fixed[n] = b
		}
	}
	name := c.dynFixedName(tr, fixed)
	c.dynDef(name, e.Pos, fixed)
	layout := c.dynLayout(name, e.Pos)
	p := &syntax.DynPack{Trait: tr, Key: syntax.TypeString(te), Value: rtOf(t)}
	for _, en := range layout {
		s := c.traitImpl(c.traits[en.trait].methods[en.method], te, e.Pos, fs.sig)
		cname := ""
		if s != nil {
			cname = s.Decl.CName
		} else if !isArch(p.Key) {
			errf(arg.Info().Pos, "no impl of '%s' for '%s'", en.method, archDisplay(p.Key)) // satisfiesTrait rules this out
		}
		p.Fns = append(p.Fns, cname)
		p.Methods = append(p.Methods, en.m)
	}
	e.DynPack = p
	return TyEnum{Name: name, Lin: true}
}

// mergeFixed is the associated types known so far, for a message.
func mergeFixed(ms ...map[string]syntax.TypeExpr) map[string]syntax.TypeExpr {
	out := map[string]syntax.TypeExpr{}
	for i := len(ms) - 1; i >= 0; i-- {
		for k, v := range ms[i] {
			if v != nil {
				out[k] = v
			}
		}
	}
	return out
}

// sameTypeArg tells whether two resolved type arguments are the same
// type (nat and int are one type argument).
func sameTypeArg(a, b syntax.TypeExpr) bool {
	return implKey(a) == implKey(b)
}

// dynWhy says why a trait object lacks a built-in bound.
func dynWhy(def *EnumDef) string {
	return fmt.Sprintf("'%s' is linear (it owns the value it packs) and has only the methods of '%s'; it has none of Copy, Eq, Ord and Show",
		def.Name, def.Dyn)
}

// dynImplType rejects an impl, for a trait object, of a trait whose
// methods the object already has.
func (c *checker) dynImplType(trait string, t syntax.TypeExpr) {
	tr, ok := dynTrait(t)
	if !ok {
		return
	}
	for _, s := range c.dynTraits(tr) {
		if s == trait {
			errf(t.TPos(), "'dyn %s' has the methods of '%s' already: each call goes to the impl of the packed value's type", tr, trait)
		}
	}
}

// dynMatchErr is the error for a 'match' on a trait object.
func dynMatchErr(pos diag.Pos, tr string) {
	throw(diag.Errorf(pos, "'match' cannot take apart a 'dyn %s' value; it may hold any type that implements '%s'", tr, tr).
		Note("call its methods, or give trait '%s' a method that tells what you need", tr))
}
