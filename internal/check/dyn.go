package check

import (
	"fmt"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/format"
	"github.com/misha/tygin/internal/syntax"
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
// that Tr is an object-safe trait.
func (c *checker) dynDef(name string, pos diag.Pos) *EnumDef {
	if def, ok := c.enums.get(name); ok {
		return def
	}
	tr, _ := syntax.DynTrait(name)
	if !c.isTrait(tr) {
		switch {
		case syntax.BoundNames[tr]:
			errf(pos, "'dyn %s': '%s' is a built-in bound; 'dyn' takes a trait declared with 'trait %s { ... }'", tr, tr, tr)
		case c.declared[tr] != "" || c.externs[tr] != nil:
			errf(pos, "'dyn %s': '%s' is a type; 'dyn' takes a trait, and packs values of the types that implement it", tr, tr)
		}
		errf(pos, "unknown trait '%s' in 'dyn %s'", tr, tr)
	}
	c.objectSafe(tr, pos)
	def := &EnumDef{
		Decl:   &syntax.EnumDecl{Pos: pos, Name: name, Linear: true},
		Name:   name,
		Linear: true,
		Dyn:    tr,
	}
	def, _ = c.enums.putNew(name, def)
	return def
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
func (c *checker) objectSafe(tr string, pos diag.Pos) {
	for _, t := range c.dynTraits(tr) {
		if as := c.traits[t].decl.Assoc; len(as) > 0 {
			from := ""
			if t != tr {
				from = fmt.Sprintf(" (from supertrait '%s')", t)
			}
			throw(diag.Errorf(pos, "trait '%s' cannot be used as 'dyn %s': its associated type '%s'%s depends on the packed type", tr, tr, as[0].Name, from).
				Note("a 'dyn' value hides its type, so what '%s' is would be unknown (%s); use a generic '[T: %s]' instead", as[0].Name, lineRef(pos, as[0].Pos), tr))
		}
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
				for _, p := range m.Params[1:] {
					if selfIn(p.Ty) {
						why = fmt.Sprintf("takes Self again (parameter '%s')", p.Name)
						break
					}
				}
				if why == "" && m.Ret != nil {
					for _, r := range m.Ret.Tys {
						if selfIn(r) {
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
func (c *checker) dynLayout(tr string, pos diag.Pos) []dynEntry {
	c.dynMu.Lock()
	defer c.dynMu.Unlock()
	if l, ok := c.dynLayouts[tr]; ok {
		return l
	}
	self := &syntax.TNamed{Pos: pos, Name: syntax.DynName(tr)}
	var out []dynEntry
	for _, t := range c.dynTraits(tr) {
		for _, m := range c.traits[t].decl.Methods {
			sig := c.instantiate(c.generics[m.Name], []syntax.TypeExpr{self}, pos, nil)
			if sig.ReqDropped { // objectSafe (selfRequires) rules this out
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
	c.dynLayouts[tr] = out
	return out
}

// dynCall marks a call of the trait method d on a trait object of trait
// tr for the code generator: which table entry it goes through.
func (fs *fstate) dynCall(e *syntax.CallE, d *syntax.FnDecl, tr string) {
	if fs.spawning {
		throw(diag.Errorf(e.Pos, "cannot spawn '%s' on a 'dyn %s' value", e.Name, tr).
			Note("spawn a function of your own that takes the value and calls '%s'", e.Name))
	}
	for i, en := range fs.c.dynLayout(tr, e.Pos) {
		if en.method == d.Name {
			e.Dyn = &syntax.DynCall{Slot: i + 1, Method: en.m}
			return
		}
	}
	errf(e.Pos, "'%s' is not a method of 'dyn %s'", e.Name, tr) // checkBounds rules this out
}

// dynPack checks 'dyn tr(x)': x is moved into a new trait object.
func (fs *fstate) dynPack(e *syntax.CallE, tr string) Ty {
	fs.noGhost(e)
	if fs.erased > 0 {
		errf(e.Pos, "'dyn %s(..)' builds a runtime value; it cannot be used in assertions and specifications", tr)
	}
	name := syntax.DynName(tr)
	fs.c.dynDef(name, e.Pos)
	if len(e.StaticArgs) > 0 || len(e.Args) != 1 {
		errf(e.Pos, "'dyn %s(x)' packs one value: the value whose type implements '%s'", tr, tr)
	}
	arg := e.Args[0]
	t := fs.infer(arg) // moved in
	if hasErr(t) {
		return TyEnum{Name: name, Lin: true}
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
	for _, s := range fs.c.dynTraits(tr) {
		if ok, why := fs.c.satisfiesTrait(te, s); !ok {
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
	layout := fs.c.dynLayout(tr, e.Pos)
	p := &syntax.DynPack{Trait: tr, Key: syntax.TypeString(te), Value: rtOf(t)}
	for _, en := range layout {
		s := fs.c.traitImpl(fs.c.traits[en.trait].methods[en.method], te, e.Pos, fs.sig)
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
