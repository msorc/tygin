package check

import (
	"fmt"
	"hash/fnv"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// User-defined bounds ('trait Hash { fn hash(x: &Self) -> int }').
//
// Each method of a trait becomes a generic function template with one
// type parameter, 'Self', bounded by the trait: 'hash[Self: Hash](x:
// &Self) -> int', with no body. A call 'hash(p)' goes through the usual
// generic call (type-argument inference, then checkBounds, where a
// trait bound holds for a type with an 'impl Hash for T'), and then,
// instead of instantiating the template, calls the impl's method for
// that type: dispatch is static, by monomorphization. Inside a bounded
// generic's own check, Self is the archetype 'T@f' and the template is
// instantiated as a body-less function whose contract is the trait's,
// so the generic is verified against the trait alone.
//
// An impl method 'fn hash(x: &point) -> int' is an ordinary function,
// renamed 'hash[point]'. Its contract must refine the trait's at that
// type (refinesSig, shared with function values): it may require less
// and must ensure at least as much. So whatever a bounded generic proved
// from the trait's contract holds for every impl; concrete instances
// are checked again with the impls' own (stronger) contracts.
//
// A trait method with a body is a default: an impl that does not give
// the method gets a copy of the body with Self replaced (addDefaults),
// an ordinary impl method. The body is also checked once on its own
// (checkDefaults), with Self an archetype bounded by the trait, so it is
// verified against the trait's contract alone; the copies' errors at the
// same places are not repeated.
//
// A supertrait ('trait Ord2: Eq2') is a bound every impl's type must
// also have (checked at the impl), so a bound 'T: Ord2' gives T the
// supertrait too (boundClosure: archetypes get every implied bound).
//
// Generic impls ('impl[T: Hash] Hash for option[T]') are in genimpl.go.

// traitDef is a trait: its declaration and method templates by name.
type traitDef struct {
	decl     *syntax.TraitDecl
	methods  map[string]*syntax.FnDecl // templates, by (qualified) name
	defaults map[string]*syntax.FnDecl // the methods with a body
	names    map[string]string         // method names as an impl writes them -> as methods has them
}

// implDef is 'impl Tr for T': its methods, by the trait's method names.
type implDef struct {
	trait string
	key   string // the type, as a type argument spells it
	ty    syntax.TypeExpr
	pos   diag.Pos
	fns   map[string]*syntax.FnDecl
}

// selfParam is the type parameter of a trait method template.
const selfParam = "Self"

// isTrait tells whether a bound names a trait.
func (c *checker) isTrait(name string) bool { return c.traits[name] != nil }

// registerTraits checks the trait declarations, makes their method
// templates, and turns '[T: Hash]' (parsed as an index of sort Hash)
// into a bounded type parameter. It runs before any type is elaborated.
func (c *checker) registerTraits(prog *syntax.Program, guard func(func())) {
	for _, td := range prog.Traits {
		guard(func() {
			switch {
			case syntax.BoundNames[td.Name]:
				errf(td.Pos, "'%s' is a built-in bound; pick another name for the trait", td.Name)
			case td.Name == selfParam:
				errf(td.Pos, "'Self' names the implementing type inside traits and impls; pick another name")
			case c.declared[td.Name] != "":
				errf(td.Pos, "'%s' is already a type; a trait needs a name of its own", td.Name)
			case c.traits[td.Name] != nil:
				throw(diag.Errorf(td.Pos, "trait '%s' is defined twice", td.Name).
					Note("first definition at %s", lineRef(td.Pos, c.traits[td.Name].decl.Pos)))
			}
			def := &traitDef{decl: td, methods: map[string]*syntax.FnDecl{}, defaults: map[string]*syntax.FnDecl{}, names: map[string]string{}}
			c.traits[td.Name] = def
			for _, d := range td.Methods {
				if def.methods[d.Name] != nil {
					errf(d.Pos, "trait '%s' declares '%s' twice", td.Name, bareMethod(d.Name))
				}
				if len(d.Decreases) > 0 && d.Body == nil {
					errf(d.Pos, "a trait method without a body has no 'decreases'; each impl gives its own")
				}
				if !selfInParams(d) && !selfInResult(d) {
					throw(diag.Errorf(d.Pos, "trait method '%s' never mentions Self; make it a function", bareMethod(d.Name)).
						Note("a trait method is about the implementing type: it takes a 'Self' value ('x: &Self') or makes one ('-> Self', 'fn zero() -> Self'), and each impl gives its own"))
				}
				t := *d
				t.TypeParams = []syntax.StaticParam{{Name: selfParam, Sort: "type", Pos: d.Pos, Bounds: []string{td.Name}}}
				t.Body, t.Decreases = nil, nil // the template is the contract
				def.methods[d.Name] = &t
				def.names[bareMethod(d.Name)] = d.Name
				if d.Body != nil {
					def.defaults[d.Name] = d
				}
				c.methodOf[d.Name] = td.Name
			}
		})
	}
	c.checkSupers(prog, guard)
	// '[T: Hash]' in a function's brackets is a bound, not an index sort.
	for _, d := range prog.Decls {
		var rest []syntax.StaticParam
		for _, sp := range d.StaticParams {
			if c.isTrait(sp.Sort) {
				sp.Bounds, sp.Sort = []string{sp.Sort}, "type"
				d.TypeParams = append(d.TypeParams, sp)
				continue
			}
			rest = append(rest, sp)
		}
		d.StaticParams = rest
	}
	known := func(sps []syntax.StaticParam) {
		for _, sp := range sps {
			for _, b := range sp.Bounds {
				if syntax.BoundNames[b] || c.isTrait(b) {
					continue
				}
				if c.declared[b] != "" {
					errf(sp.Pos, "'%s' is a type, not a bound; the bounds are Eq, Ord, Copy, Show and traits", b)
				}
				errf(sp.Pos, "unknown bound '%s'; the bounds are Eq, Ord, Copy, Show and traits ('trait %s { ... }')", b, b)
			}
		}
	}
	for _, d := range prog.Decls {
		guard(func() { known(d.TypeParams) })
		guard(func() { known(d.ImplParams) })
	}
	for _, ed := range prog.Enums {
		guard(func() { known(ed.TypeParams) })
	}
	for _, td := range prog.Types {
		guard(func() { known(td.TypeParams) })
	}
}

// selfInParams tells whether a parameter type of d mentions Self, also
// as the base of an associated type.
func selfInParams(d *syntax.FnDecl) bool {
	for _, p := range d.Params {
		if selfIn(p.Ty) {
			return true
		}
	}
	return false
}

// selfInResult tells whether a result type of d mentions Self.
func selfInResult(d *syntax.FnDecl) bool {
	if d.Ret != nil {
		for _, t := range d.Ret.Tys {
			if selfIn(t) {
				return true
			}
		}
	}
	return false
}

// mentionsSelf tells whether a parameter type of d mentions Self. A
// trait method without one is static ('fn zero() -> Self'): a call
// finds Self from 'zero[Self = T]()' or from the type it is expected to
// have, never from an argument.
// A parameter of type 'Self.Item' does not count: it does not tell
// which type Self is.
func mentionsSelf(d *syntax.FnDecl) bool {
	for _, p := range d.Params {
		if selfOutsideProj(p.Ty) {
			return true
		}
	}
	return false
}

// selfOutsideProj tells whether t mentions Self other than as the base
// of an associated type.
func selfOutsideProj(t syntax.TypeExpr) bool {
	switch t := t.(type) {
	case *syntax.TProj:
		return false
	case *syntax.TNamed:
		if t.Name == selfParam {
			return true
		}
		for _, a := range t.TypeArgs {
			if selfOutsideProj(a) {
				return true
			}
		}
	case *syntax.TRef:
		return selfOutsideProj(t.Inner)
	case *syntax.TArr:
		return selfOutsideProj(t.Elem)
	case *syntax.TTuple:
		for _, e := range t.Elems {
			if selfOutsideProj(e) {
				return true
			}
		}
	case *syntax.TFn:
		for _, p := range t.Params {
			if selfOutsideProj(p.Ty) {
				return true
			}
		}
		if t.Ret != nil {
			for _, r := range t.Ret.Tys {
				if selfOutsideProj(r) {
					return true
				}
			}
		}
	}
	return false
}

// registerTraitMethods registers the method templates as generic
// functions (before user functions, so a clash names the method).
func (c *checker) registerTraitMethods(guard func(func())) {
	names := make([]string, 0, len(c.methodOf))
	for n := range c.methodOf {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		t := c.traits[c.methodOf[n]].methods[n]
		guard(func() {
			if builtins[n] {
				errf(t.Pos, "'%s' is a built-in and cannot be a trait method", n)
			}
			c.generics[n] = &generic{t, -1}
		})
	}
}

// qualifiedMethod is the trait's name for an impl's method: an impl of
// the qualified trait 'm.Hash' writes 'fn hash', the trait's 'm.hash';
// of a trait 'A' whose 'size' other owners share, 'A.size'.
func (c *checker) qualifiedMethod(trait, name string) string {
	if def := c.traits[trait]; def != nil {
		if full := def.names[bareMethod(name)]; full != "" {
			return full
		}
	}
	if i := strings.LastIndexByte(trait, '.'); i >= 0 && !strings.Contains(name, ".") {
		return trait[:i+1] + name
	}
	return name
}

// implType checks and resolves the type of 'impl Tr for T'.
func (c *checker) implType(t syntax.TypeExpr) syntax.TypeExpr {
	switch x := t.(type) {
	case *syntax.TNat:
		errf(x.Pos, "write 'impl ... for int': %s is int, and one impl serves both", x.Name())
	case *syntax.TRef, *syntax.TArr, *syntax.TTuple, *syntax.TFn:
		errf(t.TPos(), "a trait is implemented for int, bool, str, float, unit, an enum or a record (or an instance like option[int]), not for %s", syntax.TypeString(t))
	case *syntax.TNamed:
		if x.Name == selfParam {
			errf(x.Pos, "'impl ... for Self': name the type")
		}
		if c.traits[x.Name] != nil {
			errf(x.Pos, "'%s' is a trait; an impl is for a type", x.Name)
		}
		if len(x.Args) > 0 {
			errf(x.Pos, "an impl is for a type without indices: write 'impl ... for %s'", x.Name)
		}
	}
	return c.explicitTypeArg(syntax.StaticArg{Ty: syntax.CloneType(t), Pos: t.TPos()})
}

// registerImpls checks every 'impl Tr for T' and renames its methods
// 'm[T]'. It runs after types are elaborated, before signatures.
// Methods an impl leaves out get the trait's default bodies first
// (addDefaults), and the methods of a generic impl become templates
// (genimpl.go).
func (c *checker) registerImpls(prog *syntax.Program, guard func(func())) {
	synth := c.addDefaults(prog)
	byPos := map[diag.Pos]*implDef{} // one impl block per position of its type
	genByPos := map[diag.Pos]*genImpl{}
	for i, d := range prog.Decls {
		if d.For == nil {
			continue
		}
		guard(func() {
			def := c.traits[d.Trait]
			if def == nil {
				switch {
				case syntax.BoundNames[d.Trait]:
					errf(d.For.TPos(), "'%s' is a built-in bound; types have it or not, and impls cannot add it", d.Trait)
				case c.declared[d.Trait] != "":
					errf(d.For.TPos(), "'%s' is a type, not a trait; write 'impl %s { ... }' for its functions", d.Trait, d.Trait)
				}
				errf(d.For.TPos(), "unknown trait '%s'", d.Trait)
			}
			if d.Kind != syntax.KFn || d.Extern {
				errf(d.Pos, "an impl of trait '%s' holds functions ('fn'), the trait's methods", d.Trait)
			}
			if len(d.TypeParams) > 0 {
				errf(d.Pos, "an impl method cannot have type parameters: the impl is for one type")
			}
			full := c.qualifiedMethod(d.Trait, d.Name)
			if def.methods[full] == nil {
				throw(diag.Errorf(d.Pos, "'%s' is not a method of trait '%s'", d.Name, d.Trait).
					Note("trait '%s' declares %s", d.Trait, methodList(def)))
			}
			if len(d.ImplParams) > 0 {
				c.registerGenImpl(prog, i, d, full, synth[d], genByPos) // genimpl.go
				return
			}
			ty := c.implType(d.For)
			c.dynImplType(d.Trait, ty) // dyn.go
			key := syntax.TypeString(ty)
			im := byPos[d.For.TPos()]
			if im == nil {
				if prev := c.impls[d.Trait][key]; prev != nil {
					throw(diag.Errorf(d.For.TPos(), "trait '%s' is implemented twice for '%s'", d.Trait, archDisplay(key)).
						Note("the first impl is at %s; a type has at most one impl of a trait", lineRef(d.For.TPos(), prev.pos)))
				}
				im = &implDef{trait: d.Trait, key: key, ty: ty, pos: d.For.TPos(), fns: map[string]*syntax.FnDecl{}}
				byPos[d.For.TPos()] = im
				if c.impls[d.Trait] == nil {
					c.impls[d.Trait] = map[string]*implDef{}
				}
				c.impls[d.Trait][key] = im
			}
			if prev := im.fns[full]; prev != nil {
				throw(diag.Errorf(d.Pos, "'%s' is defined twice in this impl", d.Name).
					Note("first definition at %s", lineRef(d.Pos, prev.Pos)))
			}
			nd := d
			if mentionsSelfAnywhere(d) {
				nd = c.inst(d, map[string]syntax.TypeExpr{selfParam: ty})
				nd.TypeParams = d.TypeParams
			}
			nd.Name = full + "[" + key + "]"
			h := fnv.New32a()
			h.Write([]byte(nd.Name))
			nd.CName = fmt.Sprintf("tm_%s_%08x", full, h.Sum32())
			if _, isRec := c.recs.get(key); !isRec {
				nd.Owner = "" // only a record's impl may construct it
			}
			prog.Decls[i] = nd
			im.fns[full] = nd
			c.implFor[nd.Name] = ty
			if synth[d] {
				c.defaultCopies[nd.Name] = d.Trait
				// Checked like an instance of the trait's method at this
				// type: a clause about Self values that the type does not
				// track is dropped here, as at the archetype (opaque.go).
				nd.InstPos = d.For.TPos()
			}
		})
	}
	// An impl with associated types and no methods (assoc.go).
	for _, tr := range c.traitNames() {
		for _, b := range c.assocImpls[tr] {
			if byPos[b.pos] != nil || genByPos[b.pos] != nil {
				continue
			}
			guard(func() {
				if len(b.params) > 0 {
					c.genImplBlock(tr, b.pattern, b.params, genByPos)
					return
				}
				ty := c.implType(b.pattern)
				key := syntax.TypeString(ty)
				if prev := c.impls[tr][key]; prev != nil {
					throw(diag.Errorf(b.pos, "trait '%s' is implemented twice for '%s'", tr, archDisplay(key)).
						Note("the first impl is at %s; a type has at most one impl of a trait", lineRef(b.pos, prev.pos)))
				}
				im := &implDef{trait: tr, key: key, ty: ty, pos: b.pos, fns: map[string]*syntax.FnDecl{}}
				byPos[b.pos] = im
				if c.impls[tr] == nil {
					c.impls[tr] = map[string]*implDef{}
				}
				c.impls[tr][key] = im
			})
		}
	}
	// Every method of the trait must be there.
	type block struct {
		trait, key string
		pos        diag.Pos
		has        func(string) bool
	}
	var all []block
	for _, im := range byPos {
		all = append(all, block{im.trait, im.key, im.pos, func(m string) bool { return im.fns[m] != nil }})
	}
	for _, gi := range genByPos {
		all = append(all, block{gi.trait, syntax.TypeString(gi.pattern), gi.pos, func(m string) bool { return gi.fns[m] != nil }})
	}
	sort.Slice(all, func(i, j int) bool { return all[i].pos.Before(all[j].pos) })
	for _, im := range all {
		def := c.traits[im.trait]
		var missing []string
		for _, m := range sortedMethods(def) {
			if !im.has(m) {
				missing = append(missing, "'"+bareMethod(m)+"'")
			}
		}
		if len(missing) > 0 {
			guard(func() {
				throw(diag.Errorf(im.pos, "the impl of trait '%s' for '%s' is missing %s", im.trait, archDisplay(im.key), strings.Join(missing, ", ")).
					Note("an impl gives every method the trait declares, unless the trait gives it a default body: %s", methodList(def)))
			})
		}
	}
	c.coherence(guard) // genimpl.go
	c.implSupers(guard)
}

// addDefaults gives every impl block the trait's default methods it
// does not define: a copy of the trait's method, as if written in the
// block. It returns the copies.
func (c *checker) addDefaults(prog *syntax.Program) map[*syntax.FnDecl]bool {
	type block struct {
		first *syntax.FnDecl
		has   map[string]bool
	}
	blocks := map[diag.Pos]*block{}
	var order []*block
	for _, d := range prog.Decls {
		if d.For == nil {
			continue
		}
		b := blocks[d.For.TPos()]
		if b == nil {
			b = &block{first: d, has: map[string]bool{}}
			blocks[d.For.TPos()] = b
			order = append(order, b)
		}
		b.has[c.qualifiedMethod(d.Trait, d.Name)] = true
	}
	// An impl block may hold only associated types (assoc.go).
	for _, ab := range prog.AssocBinds {
		if blocks[ab.For.TPos()] == nil {
			owner := ""
			if n, ok := ab.For.(*syntax.TNamed); ok {
				owner = n.Name
			}
			b := &block{first: &syntax.FnDecl{Trait: ab.Trait, For: ab.For, ImplParams: ab.ImplParams, Owner: owner}, has: map[string]bool{}}
			blocks[ab.For.TPos()] = b
			order = append(order, b)
		}
	}
	synth := map[*syntax.FnDecl]bool{}
	for _, b := range order {
		def := c.traits[b.first.Trait]
		if def == nil {
			continue // reported by registerImpls
		}
		for _, m := range def.decl.Methods {
			dm := def.defaults[m.Name]
			if dm == nil || b.has[m.Name] {
				continue
			}
			nd := syntax.Instantiate(dm, map[string]syntax.TypeExpr{})
			nd.Trait, nd.For = b.first.Trait, syntax.CloneType(b.first.For)
			nd.ImplParams = syntax.CloneParams(b.first.ImplParams)
			nd.Owner = b.first.Owner
			prog.Decls = append(prog.Decls, nd)
			synth[nd] = true
		}
	}
	return synth
}

// noteDefault adds to an error in an impl's copy of a default method
// the impl it was copied into.
func (c *checker) noteDefault(d *syntax.FnDecl, trait string, e *diag.Error) *diag.Error {
	ty := syntax.TypeString(c.implFor[d.Name])
	return e.Note("in the default body of '%s' from trait '%s', used by the impl for '%s'", bareMethod(baseName(d.Name)), trait, archDisplay(ty))
}

// checkDefaults checks each default method once on its own: Self is an
// archetype bounded by the trait, so only the trait's contracts (its
// own and its supertraits') are known. That instance is never compiled;
// the impls compile their own copies.
func (c *checker) checkDefaults(guard func(func())) {
	for _, name := range c.traitNames() {
		def := c.traits[name]
		for _, m := range def.decl.Methods {
			dm := def.defaults[m.Name]
			if dm == nil {
				continue
			}
			guard(func() {
				d := syntax.Instantiate(dm, map[string]syntax.TypeExpr{})
				d.Name = dm.Name + "@default"
				d.TypeParams = []syntax.StaticParam{{Name: selfParam, Sort: "type", Pos: dm.Pos, Bounds: []string{name}}}
				d.For = &syntax.TNamed{Pos: dm.Pos, Name: selfParam} // checked like an impl's method
				g := &generic{d, -1}
				c.instantiateAs(g, c.archetypes(g), dm.Pos, nil, true)
			})
		}
	}
}

// traitNames are the traits' names, sorted.
func (c *checker) traitNames() []string {
	out := make([]string, 0, len(c.traits))
	for n := range c.traits {
		out = append(out, n)
	}
	sort.Strings(out)
	return out
}

// checkSupers checks the supertraits of every trait: known traits or
// built-in bounds, and no trait requiring itself.
func (c *checker) checkSupers(prog *syntax.Program, guard func(func())) {
	for _, td := range prog.Traits {
		if def := c.traits[td.Name]; def == nil || def.decl != td {
			continue
		}
		guard(func() {
			for _, s := range td.Supers {
				switch {
				case syntax.BoundNames[s] || c.isTrait(s):
				case c.declared[s] != "":
					errf(td.Pos, "'%s' is a type, not a trait; a supertrait is a trait or one of Eq, Ord, Copy, Show", s)
				default:
					errf(td.Pos, "unknown supertrait '%s'; a supertrait is a trait or one of Eq, Ord, Copy, Show", s)
				}
			}
			for _, s := range c.boundClosure(td.Supers) {
				if s == td.Name {
					errf(td.Pos, "trait '%s' requires itself through its supertraits", td.Name)
				}
			}
		})
	}
}

// boundClosure adds to a list of bounds every supertrait they imply,
// transitively (each once, in order).
func (c *checker) boundClosure(bounds []string) []string {
	var out []string
	seen := map[string]bool{}
	var add func(b string)
	add = func(b string) {
		if seen[b] {
			return
		}
		seen[b] = true
		out = append(out, b)
		if def := c.traits[b]; def != nil {
			for _, s := range def.decl.Supers {
				add(s)
			}
		}
	}
	for _, b := range bounds {
		add(b)
	}
	return out
}

// implSupers checks that the type of every concrete impl has the
// trait's supertraits (a generic impl's: checkGenericImpls).
func (c *checker) implSupers(guard func(func())) {
	for _, tr := range c.traitNames() {
		def := c.traits[tr]
		keys := make([]string, 0, len(c.impls[tr]))
		for k := range c.impls[tr] {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		for _, k := range keys {
			im := c.impls[tr][k]
			guard(func() { c.needSupers(def, im.ty, im.pos) })
		}
	}
}

// needSupers reports a supertrait of def that the type ty lacks.
func (c *checker) needSupers(def *traitDef, ty syntax.TypeExpr, pos diag.Pos) {
	for _, s := range def.decl.Supers {
		ok, why := c.satisfies(ty, s)
		if ok {
			continue
		}
		name := archDisplay(syntax.TypeString(ty))
		err := diag.Errorf(pos, "the impl of trait '%s' for '%s' needs '%s' for '%s' too", def.decl.Name, name, s, name).
			Note("'%s: %s' (%s): every type with '%s' has '%s'", def.decl.Name, strings.Join(def.decl.Supers, " + "), lineRef(pos, def.decl.Pos), def.decl.Name, s)
		if why != "" {
			err = err.Note("%s", why)
		}
		throw(err)
	}
}

// mentionsSelfAnywhere tells whether an impl method writes 'Self'.
func mentionsSelfAnywhere(d *syntax.FnDecl) bool {
	found := false
	check := func(t syntax.TypeExpr) {
		syntax.MapTypes(t, func(x syntax.TypeExpr) syntax.TypeExpr {
			if n, ok := x.(*syntax.TNamed); ok && n.Name == selfParam {
				found = true
			}
			return x
		})
	}
	for _, p := range d.Params {
		check(p.Ty)
	}
	if d.Ret != nil {
		for _, t := range d.Ret.Tys {
			check(t)
		}
	}
	walkExpr(d.Body, func(x syntax.Expr) {
		if e, ok := x.(*syntax.CallE); ok { // zero[Self = Self](), Self.zero()
			for _, sa := range e.StaticArgs {
				if v, ok := sa.Val.(*syntax.VarE); ok && sa.Ty == nil && v.Name == selfParam {
					found = true
				}
				if sa.Ty != nil {
					check(sa.Ty)
				}
			}
		}
		if b, ok := x.(*syntax.BlockE); ok {
			for _, s := range b.Stmts {
				switch s := s.(type) {
				case *syntax.LetS:
					check(s.Ty)
				case *syntax.VarS:
					check(s.Ty)
				}
			}
		}
	})
	return found
}

func sortedMethods(def *traitDef) []string {
	var out []string
	for _, d := range def.decl.Methods {
		out = append(out, d.Name)
	}
	return out
}

// methodList names a trait's methods as an impl writes them (without
// the qualifier of a trait imported with 'as').
func methodList(def *traitDef) string {
	var out []string
	for _, d := range def.decl.Methods {
		out = append(out, "'"+bareMethod(d.Name)+"'")
	}
	if len(out) == 0 {
		return "no methods"
	}
	return strings.Join(out, ", ")
}

// implSpecs elaborates, for every impl method, the trait's method at
// the impl's type: the contract the method must refine (checkDecl).
func (c *checker) implSpecs(prog *syntax.Program, guard func(func())) {
	for _, d := range prog.Decls {
		ty := c.implFor[d.Name]
		if ty == nil || c.defaultCopies[d.Name] != "" { // a default copy has the trait's contract
			continue
		}
		guard(func() {
			full := c.qualifiedMethod(d.Trait, strings.TrimSuffix(d.Name, "["+syntax.TypeString(ty)+"]"))
			t := c.traits[d.Trait].methods[full]
			inst := c.inst(t, map[string]syntax.TypeExpr{selfParam: ty})
			inst.Name = full
			// The trait's contract at this type, as in an instance of a
			// generic: a conjunct about Self values that this type does
			// not track (a record's '==', a text's contents) is dropped
			// (opaque.go), so the impl need not promise it and may not
			// rely on it. Nothing relies on the trait's contract at a
			// concrete type but this check: callers there use the impl's.
			inst.InstPos = d.Pos
			defer func() {
				if r := recover(); r != nil {
					if fl, ok := r.(fail); ok {
						fl.err.Note("in the contract of trait '%s' at Self = %s, which the impl's '%s' (%s) must refine", d.Trait, archDisplay(syntax.TypeString(ty)), bareMethod(full), lineRef(fl.err.Pos, d.Pos))
					}
					panic(r)
				}
			}()
			c.implSpec[d.Name] = c.elabSig(inst, -1)
		})
	}
}

// implFits checks, at the start of an impl method's body, that its
// contract refines the trait's (see refinesSig).
func (fs *fstate) implFits(sig *Sig) {
	fs.c.mu.RLock() // instances of generic impls add specs while bodies are checked
	spec := fs.c.implSpec[sig.Decl.Name]
	fs.c.mu.RUnlock()
	if spec == nil {
		return
	}
	d := sig.Decl
	defer func() {
		if r := recover(); r != nil {
			fl, ok := r.(fail)
			if !ok {
				panic(r)
			}
			fs.report(fl.err)
		}
	}()
	name := spec.Decl.Name
	fs.refinesSig(sig, name, spec, "", d.Trait, d.Pos)
}

// traitImpl is the impl method that a call of the trait method template
// d with Self = self dispatches to, or nil when Self is an archetype
// (the call then uses the trait's contract). A generic impl that covers
// Self is instantiated for it (genimpl.go); pos is the call, in the body of from.
func (c *checker) traitImpl(d *syntax.FnDecl, self syntax.TypeExpr, pos diag.Pos, from *Sig) *Sig {
	key := implKey(self)
	if isArch(key) {
		return nil
	}
	im := c.impls[d.Trait][key]
	if im == nil || im.fns[d.Name] == nil {
		if gi, targs := c.genImplFor(d.Trait, self); gi != nil {
			return c.implInstance(gi, d.Name, targs, pos, from, false)
		}
		return nil
	}
	s, _ := c.sig(im.fns[d.Name].Name)
	return s
}

// implKey spells a type argument as impls are keyed: nat is int.
func implKey(t syntax.TypeExpr) string {
	if _, ok := t.(*syntax.TNat); ok {
		return "int"
	}
	return syntax.TypeString(t)
}

// satisfiesTrait tells whether the type argument t has an impl of the
// trait tr, and if not, why.
func (c *checker) satisfiesTrait(t syntax.TypeExpr, tr string) (bool, string) {
	key := implKey(t)
	if n, ok := t.(*syntax.TNamed); ok {
		if def, ok := c.enums.get(n.Name); ok && def.Arch != nil {
			if def.Arch.caps.has(tr) {
				return true, ""
			}
			return false, "'" + def.Arch.fn + "' declares [" + boundsText(def.Arch.param, def.Arch.bounds) + "]; add '" + tr + "' there"
		}
	}
	if dt, ok := dynTrait(t); ok { // dyn.go: a trait object has its trait's methods
		for _, s := range c.dynTraits(dt) {
			if s == tr {
				return true, ""
			}
		}
	}
	if c.impls[tr][key] != nil {
		return true, ""
	}
	if gi, targs := c.genImplFor(tr, t); gi != nil {
		return c.genImplBounds(gi, targs) // genimpl.go
	}
	return false, fmt.Sprintf("there is no 'impl %s for %s'; write one, giving %s", tr, archDisplay(key), methodList(c.traits[tr]))
}

// checkTypeBounds checks the type arguments of a generic type against
// its parameters' bounds (gentype.go).
func (c *checker) checkTypeBounds(name string, params []syntax.StaticParam, args []syntax.TypeExpr, pos diag.Pos) {
	for i, tp := range params {
		for _, b := range tp.Bounds {
			check := func() {
				ok, why := c.satisfies(args[i], b)
				if ok {
					return
				}
				err := diag.Errorf(pos, "type '%s' does not satisfy '%s' required by type '%s'", archDisplay(syntax.TypeString(args[i])), b, name).
					Note("'%s' declares [%s] at %s", name, boundsText(tp.Name, tp.Bounds), lineRef(pos, tp.Pos))
				if why != "" {
					err = err.Note("%s", why)
				}
				throw(err)
			}
			if c.isTrait(b) {
				c.needImpls(check)
			} else {
				check()
			}
		}
	}
}

// needImpls runs check, which looks for impls, now or (when types are
// still being elaborated) once all impls are known.
func (c *checker) needImpls(check func()) {
	if c.implsReady {
		check()
		return
	}
	c.lateImpls = append(c.lateImpls, check)
}

// callTargetsOf are the declarations a call may run: callTargets of its
// name, or of every candidate of a shared method name not yet picked.
func (c *checker) callTargetsOf(x *syntax.CallE) []string {
	ns := calleeNames(x)
	if len(ns) == 1 {
		return c.callTargets(ns[0])
	}
	var out []string
	for _, n := range ns {
		out = append(out, c.callTargets(n)...)
	}
	sort.Strings(out)
	return out
}

// callTargets are the declarations a call of name may run: the impls of
// a trait method (in a deterministic order), else name itself.
func (c *checker) callTargets(name string) []string {
	tr := c.methodOf[name]
	if tr == "" {
		return []string{name}
	}
	var out []string
	for _, im := range c.impls[tr] {
		if d := im.fns[name]; d != nil {
			out = append(out, d.Name)
		}
	}
	for _, gi := range c.genImpls[tr] { // a generic impl's template is one node
		if g := gi.fns[name]; g != nil {
			out = append(out, g.decl.Name)
		}
	}
	sort.Strings(out)
	return out
}

// copied tells whether values of the (resolved) type t are copied, not
// borrowed: '&t' then means t (elabSig).
func (c *checker) copied(t syntax.TypeExpr) bool {
	switch t := t.(type) {
	case *syntax.TInt, *syntax.TNat, *syntax.TBool, *syntax.TStr, *syntax.TFloat, *syntax.TUnit, *syntax.TFn, *syntax.TU64, *syntax.TI128:
		return true
	case *syntax.TNamed:
		if def, ok := c.enums.get(t.Name); ok {
			return !def.Linear
		}
	}
	return false
}

// bareMethod is a method name without the qualifier of a trait
// imported with 'as' (m.hash is written hash in an impl).
func bareMethod(name string) string { return name[strings.LastIndexByte(name, '.')+1:] }
