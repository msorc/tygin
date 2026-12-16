package check

import (
	"sort"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/format"
	"github.com/misha/tygin/internal/syntax"
)

// Associated types: 'type Item;' in a trait, 'type Item = int;' in each
// impl, and projections 'T.Item' / '(T as Iter).Item' that name them.
//
// A projection is resolved, never reasoned about. Every instance (and
// every impl method, and the trait's contract at an impl's type) is
// made by substituting type arguments into a declaration
// (syntax.InstantiateWith); a projection whose base the substitution
// changed is then replaced at once (project):
//
//   - a concrete base by the binding of its impl of the trait (a generic
//     impl's binding with the impl's type arguments substituted, and
//     projections inside it resolved in turn), so the instance is the
//     program a user could have written by hand;
//   - an archetype base (a bounded generic's own check, a default body,
//     a generic impl's own check) by one more archetype, 'I.Item@f',
//     named from the base's so that every occurrence in one check is the
//     same type, the instantiated trait templates included. Its bounds
//     are the trait's ('type Key: Ord + Copy;') and the declaration's
//     ('[I: Iter, I.Item: Copy]'); it is linear unless they give Copy and
//     has no variants and no indices, like any archetype.
//
// Coherence (one impl per trait and type) makes each answer unique, and
// a binding may name only its impl's type parameters (never Self), so
// resolution ends; maxProjDepth is a backstop for what the checks miss.
// No projection reaches the code generator.
//
// Declarations are checked first (checkProjections): a projection's
// base is Self or a type parameter in scope whose bounds declare the
// name (exactly one trait, or the one named with 'as'), and the trait is
// recorded on the projection so later resolution needs no search.

// maxProjDepth bounds the nesting of associated types resolved through
// one another ('w[w[...]].Item' through generic impls).
const maxProjDepth = 32

// assocImpl is the bindings of one impl block of a trait, collected
// before types are elaborated (a record's field type may already need
// one). pattern is the impl's type as written; vars its parameters.
type assocImpl struct {
	trait   string
	pattern syntax.TypeExpr
	params  []syntax.StaticParam
	vars    map[string]bool
	binds   map[string]*syntax.AssocBind
	pos     diag.Pos // of the impl's type
	hasFns  bool
	display string
}

// assocOf is the declaration of the associated type name in trait tr.
func (c *checker) assocOf(tr, name string) *syntax.AssocDecl {
	if def := c.traits[tr]; def != nil {
		for _, ad := range def.decl.Assoc {
			if ad.Name == name {
				return ad
			}
		}
	}
	return nil
}

// assocList names a trait's associated types for messages.
func assocList(td *syntax.TraitDecl) string {
	if len(td.Assoc) == 0 {
		return "none"
	}
	var out []string
	for _, ad := range td.Assoc {
		out = append(out, "'"+ad.Name+"'")
	}
	return strings.Join(out, ", ")
}

// registerAssoc checks the associated types of every trait and collects
// every impl's bindings. It runs after registerTraits, before types are
// elaborated.
func (c *checker) registerAssoc(prog *syntax.Program, guard func(func())) {
	for _, td := range prog.Traits {
		if def := c.traits[td.Name]; def == nil || def.decl != td {
			continue
		}
		seen := map[string]*syntax.AssocDecl{}
		for _, ad := range td.Assoc {
			guard(func() {
				if prev := seen[ad.Name]; prev != nil {
					throw(diag.Errorf(ad.Pos, "trait '%s' declares the associated type '%s' twice", td.Name, ad.Name).
						Note("first declaration at %s", lineRef(ad.Pos, prev.Pos)))
				}
				seen[ad.Name] = ad
				if ad.Name == selfParam || syntax.BoundNames[ad.Name] {
					errf(ad.Pos, "'%s' cannot name an associated type; pick another name", ad.Name)
				}
				for _, b := range ad.Bounds {
					if !syntax.BoundNames[b] && !c.isTrait(b) {
						errf(ad.Pos, "unknown bound '%s' on associated type '%s'; the bounds are Eq, Ord, Copy, Show and traits", b, ad.Name)
					}
				}
			})
		}
	}
	// Impl blocks, by the position of their type (each binding and each
	// method has its own copy of it).
	blocks := map[diag.Pos]*assocImpl{}
	var order []*assocImpl
	block := func(trait string, pattern syntax.TypeExpr, params []syntax.StaticParam) *assocImpl {
		b := blocks[pattern.TPos()]
		if b == nil {
			vars := map[string]bool{}
			for _, tp := range params {
				vars[tp.Name] = true
			}
			b = &assocImpl{trait: trait, pattern: pattern, params: params, vars: vars, binds: map[string]*syntax.AssocBind{}, pos: pattern.TPos(),
				display: syntax.TypeString(pattern)}
			blocks[pattern.TPos()] = b
			order = append(order, b)
		}
		return b
	}
	for _, d := range prog.Decls {
		if d.For != nil {
			block(d.Trait, d.For, d.ImplParams).hasFns = true
		}
	}
	for _, ab := range prog.AssocBinds {
		b := block(ab.Trait, ab.For, ab.ImplParams)
		guard(func() {
			def := c.traits[ab.Trait]
			if def == nil {
				if b.hasFns {
					return // reported with the methods
				}
				errf(ab.For.TPos(), "unknown trait '%s'", ab.Trait)
			}
			if prev := b.binds[ab.Name]; prev != nil {
				throw(diag.Errorf(ab.Pos, "'type %s' is bound twice in this impl", ab.Name).
					Note("first binding at %s", lineRef(ab.Pos, prev.Pos)))
			}
			if c.assocOf(ab.Trait, ab.Name) == nil {
				throw(diag.Errorf(ab.Pos, "trait '%s' has no associated type '%s'", ab.Trait, ab.Name).
					Note("trait '%s' declares %s", ab.Trait, assocList(def.decl)))
			}
			if selfIn(ab.Ty) {
				throw(diag.Errorf(ab.Ty.TPos(), "'type %s = %s' names Self, so it is defined in terms of itself", ab.Name, syntax.TypeString(ab.Ty)).
					Note("bind it to a type that does not mention Self: a concrete type, or one of the impl's type parameters"))
			}
			b.binds[ab.Name] = ab
		})
	}
	c.assocImpls = map[string][]*assocImpl{}
	sort.Slice(order, func(i, j int) bool { return order[i].pos.Before(order[j].pos) })
	for _, b := range order {
		def := c.traits[b.trait]
		if def == nil {
			continue
		}
		c.assocImpls[b.trait] = append(c.assocImpls[b.trait], b)
		var missing []string
		for _, ad := range def.decl.Assoc {
			if b.binds[ad.Name] == nil {
				missing = append(missing, "'type "+ad.Name+"'")
			}
		}
		if len(missing) > 0 {
			guard(func() {
				throw(diag.Errorf(b.pos, "the impl of trait '%s' for '%s' is missing %s", b.trait, b.display, strings.Join(missing, ", ")).
					Note("an impl binds every associated type of its trait: 'type %s = int;'", def.decl.Assoc[0].Name))
			})
		}
	}
}

// checkImplBindings checks each concrete impl's bindings: plain types
// without indices that have the trait's bounds. A generic impl's are
// checked at its archetypes (checkGenericImpls).
func (c *checker) checkImplBindings(guard func(func())) {
	for _, tr := range c.traitNames() {
		for _, b := range c.assocImpls[tr] {
			if len(b.params) > 0 {
				continue
			}
			for _, ad := range c.traits[tr].decl.Assoc {
				ab := b.binds[ad.Name]
				if ab == nil {
					continue
				}
				guard(func() { c.bindingBounds(b, ad, c.assocBinding(ab, nil, 0)) })
			}
		}
	}
}

// genBindings checks a generic impl's bindings at its archetypes sub:
// types built from its parameters that have the trait's bounds.
func (c *checker) genBindings(gi *genImpl, sub map[string]syntax.TypeExpr) {
	for _, b := range c.assocImpls[gi.trait] {
		if b.pos != gi.pos {
			continue
		}
		for _, ad := range c.traits[gi.trait].decl.Assoc {
			ab := b.binds[ad.Name]
			if ab == nil {
				continue
			}
			func() {
				defer func() {
					if r := recover(); r != nil {
						if fl, ok := r.(fail); ok && strings.HasPrefix(fl.err.Msg, "unknown type") {
							fl.err.Note("a generic impl's binding is built from its own type parameters (%s) and other types", paramsText(gi.params))
						}
						panic(r)
					}
				}()
				c.bindingBounds(b, ad, c.assocBinding(ab, sub, 0))
			}()
		}
	}
}

// assocBinding is the binding ab with the impl's type arguments sub
// substituted, as a resolved type argument.
func (c *checker) assocBinding(ab *syntax.AssocBind, sub map[string]syntax.TypeExpr, depth int) syntax.TypeExpr {
	t := syntax.SubstType(ab.Ty, sub, c.resolver(depth+1))
	defer func() {
		if r := recover(); r != nil {
			if fl, ok := r.(fail); ok && strings.HasPrefix(fl.err.Msg, "a type argument is") {
				fl.err.Note("in 'type %s = %s': an associated type is bound like a type argument, to a plain type without indices", ab.Name, format.TypeString(ab.Ty))
			}
			panic(r)
		}
	}()
	return c.explicitTypeArg(syntax.StaticArg{Ty: t, Pos: ab.Ty.TPos()})
}

// bindingBounds checks that the binding t of b for ad has ad's bounds.
func (c *checker) bindingBounds(b *assocImpl, ad *syntax.AssocDecl, t syntax.TypeExpr) {
	ab := b.binds[ad.Name]
	for _, bound := range ad.Bounds {
		ok, why := c.satisfies(t, bound)
		if ok {
			continue
		}
		err := diag.Errorf(ab.Ty.TPos(), "'type %s = %s' does not satisfy '%s', which trait '%s' requires of '%s'", ad.Name, archDisplay(syntax.TypeString(t)), bound, b.trait, ad.Name).
			Note("trait '%s' declares 'type %s: %s' at %s", b.trait, ad.Name, strings.Join(ad.Bounds, " + "), lineRef(ab.Pos, ad.Pos))
		if why != "" {
			err = err.Note("%s", why)
		}
		throw(err)
	}
}

// resolver resolves projections for syntax.InstantiateWith.
func (c *checker) resolver(depth int) syntax.Resolver {
	return func(p *syntax.TProj) syntax.TypeExpr { return c.project(p, depth) }
}

// inst is syntax.Instantiate with projections resolved.
func (c *checker) inst(d *syntax.FnDecl, sub map[string]syntax.TypeExpr) *syntax.FnDecl {
	return syntax.InstantiateWith(d, sub, c.resolver(0))
}

// project replaces the projection p, whose base is a type (substituted),
// by the type it names (nil: its base is still a projection that could
// not be resolved, so it is kept).
func (c *checker) project(p *syntax.TProj, depth int) syntax.TypeExpr {
	if _, ok := p.Base.(*syntax.TProj); ok {
		return nil
	}
	if depth > maxProjDepth {
		throw(diag.Errorf(p.Pos, "the associated type '%s' of '%s' does not resolve", p.Name, archDisplay(syntax.TypeString(p.Base))).
			Note("resolving it needs more than %d associated types in turn; an impl's binding probably leads back to itself", maxProjDepth))
	}
	base := c.resolveType(p.Base)
	if bn, ok := base.(*syntax.TNamed); ok {
		if def, ok := c.enums.get(bn.Name); ok && def.Arch != nil {
			return c.projArch(bn.Name, def.Arch, p)
		}
		if syntax.IsDyn(bn.Name) { // dyn.go: 'dyn Iter[Item = int]' fixes them
			if def, ok := c.enums.get(bn.Name); ok {
				if t, ok := def.DynFixed[p.Name]; ok && t != nil {
					return repos(syntax.CloneType(t), p.Pos)
				}
			}
			errf(p.Pos, "'%s' has no associated type '%s'", archDisplay(bn.Name), p.Name)
		}
	}
	traits := []string{p.Trait}
	if p.Trait == "" {
		traits = nil
		for _, tr := range c.traitNames() {
			if c.assocOf(tr, p.Name) != nil {
				traits = append(traits, tr)
			}
		}
	}
	var found []syntax.TypeExpr
	var from []string
	for _, tr := range traits {
		for _, b := range c.assocImpls[tr] {
			sub := map[string]syntax.TypeExpr{}
			if !c.matchPat(b.pattern, base, b.vars, sub) {
				continue
			}
			ab := b.binds[p.Name]
			if ab == nil {
				errf(p.Pos, "the impl of trait '%s' for '%s' does not bind 'type %s'", tr, b.display, p.Name)
			}
			t := syntax.CloneType(c.assocBinding(ab, sub, depth))
			found = append(found, repos(t, p.Pos))
			from = append(from, tr)
			break
		}
	}
	name := archDisplay(syntax.TypeString(base))
	switch {
	case len(found) == 1:
		return found[0]
	case len(found) > 1:
		throw(diag.Errorf(p.Pos, "'%s.%s' is ambiguous: traits '%s' and '%s' both declare '%s'", name, p.Name, from[0], from[1], p.Name).
			Note("name the trait: '(%s as %s).%s'", name, from[0], p.Name))
	}
	if p.Trait != "" {
		throw(diag.Errorf(p.Pos, "type '%s' has no impl of trait '%s', so '%s' names no type", name, p.Trait, syntax.TypeString(&syntax.TProj{Base: &syntax.TNamed{Name: name}, Name: p.Name})).
			Note("write 'impl %s for %s { type %s = ...; ... }'", p.Trait, name, p.Name))
	}
	errf(p.Pos, "type '%s' has no associated type '%s'", name, p.Name)
	return nil
}

// repos gives the outermost node of t the position pos.
func repos(t syntax.TypeExpr, pos diag.Pos) syntax.TypeExpr {
	switch t := t.(type) {
	case *syntax.TInt:
		t.Pos = pos
	case *syntax.TBool:
		t.Pos = pos
	case *syntax.TNat:
		t.Pos = pos
	case *syntax.TStr:
		t.Pos = pos
	case *syntax.TFloat:
		t.Pos = pos
	case *syntax.TU64:
		t.Pos = pos
	case *syntax.TI128:
		t.Pos = pos
	case *syntax.TUnit:
		t.Pos = pos
	case *syntax.TArr:
		t.Pos = pos
	case *syntax.TNamed:
		t.Pos = pos
	case *syntax.TFn:
		t.Pos = pos
	}
	return t
}

// archTraits are the traits among an archetype's bounds (supertraits
// too) that declare the associated type name.
func (c *checker) archTraits(a *archInfo, name string) []string {
	var out []string
	for _, b := range c.boundClosure(a.bounds) {
		if c.assocOf(b, name) != nil {
			out = append(out, b)
		}
	}
	return out
}

// projArch is the archetype of the projection p from the archetype
// base (named baseName): one per (base, trait, name), so every
// occurrence in a check is the same type.
func (c *checker) projArch(baseName string, a *archInfo, p *syntax.TProj) syntax.TypeExpr {
	traits := c.archTraits(a, p.Name)
	tr := p.Trait
	switch {
	case len(traits) == 0:
		throw(diag.Errorf(p.Pos, "type parameter '%s' has no associated type '%s'", a.param, p.Name).
			Note("its bounds (%s) declare none; '%s.%s' names the associated type of a trait it is bounded by", boundsText(a.param, a.bounds), a.param, p.Name))
	case tr == "" && len(traits) > 1:
		throw(diag.Errorf(p.Pos, "'%s.%s' is ambiguous: traits '%s' and '%s' both declare '%s'", a.param, p.Name, traits[0], traits[1], p.Name).
			Note("name the trait: '(%s as %s).%s'", a.param, traits[0], p.Name))
	case tr == "":
		tr = traits[0]
	default:
		ok := false
		for _, t := range traits {
			ok = ok || t == tr
		}
		if !ok {
			errf(p.Pos, "type parameter '%s' has no associated type '%s' from trait '%s'", a.param, p.Name, tr)
		}
	}
	if t := c.archEq(a, tr, p); t != nil {
		return t
	}
	param := a.param + "." + p.Name
	if len(traits) > 1 {
		param = "(" + a.param + " as " + tr + ")." + p.Name
	}
	name := param + baseName[strings.IndexByte(baseName, '@'):]
	if def, ok := c.enums.get(name); ok && def.Arch != nil {
		return &syntax.TNamed{Pos: p.Pos, Name: name}
	}
	ad := c.assocOf(tr, p.Name)
	bounds := append([]string(nil), ad.Bounds...)
	pos := ad.Pos
	if more, ok := a.proj[tr+"."+p.Name]; ok {
		for _, b := range more.Bounds {
			dup := false
			for _, x := range bounds {
				dup = dup || x == b
			}
			if !dup {
				bounds = append(bounds, b)
			}
		}
		pos = more.Pos
	}
	k := capsOf(c.boundClosure(bounds))
	def := &EnumDef{
		Decl:   &syntax.EnumDecl{Pos: pos, Name: name},
		Name:   name,
		Linear: !k.copy,
		Arch:   &archInfo{param: param, fn: a.fn, bounds: bounds, caps: k, pos: pos, sub: a.sub},
	}
	if more, ok := a.proj[tr+"."+p.Name]; ok {
		def.Arch.eqs = more.Eqs // '[I: Iter, I.Item: Iter[Item = int]]'
	}
	c.enums.putNew(name, def)
	return &syntax.TNamed{Pos: p.Pos, Name: name}
}

// eqTrait is the trait that declares the associated type an equality
// constraint fixes: its bound or a supertrait ("" if none does).
func (c *checker) eqTrait(eq syntax.AssocEq) string {
	if eq.Trait != "" {
		return eq.Trait
	}
	for _, t := range c.boundClosure([]string{eq.Bound}) {
		if c.assocOf(t, eq.Name) != nil {
			return t
		}
	}
	return ""
}

// archEq is what the archetype a's equality constraints fix the
// projection p (of trait tr) to, resolved, or nil when they leave it
// open.
func (c *checker) archEq(a *archInfo, tr string, p *syntax.TProj) syntax.TypeExpr {
	for _, eq := range a.eqs {
		if eq.Name != p.Name || c.eqTrait(eq) != tr {
			continue
		}
		t := syntax.SubstType(eq.Ty, a.sub, c.resolver(1))
		return repos(c.explicitTypeArg(syntax.StaticArg{Ty: t, Pos: p.Pos}), p.Pos)
	}
	return nil
}

// eqText spells the bound an equality constraint belongs to with all of
// its constraints: 'Iter[Item = int]'.
func eqText(bound string, eqs []syntax.AssocEq) string {
	return bound + syntax.EqsString(bound, eqs, format.TypeString)
}

// checkEqs checks, at a call of d with type arguments targs, that each
// equality constraint holds: the impl's binding is the given type.
func (c *checker) checkEqs(d *syntax.FnDecl, targs []syntax.TypeExpr, pos diag.Pos) {
	var sub map[string]syntax.TypeExpr
	for i, tp := range d.TypeParams {
		if len(tp.Eqs) == 0 || i >= len(targs) {
			continue
		}
		if sub == nil {
			sub = map[string]syntax.TypeExpr{}
			for j, tq := range d.TypeParams {
				if j < len(targs) {
					sub[tq.Name] = targs[j]
				}
			}
		}
		c.checkEqsOf(d, tp.Name, tp.Eqs, targs[i], sub, pos, tp.Pos)
	}
}

// checkEqsOf checks the equality constraints eqs of what (a type
// parameter or a projection), which stands for t at this call.
func (c *checker) checkEqsOf(d *syntax.FnDecl, what string, eqs []syntax.AssocEq, t syntax.TypeExpr, sub map[string]syntax.TypeExpr, pos, declPos diag.Pos) {
	for _, eq := range eqs {
		tr := c.eqTrait(eq)
		if tr == "" {
			continue // checkProjections reports it
		}
		got := c.project(&syntax.TProj{Pos: pos, Base: t, Trait: tr, Name: eq.Name}, 0)
		want := c.explicitTypeArg(syntax.StaticArg{Ty: syntax.SubstType(eq.Ty, sub, c.resolver(1)), Pos: pos})
		if sameTypeArg(got, want) {
			continue
		}
		name := archDisplay(syntax.TypeString(t))
		err := diag.Errorf(pos, "type '%s' does not satisfy '%s' required by '%s' for '%s': its '%s' is %s, not %s", name, eqText(eq.Bound, eqs), d.Name, what, eq.Name,
			archDisplay(syntax.TypeString(got)), archDisplay(syntax.TypeString(want))).
			Note("'%s' declares [%s: %s] at %s", d.Name, what, eqText(eq.Bound, eqs), lineRef(pos, declPos))
		if a := c.archOfType(t); a != nil {
			err = err.Note("'%s' declares [%s]; fix '%s' there: '%s[%s = %s]'", a.fn, boundsText(a.param, a.bounds), eq.Name, eq.Bound, eq.Name, archDisplay(syntax.TypeString(want)))
		} else {
			err = err.Note("%s = %s, whose '%s' impl has 'type %s = %s'", what, name, tr, eq.Name, archDisplay(syntax.TypeString(got)))
		}
		throw(err)
	}
}

// archOfType is the archetype info of the type argument t, if it is one.
func (c *checker) archOfType(t syntax.TypeExpr) *archInfo {
	if n, ok := t.(*syntax.TNamed); ok {
		if def, ok := c.enums.get(n.Name); ok {
			return def.Arch
		}
	}
	return nil
}

// eqInfer binds type parameters of d that only an equality constraint
// mentions ('fn first[T: type, I: Iter[Item = T]](it: &I) -> option[T]'):
// once I is known, T is what its Item is.
func (c *checker) eqInfer(d *syntax.FnDecl, isTP map[string]bool, targs map[string]syntax.TypeExpr) {
	for changed := true; changed; {
		changed = false
		for _, tp := range d.TypeParams {
			base, ok := targs[tp.Name]
			if !ok {
				continue
			}
			for _, eq := range tp.Eqs {
				vars := map[string]bool{}
				syntax.MapTypes(eq.Ty, func(x syntax.TypeExpr) syntax.TypeExpr {
					if n, ok := x.(*syntax.TNamed); ok && isTP[n.Name] && targs[n.Name] == nil && len(n.TypeArgs) == 0 {
						vars[n.Name] = true
					}
					return x
				})
				tr := c.eqTrait(eq)
				if len(vars) == 0 || tr == "" {
					continue
				}
				got := c.project(&syntax.TProj{Pos: eq.Pos, Base: base, Trait: tr, Name: eq.Name}, 0)
				sub := map[string]syntax.TypeExpr{}
				if !c.matchPat(eq.Ty, got, vars, sub) {
					continue // checkEqs reports it
				}
				for n, t := range sub {
					if targs[n] == nil {
						targs[n] = t
						changed = true
					}
				}
			}
		}
	}
}

// checkAssocBounds checks, at a call of d with type arguments targs, the
// bounds d puts on associated types ('[I: Iter, I.Item: Copy]').
func (c *checker) checkAssocBounds(d *syntax.FnDecl, targs []syntax.TypeExpr, pos diag.Pos) {
	for _, sp := range d.AssocBounds {
		base, ok := sp.Proj.Base.(*syntax.TNamed)
		if !ok {
			continue
		}
		i := -1
		for j, tp := range d.TypeParams {
			if tp.Name == base.Name {
				i = j
			}
		}
		if i < 0 || i >= len(targs) {
			continue
		}
		t := c.project(&syntax.TProj{Pos: pos, Base: targs[i], Trait: sp.Proj.Trait, Name: sp.Proj.Name}, 0)
		for _, b := range sp.Bounds {
			ok, why := c.satisfies(t, b)
			if ok {
				continue
			}
			arg := archDisplay(syntax.TypeString(targs[i]))
			err := diag.Errorf(pos, "type '%s' does not satisfy '%s' required by '%s' for '%s'", archDisplay(syntax.TypeString(t)), b, d.Name, sp.Name).
				Note("'%s' declares [%s] at %s", d.Name, boundsText(sp.Name, sp.Bounds), lineRef(pos, sp.Pos))
			if !isArch(syntax.TypeString(targs[i])) {
				err = err.Note("%s = %s, whose '%s' impl has 'type %s = %s'", base.Name, arg, sp.Proj.Trait, sp.Proj.Name, archDisplay(syntax.TypeString(t)))
			}
			if why != "" {
				err = err.Note("%s", why)
			}
			throw(err)
		}
		if len(sp.Eqs) > 0 {
			sub := map[string]syntax.TypeExpr{}
			for j, tq := range d.TypeParams {
				if j < len(targs) {
					sub[tq.Name] = targs[j]
				}
			}
			c.checkEqsOf(d, sp.Name, sp.Eqs, t, sub, pos, sp.Pos)
		}
	}
}

// projScope is what a declaration's projections may start from: its
// type parameters (and Self) with their bounds.
type projScope struct {
	params map[string][]string
	assoc  []syntax.StaticParam // bounds on projections, of a function
	impl   bool                 // an impl's binding: Self is not in scope
}

// checkProjections checks every projection written in the program (see
// the comment at the top) and records its trait. Static arguments
// written 'T = I.Item' (parsed as a field read) become types first.
func (c *checker) checkProjections(prog *syntax.Program, guard func(func())) {
	fnScope := func(d *syntax.FnDecl, self string) *projScope {
		s := &projScope{params: map[string][]string{}, assoc: d.AssocBounds}
		for _, tp := range d.TypeParams {
			s.params[tp.Name] = tp.Bounds
		}
		for _, tp := range d.ImplParams {
			s.params[tp.Name] = tp.Bounds
		}
		if self != "" {
			s.params[selfParam] = []string{self}
		}
		return s
	}
	fn := func(d *syntax.FnDecl, s *projScope) {
		guard(func() {
			c.projSargs(d, s)
			for _, sp := range d.AssocBounds {
				c.projBound(d, sp, s)
			}
			for _, tp := range d.TypeParams {
				c.checkEqDecls(d, tp, s)
			}
			for _, tp := range d.ImplParams { // 'impl[A: Iter, B: Iter[Item = A.Item]]'
				c.checkEqDecls(d, tp, s)
			}
			for _, sp := range d.AssocBounds {
				c.checkEqDecls(d, sp, s)
			}
			syntax.VisitTypes(d, func(t syntax.TypeExpr) {
				if p, ok := t.(*syntax.TProj); ok {
					c.checkProj(p, s)
				}
			})
		})
	}
	for _, td := range prog.Traits {
		for _, d := range td.Methods {
			fn(d, fnScope(d, td.Name))
		}
	}
	for _, d := range prog.Decls {
		self := ""
		if d.For != nil {
			self = d.Trait
		}
		if len(d.AssocBounds) > 0 && d.Kind != syntax.KFn {
			guard(func() {
				errf(d.AssocBounds[0].Pos, "bounds on associated types go on a function's type parameters, not a %s's", d.Kind)
			})
			continue
		}
		fn(d, fnScope(d, self))
	}
	types := func(tps []syntax.StaticParam, tys []syntax.TypeExpr) {
		s := &projScope{params: map[string][]string{}}
		for _, tp := range tps {
			s.params[tp.Name] = tp.Bounds
		}
		for _, t := range tys {
			guard(func() {
				visitProj(t, func(p *syntax.TProj) { c.checkProj(p, s) })
			})
		}
	}
	for _, td := range prog.Types {
		var tys []syntax.TypeExpr
		for _, f := range td.Fields {
			tys = append(tys, f.Ty)
		}
		types(td.TypeParams, tys)
	}
	for _, ed := range prog.Enums {
		var tys []syntax.TypeExpr
		for _, v := range ed.Variants {
			for _, f := range v.Fields {
				tys = append(tys, f.Ty)
			}
		}
		types(ed.TypeParams, tys)
	}
	for _, ab := range prog.AssocBinds {
		s := &projScope{params: map[string][]string{}, impl: true}
		for _, tp := range ab.ImplParams {
			s.params[tp.Name] = tp.Bounds
		}
		guard(func() { visitProj(ab.Ty, func(p *syntax.TProj) { c.checkProj(p, s) }) })
	}
}

// checkEqDecls checks the equality constraints written with the bounds
// of sp ('I: Iter[Item = int]'): each fixes an associated type of its
// trait (or a supertrait), once, to a type whose projections are in
// scope.
func (c *checker) checkEqDecls(d *syntax.FnDecl, sp syntax.StaticParam, s *projScope) {
	if len(sp.Eqs) == 0 {
		return
	}
	if d.Kind != syntax.KFn {
		errf(sp.Eqs[0].Pos, "equality constraints on associated types go on a function's type parameters, not a %s's", d.Kind)
	}
	seen := map[string]diag.Pos{}
	for _, eq := range sp.Eqs {
		if !c.isTrait(eq.Bound) {
			throw(diag.Errorf(eq.Pos, "'%s[%s = ...]': '%s' is not a trait, so it has no associated type to fix", eq.Bound, eq.Name, eq.Bound).
				Note("only a trait's associated types ('type %s;' in a trait) can be fixed in a bound", eq.Name))
		}
		tr := c.eqTrait(eq)
		if tr == "" {
			var names []string
			for _, t := range c.boundClosure([]string{eq.Bound}) {
				if def := c.traits[t]; def != nil {
					for _, ad := range def.decl.Assoc {
						names = append(names, "'"+ad.Name+"'")
					}
				}
			}
			has := "none"
			if len(names) > 0 {
				has = strings.Join(names, ", ")
			}
			throw(diag.Errorf(eq.Pos, "trait '%s' has no associated type '%s', so '%s' cannot fix it", eq.Bound, eq.Name, sp.Name).
				Note("trait '%s' (with its supertraits) declares %s", eq.Bound, has))
		}
		key := tr + "." + eq.Name
		if prev, ok := seen[key]; ok {
			throw(diag.Errorf(eq.Pos, "'%s' of '%s' is fixed twice for '%s'", eq.Name, tr, sp.Name).
				Note("first at %s", lineRef(eq.Pos, prev)))
		}
		seen[key] = eq.Pos
		visitProj(eq.Ty, func(p *syntax.TProj) { c.checkProj(p, s) })
	}
}

// visitProj calls f on every projection in t, outer ones first.
func visitProj(t syntax.TypeExpr, f func(*syntax.TProj)) {
	switch t := t.(type) {
	case *syntax.TProj:
		f(t)
		visitProj(t.Base, f)
	case *syntax.TArr:
		visitProj(t.Elem, f)
	case *syntax.TRef:
		visitProj(t.Inner, f)
	case *syntax.TTuple:
		for _, e := range t.Elems {
			visitProj(e, f)
		}
	case *syntax.TNamed:
		for _, a := range t.TypeArgs {
			visitProj(a, f)
		}
	case *syntax.TFn:
		for _, p := range t.Params {
			visitProj(p.Ty, f)
		}
		if t.Ret != nil {
			for _, r := range t.Ret.Tys {
				visitProj(r, f)
			}
		}
	}
}

// projSargs turns static arguments written 'T = I.Item' (a field read
// of a type parameter, as parsed) into the projection types they are.
func (c *checker) projSargs(d *syntax.FnDecl, s *projScope) {
	var asProj func(e syntax.Expr) syntax.TypeExpr
	asProj = func(e syntax.Expr) syntax.TypeExpr {
		f, ok := e.(*syntax.FieldE)
		if !ok {
			return nil
		}
		var base syntax.TypeExpr
		if v, ok := f.X.(*syntax.VarE); ok {
			if _, isTP := s.params[v.Name]; isTP {
				base = &syntax.TNamed{Pos: v.Pos, Name: v.Name}
			}
		} else {
			base = asProj(f.X)
		}
		if base == nil {
			return nil
		}
		return &syntax.TProj{Pos: base.TPos(), Base: base, Name: f.Field}
	}
	fix := func(sas []syntax.StaticArg) {
		for i, sa := range sas {
			if sa.Ty == nil {
				if t := asProj(sa.Val); t != nil {
					sas[i].Ty, sas[i].Val = t, nil
				}
			}
		}
	}
	walkAll(d, func(e syntax.Expr) {
		switch e := e.(type) {
		case *syntax.CallE:
			fix(e.StaticArgs)
		case *syntax.RecE:
			fix(e.StaticArgs)
		}
	})
}

// walkAll calls f on every expression of d: clauses and body.
func walkAll(d *syntax.FnDecl, f func(syntax.Expr)) {
	for _, l := range [][]syntax.Expr{d.Requires, d.Ensures, d.Decreases} {
		for _, e := range l {
			walkExpr(e, f)
		}
	}
	walkExpr(d.Body, f)
}

// projBound checks a bound on a projection in d's brackets.
func (c *checker) projBound(d *syntax.FnDecl, sp syntax.StaticParam, s *projScope) {
	base, ok := sp.Proj.Base.(*syntax.TNamed)
	if !ok || len(base.TypeArgs) > 0 || len(base.Args) > 0 || base.Name == selfParam {
		errf(sp.Pos, "a bound on an associated type names one of the function's type parameters: 'T.Item: Ord', not '%s'", sp.Name)
	}
	isTP := false
	for _, tp := range d.TypeParams {
		isTP = isTP || tp.Name == base.Name
	}
	if !isTP {
		errf(sp.Pos, "'%s' is not a type parameter of '%s'; a bound on an associated type names one: 'T.Item: Ord'", base.Name, d.Name)
	}
	for _, b := range sp.Bounds {
		if !syntax.BoundNames[b] && !c.isTrait(b) {
			errf(sp.Pos, "unknown bound '%s'; the bounds are Eq, Ord, Copy, Show and traits ('trait %s { ... }')", b, b)
		}
	}
	c.checkProj(sp.Proj, s)
	for _, other := range d.AssocBounds {
		if other.Proj != sp.Proj && other.Proj.Trait == sp.Proj.Trait && other.Proj.Name == sp.Proj.Name && syntax.TypeString(other.Proj.Base) == base.Name && other.Pos.Before(sp.Pos) {
			errf(sp.Pos, "'%s' is bounded twice; join the bounds with '+'", sp.Name)
		}
	}
}

// projTraits are the traits that the base of a projection is bounded
// by (with supertraits): for a type parameter its bounds, for a
// projection its trait's declared bounds and the function's.
func (c *checker) projTraits(base syntax.TypeExpr, s *projScope) ([]string, string) {
	switch b := base.(type) {
	case *syntax.TNamed:
		if bounds, ok := s.params[b.Name]; ok && len(b.TypeArgs) == 0 && len(b.Args) == 0 {
			if b.Name == selfParam && s.impl {
				break
			}
			return c.boundClosure(bounds), b.Name
		}
	case *syntax.TProj:
		c.checkProj(b, s)
		ad := c.assocOf(b.Trait, b.Name)
		bounds := append([]string(nil), ad.Bounds...)
		for _, sp := range s.assoc {
			if sp.Proj.Trait == b.Trait && sp.Proj.Name == b.Name && syntax.TypeString(sp.Proj.Base) == syntax.TypeString(b.Base) {
				bounds = append(bounds, sp.Bounds...)
			}
		}
		return c.boundClosure(bounds), syntax.TypeString(b)
	}
	what := "a type parameter in scope or Self"
	if s.impl {
		what = "one of the impl's type parameters (an impl's binding cannot name Self)"
	}
	throw(diag.Errorf(base.TPos(), "'%s' is not a type parameter, so '%s.…' names no associated type", syntax.TypeString(base), syntax.TypeString(base)).
		Note("an associated type is projected from %s: 'T.Item' where T is bounded by a trait that declares 'type Item;'", what))
	return nil, ""
}

// checkProj checks the projection p in scope s and records its trait.
func (c *checker) checkProj(p *syntax.TProj, s *projScope) {
	traits, base := c.projTraits(p.Base, s)
	var with []string
	for _, t := range traits {
		if c.assocOf(t, p.Name) != nil {
			with = append(with, t)
		}
	}
	if p.Explicit {
		if !c.isTrait(p.Trait) {
			errf(p.Pos, "unknown trait '%s' in '%s'", p.Trait, syntax.TypeString(p))
		}
		for _, t := range with {
			if t == p.Trait {
				return
			}
		}
		if c.assocOf(p.Trait, p.Name) == nil {
			throw(diag.Errorf(p.Pos, "trait '%s' has no associated type '%s'", p.Trait, p.Name).
				Note("trait '%s' declares %s", p.Trait, assocList(c.traits[p.Trait].decl)))
		}
		errf(p.Pos, "'%s' is not bounded by trait '%s', so '%s' names no type", base, p.Trait, syntax.TypeString(p))
	}
	switch len(with) {
	case 0:
		bounds := "no traits"
		if len(traits) > 0 {
			bounds = strings.Join(traits, " + ")
		}
		throw(diag.Errorf(p.Pos, "'%s' has no associated type '%s'", base, p.Name).
			Note("'%s.%s' names an associated type ('type %s;') of a trait that %s is bounded by; its bounds are %s", base, p.Name, p.Name, base, bounds))
	case 1:
		p.Trait = with[0]
	default:
		throw(diag.Errorf(p.Pos, "'%s.%s' is ambiguous: traits '%s' and '%s' both declare '%s'", base, p.Name, with[0], with[1], p.Name).
			Note("name the trait: '(%s as %s).%s'", base, with[0], p.Name))
	}
}
