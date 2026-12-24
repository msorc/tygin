package check

import (
	"fmt"
	"hash/fnv"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/syntax"
)

// Generic impls: 'impl[T: Hash] Hash for option[T] { ... }'.
//
// The impl's type is a pattern: a generic type applied to the impl's
// type parameters (and other types). Its methods are templates, like
// generic functions: each stays in prog.Decls (so it is one node of the
// call graph, and its instances share its index and recursive group)
// with the impl's parameters as its TypeParams, and is never compiled
// itself. A type the pattern covers has the trait when the parameters'
// bindings satisfy their bounds (genImplBounds); a call of a method on
// such a type instantiates the impl's method for it (implInstance), and
// that instance is checked like an impl method, refinement included.
//
// Each generic impl is also checked once on its own (checkGenericImpls),
// with archetypes for its parameters, like a bounded generic function;
// the concrete instances' errors at the same places are not repeated.
//
// Coherence: no two impls of a trait may cover one type. Two patterns
// overlap when they unify (bounds are not considered), and a concrete
// impl overlaps a generic one its type matches.

// withTraitMethods is every function of prog, followed by the trait
// methods (whose default bodies are desugared and scanned like bodies).
func withTraitMethods(prog *syntax.Program) []*syntax.FnDecl {
	out := append([]*syntax.FnDecl(nil), prog.Decls...)
	for _, td := range prog.Traits {
		out = append(out, td.Methods...)
	}
	return out
}

// genImpl is one generic impl block.
type genImpl struct {
	trait    string
	params   []syntax.StaticParam
	pattern  syntax.TypeExpr // the type as written: option[T]
	pos      diag.Pos        // of the type
	label    string          // names the archetypes: T@impl1
	fns      map[string]*generic
	defaults map[string]bool // methods copied from the trait's defaults
}

// vars are the impl's type parameters.
func (gi *genImpl) vars() map[string]bool {
	m := map[string]bool{}
	for _, tp := range gi.params {
		m[tp.Name] = true
	}
	return m
}

// display is how messages name the impl.
func (gi *genImpl) display() string {
	return "impl[" + paramsText(gi.params) + "] " + gi.trait + " for " + syntax.TypeString(gi.pattern)
}

func paramsText(sps []syntax.StaticParam) string {
	var out []string
	for _, sp := range sps {
		bs := make([]string, len(sp.Bounds))
		for i, b := range sp.Bounds { // 'B: Iter[Item = A.Item]'
			bs[i] = b + syntax.EqsString(b, sp.Eqs, format.TypeString)
		}
		out = append(out, boundsText(sp.Name, bs))
	}
	return strings.Join(out, ", ")
}

// registerGenImpl checks a method of a generic impl and makes it a
// template named 'm[option[T]]' in place of prog.Decls[i].
func (c *checker) registerGenImpl(prog *syntax.Program, i int, d *syntax.FnDecl, full string, dflt bool, byPos map[diag.Pos]*genImpl) {
	gi := c.genImplBlock(d.Trait, d.For, d.ImplParams, byPos)
	if prev := gi.fns[full]; prev != nil {
		throw(diag.Errorf(d.Pos, "'%s' is defined twice in this impl", d.Name).
			Note("first definition at %s", lineRef(d.Pos, prev.decl.Pos)))
	}
	nd := syntax.Instantiate(d, map[string]syntax.TypeExpr{selfParam: d.For})
	nd.TypeParams = syntax.CloneParams(d.ImplParams)
	nd.Name = full + "[" + syntax.TypeString(d.For) + "]"
	if pat := d.For.(*syntax.TNamed); c.genRecs[pat.Name] == nil {
		nd.Owner = "" // only a record's impl may construct it
	}
	prog.Decls[i] = nd
	gi.fns[full] = &generic{nd, i}
	gi.defaults[full] = dflt
}

// genImplBlock is the generic impl 'impl[params] trait for For',
// checked and registered the first time one of its items is seen.
func (c *checker) genImplBlock(trait string, For syntax.TypeExpr, params []syntax.StaticParam, byPos map[diag.Pos]*genImpl) *genImpl {
	d := &syntax.FnDecl{Trait: trait, For: For, ImplParams: params}
	gi := byPos[d.For.TPos()]
	if gi == nil {
		pat, ok := d.For.(*syntax.TNamed)
		if !ok || len(pat.TypeArgs) == 0 || len(pat.Args) > 0 || c.genEnums[pat.Name] == nil && c.genRecs[pat.Name] == nil {
			throw(diag.Errorf(d.For.TPos(), "a generic impl is for a generic type with type arguments, like 'impl[T: Copy] %s for option[T]'", d.Trait).
				Note("'impl[T] %s for T' would cover every type; write an impl for each type instead", d.Trait))
		}
		seen := map[string]bool{}
		for _, tp := range d.ImplParams {
			if seen[tp.Name] {
				errf(tp.Pos, "duplicate type parameter '%s'", tp.Name)
			}
			seen[tp.Name] = true
			if c.declared[tp.Name] != "" || tp.Name == selfParam {
				errf(tp.Pos, "type parameter '%s' hides the type of the same name", tp.Name)
			}
			if !mentionsName(d.For, tp.Name) {
				throw(diag.Errorf(tp.Pos, "type parameter '%s' of the impl does not appear in '%s'", tp.Name, syntax.TypeString(d.For)).
					Note("a call finds the impl from its type, so every parameter must be part of it"))
			}
		}
		n := 0
		for _, l := range c.genImpls {
			n += len(l)
		}
		gi = &genImpl{trait: d.Trait, params: syntax.CloneParams(d.ImplParams), pattern: syntax.CloneType(d.For), pos: d.For.TPos(),
			label: fmt.Sprintf("impl%d", n+1), fns: map[string]*generic{}, defaults: map[string]bool{}}
		byPos[gi.pos] = gi
		c.genImpls[d.Trait] = append(c.genImpls[d.Trait], gi)
	}
	return gi
}

// mentionsName tells whether the type t mentions the type name n.
func mentionsName(t syntax.TypeExpr, n string) bool {
	found := false
	syntax.MapTypes(syntax.CloneType(t), func(x syntax.TypeExpr) syntax.TypeExpr {
		if nm, ok := x.(*syntax.TNamed); ok && nm.Name == n {
			found = true
		}
		return x
	})
	return found
}

// substType replaces the type parameters in sub inside a copy of t.
func substType(t syntax.TypeExpr, sub map[string]syntax.TypeExpr) syntax.TypeExpr {
	return syntax.MapTypes(syntax.CloneType(t), func(x syntax.TypeExpr) syntax.TypeExpr {
		if n, ok := x.(*syntax.TNamed); ok && len(n.TypeArgs) == 0 && len(n.Args) == 0 {
			if r, ok := sub[n.Name]; ok {
				return syntax.CloneType(r)
			}
		}
		return x
	})
}

// instanceOf gives the generic type and the type arguments of the
// instance named n ("option[int]": option, [int]), if it is one.
func (c *checker) instanceOf(n string) (string, []syntax.TypeExpr) {
	var gen string
	var targs map[string]syntax.TypeExpr
	if def, ok := c.enums.get(n); ok && def.Generic != "" {
		gen, targs = def.Generic, def.TypeArgs
	} else if def, ok := c.recs.get(n); ok && def.Generic != "" {
		gen, targs = def.Generic, def.TypeArgs
	} else {
		return "", nil
	}
	var params []syntax.StaticParam
	if ed := c.genEnums[gen]; ed != nil {
		params = ed.TypeParams
	} else if td := c.genRecs[gen]; td != nil {
		params = td.TypeParams
	}
	out := make([]syntax.TypeExpr, len(params))
	for i, tp := range params {
		out[i] = targs[tp.Name]
	}
	return gen, out
}

// matchPat matches the pattern pat (unresolved, with type parameters
// vars) against the resolved type t, extending sub.
func (c *checker) matchPat(pat, t syntax.TypeExpr, vars map[string]bool, sub map[string]syntax.TypeExpr) bool {
	if t == nil {
		return false
	}
	if n, ok := pat.(*syntax.TNamed); ok && len(n.Args) == 0 {
		if len(n.TypeArgs) == 0 && vars[n.Name] {
			if prev, ok := sub[n.Name]; ok {
				return implKey(prev) == implKey(t)
			}
			sub[n.Name] = t
			return true
		}
		if len(n.TypeArgs) > 0 {
			tn, ok := t.(*syntax.TNamed)
			if !ok {
				return false
			}
			gen, args := c.instanceOf(tn.Name)
			if gen != n.Name || len(args) != len(n.TypeArgs) {
				return false
			}
			for i := range args {
				if !c.matchPat(n.TypeArgs[i], args[i], vars, sub) {
					return false
				}
			}
			return true
		}
	}
	return implKey(pat) == implKey(t)
}

// genImplFor finds the generic impl of trait tr that covers the
// (resolved) type t, with its type arguments in parameter order.
func (c *checker) genImplFor(tr string, t syntax.TypeExpr) (*genImpl, []syntax.TypeExpr) {
	for _, gi := range c.genImpls[tr] {
		sub := map[string]syntax.TypeExpr{}
		if !c.matchPat(gi.pattern, t, gi.vars(), sub) {
			continue
		}
		targs := make([]syntax.TypeExpr, len(gi.params))
		for i, tp := range gi.params {
			targs[i] = sub[tp.Name]
		}
		return gi, targs
	}
	return nil, nil
}

// genImplBounds tells whether the type arguments of a generic impl
// satisfy its parameters' bounds, and if not, why.
func (c *checker) genImplBounds(gi *genImpl, targs []syntax.TypeExpr) (bool, string) {
	for i, tp := range gi.params {
		for _, b := range tp.Bounds {
			if ok, why := c.satisfies(targs[i], b); !ok {
				msg := fmt.Sprintf("'%s' (line %d) needs '%s' for %s = %s", gi.display(), gi.pos.Line, b, tp.Name, archDisplay(syntax.TypeString(targs[i])))
				if gi.pos.File != "" {
					msg = fmt.Sprintf("'%s' (%s:%d) needs '%s' for %s = %s", gi.display(), gi.pos.File, gi.pos.Line, b, tp.Name, archDisplay(syntax.TypeString(targs[i])))
				}
				if why != "" {
					msg += ": " + why
				}
				return false, msg
			}
		}
	}
	// Equality constraints ('B: Iter[Item = A.Item]') once every bound
	// holds: the bindings must be the same type. They only decide
	// whether the one impl the pattern picked applies (coherence ignores
	// them, as it does bounds), never which impl it is.
	sub := map[string]syntax.TypeExpr{}
	for i, tp := range gi.params {
		sub[tp.Name] = targs[i]
	}
	for i, tp := range gi.params {
		for _, eq := range tp.Eqs {
			tr := c.eqTrait(eq)
			if tr == "" {
				continue // checkEqDecls reports it
			}
			got := c.project(&syntax.TProj{Pos: gi.pos, Base: targs[i], Trait: tr, Name: eq.Name}, 0)
			want := c.explicitTypeArg(syntax.StaticArg{Ty: syntax.SubstType(eq.Ty, sub, c.resolver(1)), Pos: gi.pos})
			if sameTypeArg(got, want) {
				continue
			}
			where := fmt.Sprintf("line %d", gi.pos.Line)
			if gi.pos.File != "" {
				where = fmt.Sprintf("%s:%d", gi.pos.File, gi.pos.Line)
			}
			return false, fmt.Sprintf("'%s' (%s) needs '%s' for %s = %s: its '%s' is %s, not %s", gi.display(), where, eqText(eq.Bound, tp.Eqs), tp.Name,
				archDisplay(syntax.TypeString(targs[i])), eq.Name, archDisplay(syntax.TypeString(got)), archDisplay(syntax.TypeString(want)))
		}
	}
	return true, ""
}

// implInstance returns the instance of the generic impl's method full
// for the type arguments targs, creating and queueing it the first
// time. root makes the instance that checks the impl on its own (with
// archetypes), whose errors are the declaration's own.
func (c *checker) implInstance(gi *genImpl, full string, targs []syntax.TypeExpr, pos diag.Pos, from *Sig, root bool) *Sig {
	sub := map[string]syntax.TypeExpr{}
	for i, tp := range gi.params {
		sub[tp.Name] = targs[i]
	}
	self := c.resolveType(substType(gi.pattern, sub))
	key := implKey(self)
	name := full + "[" + key + "]"
	c.mu.Lock()
	defer c.mu.Unlock()
	if s, ok := c.insts[name]; ok {
		return s
	}
	g := gi.fns[full]
	growing(g.decl, name, from, pos)
	d := c.inst(g.decl, sub)
	d.Name = name
	h := fnv.New32a()
	h.Write([]byte(name))
	d.CName = fmt.Sprintf("tm_%s_%08x", full, h.Sum32())
	d.InstPos = pos
	markKnown(d) // opaque.go: the impl's own contract
	if root {
		defer archErr()
	} else {
		defer inInstance(d)
	}
	sig := c.elabSig(d, g.index)
	sig.Arch, sig.ArchRoot = isArch(key), root
	sig.from, sig.gen = from, g.decl
	if !gi.defaults[full] { // a default copy has the trait's contract
		t := c.traits[gi.trait].methods[full]
		spec := c.inst(t, map[string]syntax.TypeExpr{selfParam: self})
		spec.Name = full
		c.implSpec[name] = c.elabSig(spec, -1)
	}
	// A call of the trait's method at this type is this instance. A
	// template instance at the same archetype key finds it too, so a
	// recursive call in the impl's own (root) check gets the impl's
	// contract, not only the trait's.
	c.insts[name] = sig
	c.sigs[name] = sig
	c.pending = append(c.pending, sig)
	return sig
}

// checkGenericImpls checks every generic impl once on its own: its
// parameters are archetypes, so only their bounds are known. The type
// must have the trait's supertraits, and each method is checked (and
// proved to refine the trait's contract) as an instance that is never
// compiled.
func (c *checker) checkGenericImpls(guard func(func())) {
	for _, tr := range c.traitNames() {
		def := c.traits[tr]
		for _, gi := range c.genImpls[tr] {
			guard(func() {
				defer archErr()
				targs := make([]syntax.TypeExpr, len(gi.params))
				sub := map[string]syntax.TypeExpr{}
				for i, tp := range gi.params {
					targs[i] = c.newArch(tp, gi.label, "impl "+gi.trait+" for "+syntax.TypeString(gi.pattern))
					sub[tp.Name] = targs[i]
				}
				for i, tp := range gi.params { // 'B: Iter[Item = A.Item]' (assoc.go)
					if def, ok := c.enums.get(targs[i].(*syntax.TNamed).Name); ok && def.Arch != nil {
						def.Arch.eqs, def.Arch.sub = tp.Eqs, sub
					}
				}
				self := c.resolveType(substType(gi.pattern, sub))
				c.needSupers(def, self, gi.pos)
				c.genBindings(gi, sub) // assoc.go
				for _, m := range sortedMethods(def) {
					if gi.fns[m] != nil {
						c.implInstance(gi, m, targs, gi.pos, nil, true)
					}
				}
			})
		}
	}
}

// coherence rejects two impls of one trait that cover the same type.
func (c *checker) coherence(guard func(func())) {
	for _, tr := range c.traitNames() {
		gis := c.genImpls[tr]
		keys := make([]string, 0, len(c.impls[tr]))
		for k := range c.impls[tr] {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		for i, a := range gis {
			guard(func() {
				for _, b := range gis[:i] {
					if both, ok := unifyPats(a.pattern, b.pattern, a.vars(), b.vars()); ok {
						throw(diag.Errorf(a.pos, "the impls of trait '%s' for '%s' and '%s' overlap", tr, syntax.TypeString(b.pattern), syntax.TypeString(a.pattern)).
							Note("both cover '%s' (the other impl is at %s); a type has at most one impl of a trait", both, lineRef(a.pos, b.pos)))
					}
				}
				for _, k := range keys {
					im := c.impls[tr][k]
					if c.matchPat(a.pattern, im.ty, a.vars(), map[string]syntax.TypeExpr{}) {
						at, other := im.pos, a.pos
						if at.Before(other) {
							at, other = other, at
						}
						throw(diag.Errorf(at, "trait '%s' is implemented twice for '%s'", tr, archDisplay(k)).
							Note("'%s' (%s) covers '%s' too; a type has at most one impl of a trait", a.display(), lineRef(at, other), archDisplay(k)))
					}
				}
			})
		}
	}
}

// unifyPats tells whether two impl patterns (with their own type
// parameters) cover a common type, and shows one.
func unifyPats(a, b syntax.TypeExpr, va, vb map[string]bool) (string, bool) {
	vars := map[string]bool{}
	for v := range va {
		vars[v] = true
	}
	ren := map[string]syntax.TypeExpr{}
	for v := range vb {
		ren[v] = &syntax.TNamed{Name: v + "'"}
		vars[v+"'"] = true
	}
	b = substType(b, ren)
	s := map[string]syntax.TypeExpr{}
	if !unify(a, b, vars, s) {
		return "", false
	}
	var full func(t syntax.TypeExpr) syntax.TypeExpr
	full = func(t syntax.TypeExpr) syntax.TypeExpr {
		return syntax.MapTypes(syntax.CloneType(t), func(x syntax.TypeExpr) syntax.TypeExpr {
			if n, ok := x.(*syntax.TNamed); ok && vars[n.Name] {
				if r, ok := s[n.Name]; ok {
					return full(r)
				}
				return &syntax.TNamed{Name: strings.TrimSuffix(n.Name, "'")}
			}
			return x
		})
	}
	return syntax.TypeString(full(a)), true
}

// unify unifies two patterns over the variables vars (first-order, with
// an occurs check), extending s.
func unify(a, b syntax.TypeExpr, vars map[string]bool, s map[string]syntax.TypeExpr) bool {
	walk := func(t syntax.TypeExpr) syntax.TypeExpr {
		for {
			n, ok := t.(*syntax.TNamed)
			if !ok || !vars[n.Name] {
				return t
			}
			r, ok := s[n.Name]
			if !ok {
				return t
			}
			t = r
		}
	}
	a, b = walk(a), walk(b)
	varOf := func(t syntax.TypeExpr) string {
		if n, ok := t.(*syntax.TNamed); ok && vars[n.Name] {
			return n.Name
		}
		return ""
	}
	var occurs func(v string, t syntax.TypeExpr) bool
	occurs = func(v string, t syntax.TypeExpr) bool {
		t = walk(t)
		if varOf(t) == v {
			return true
		}
		if n, ok := t.(*syntax.TNamed); ok {
			for _, x := range n.TypeArgs {
				if occurs(v, x) {
					return true
				}
			}
		}
		return false
	}
	if va := varOf(a); va != "" {
		if va == varOf(b) {
			return true
		}
		if occurs(va, b) {
			return false
		}
		s[va] = b
		return true
	}
	if vb := varOf(b); vb != "" {
		return unify(b, a, vars, s)
	}
	an, aok := a.(*syntax.TNamed)
	bn, bok := b.(*syntax.TNamed)
	if aok && bok && len(an.TypeArgs) > 0 && len(bn.TypeArgs) > 0 {
		if an.Name != bn.Name || len(an.TypeArgs) != len(bn.TypeArgs) {
			return false
		}
		for i := range an.TypeArgs {
			if !unify(an.TypeArgs[i], bn.TypeArgs[i], vars, s) {
				return false
			}
		}
		return true
	}
	if aok && len(an.TypeArgs) > 0 || bok && len(bn.TypeArgs) > 0 {
		return false
	}
	return implKey(a) == implKey(b)
}
