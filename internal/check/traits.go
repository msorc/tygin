package check

import (
	"fmt"
	"hash/fnv"
	"sort"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/syntax"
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

// traitDef is a trait: its declaration and method templates by name.
type traitDef struct {
	decl    *syntax.TraitDecl
	methods map[string]*syntax.FnDecl // templates, by (qualified) name
}

// implDef is 'impl Tr for T': its methods, by the trait's method names.
type implDef struct {
	trait string
	key   string // the type, as a type argument spells it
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
			def := &traitDef{decl: td, methods: map[string]*syntax.FnDecl{}}
			c.traits[td.Name] = def
			for _, d := range td.Methods {
				if prev := c.methodOf[d.Name]; prev != "" {
					errf(d.Pos, "'%s' is already a method of trait '%s'; method names are global, like function names", d.Name, prev)
				}
				if len(d.Decreases) > 0 {
					errf(d.Pos, "a trait method has no 'decreases'; each impl gives its own")
				}
				if !mentionsSelf(d) {
					throw(diag.Errorf(d.Pos, "trait method '%s' must take a 'Self' value", d.Name).
						Note("a call 'f(x)' finds the impl from the type of its 'Self' argument; add a parameter like 'x: &Self'"))
				}
				t := *d
				t.TypeParams = []syntax.StaticParam{{Name: selfParam, Sort: "type", Pos: d.Pos, Bounds: []string{td.Name}}}
				def.methods[d.Name] = &t
				c.methodOf[d.Name] = td.Name
			}
		})
	}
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
	}
	for _, ed := range prog.Enums {
		guard(func() { known(ed.TypeParams) })
	}
	for _, td := range prog.Types {
		guard(func() { known(td.TypeParams) })
	}
}

// mentionsSelf tells whether a parameter type of d mentions Self.
func mentionsSelf(d *syntax.FnDecl) bool {
	found := false
	for _, p := range d.Params {
		syntax.MapTypes(p.Ty, func(x syntax.TypeExpr) syntax.TypeExpr {
			if n, ok := x.(*syntax.TNamed); ok && n.Name == selfParam {
				found = true
			}
			return x
		})
	}
	return found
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
// the qualified trait 'm.Hash' writes 'fn hash', the trait's 'm.hash'.
func qualifiedMethod(trait, name string) string {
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
func (c *checker) registerImpls(prog *syntax.Program, guard func(func())) {
	byPos := map[diag.Pos]*implDef{} // one impl block per position of its type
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
			ty := c.implType(d.For)
			key := syntax.TypeString(ty)
			if d.Kind != syntax.KFn || d.Extern {
				errf(d.Pos, "an impl of trait '%s' holds functions ('fn'), the trait's methods", d.Trait)
			}
			if len(d.TypeParams) > 0 {
				errf(d.Pos, "an impl method cannot have type parameters: the impl is for one type")
			}
			full := qualifiedMethod(d.Trait, d.Name)
			if def.methods[full] == nil {
				throw(diag.Errorf(d.Pos, "'%s' is not a method of trait '%s'", d.Name, d.Trait).
					Note("trait '%s' declares %s", d.Trait, methodList(def)))
			}
			im := byPos[d.For.TPos()]
			if im == nil {
				if prev := c.impls[d.Trait][key]; prev != nil {
					throw(diag.Errorf(d.For.TPos(), "trait '%s' is implemented twice for '%s'", d.Trait, archDisplay(key)).
						Note("the first impl is at %s; a type has at most one impl of a trait", lineRef(d.For.TPos(), prev.pos)))
				}
				im = &implDef{trait: d.Trait, key: key, pos: d.For.TPos(), fns: map[string]*syntax.FnDecl{}}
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
				nd = syntax.Instantiate(d, map[string]syntax.TypeExpr{selfParam: ty})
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
		})
	}
	// Every method of the trait must be there.
	var all []*implDef
	for _, im := range byPos {
		all = append(all, im)
	}
	sort.Slice(all, func(i, j int) bool { return all[i].pos.Before(all[j].pos) })
	for _, im := range all {
		def := c.traits[im.trait]
		var missing []string
		for _, m := range sortedMethods(def) {
			if im.fns[m] == nil {
				missing = append(missing, "'"+bareMethod(m)+"'")
			}
		}
		if len(missing) > 0 {
			guard(func() {
				throw(diag.Errorf(im.pos, "the impl of trait '%s' for '%s' is missing %s", im.trait, archDisplay(im.key), strings.Join(missing, ", ")).
					Note("an impl gives every method the trait declares: %s", methodList(def)))
			})
		}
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
		if ty == nil {
			continue
		}
		guard(func() {
			full := qualifiedMethod(d.Trait, strings.TrimSuffix(d.Name, "["+syntax.TypeString(ty)+"]"))
			t := c.traits[d.Trait].methods[full]
			inst := syntax.Instantiate(t, map[string]syntax.TypeExpr{selfParam: ty})
			inst.Name = full
			c.implSpec[d.Name] = c.elabSig(inst, -1)
		})
	}
}

// implFits checks, at the start of an impl method's body, that its
// contract refines the trait's (see refinesSig).
func (fs *fstate) implFits(sig *Sig) {
	spec := fs.c.implSpec[sig.Decl.Name]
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
// (the call then uses the trait's contract).
func (c *checker) traitImpl(d *syntax.FnDecl, self syntax.TypeExpr) *Sig {
	key := implKey(self)
	if isArch(key) {
		return nil
	}
	im := c.impls[d.Trait][key]
	if im == nil || im.fns[d.Name] == nil {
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
	if c.impls[tr][key] != nil {
		return true, ""
	}
	return false, fmt.Sprintf("there is no 'impl %s for %s'; write one, giving %s", tr, archDisplay(key), methodList(c.traits[tr]))
}

// checkTypeBounds checks the type arguments of a generic type against
// its parameters' bounds (gentype.go).
func (c *checker) checkTypeBounds(name string, params []syntax.StaticParam, args []syntax.TypeExpr, pos diag.Pos) {
	for i, tp := range params {
		for _, b := range tp.Bounds {
			ok, why := c.satisfies(args[i], b)
			if ok {
				continue
			}
			err := diag.Errorf(pos, "type '%s' does not satisfy '%s' required by type '%s'", archDisplay(syntax.TypeString(args[i])), b, name).
				Note("'%s' declares [%s] at %s", name, boundsText(tp.Name, tp.Bounds), lineRef(pos, tp.Pos))
			if why != "" {
				err = err.Note("%s", why)
			}
			throw(err)
		}
	}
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
	sort.Strings(out)
	return out
}

// copied tells whether values of the (resolved) type t are copied, not
// borrowed: '&t' then means t (elabSig).
func (c *checker) copied(t syntax.TypeExpr) bool {
	switch t := t.(type) {
	case *syntax.TInt, *syntax.TNat, *syntax.TBool, *syntax.TStr, *syntax.TFloat, *syntax.TUnit, *syntax.TFn:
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
