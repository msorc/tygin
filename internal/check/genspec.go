package check

import (
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Generic spec fns, lemmas and axioms.
//
// 'spec fn hashmap_at[V: type](keys: arr(int), vals: arr(V), n: int) ->
// arr(V)' is made once per kind of static value, when something uses it:
// int (also nat, the fixed widths, u64, i128 and simple enums, which are
// ints in proofs), bool, real, float, f32 and each extern struct without
// a str. Instances by sort, not by type, because a call inside a formula
// knows only the sorts of its arguments, and because the solver sees
// nothing else.
//
// A spec fn's instance is a SpecDef of its own: its body is converted at
// its types, and one without a body is a solver function with the types in
// its name (none at int, so that a generic spec asks at int what a plain
// one would). A lemma's or an axiom's is an ordinary instance of a generic
// declaration (generic.go): queued, checked and reported like a function's.
//
// A type parameter may stand for a type that has no static value (a str, a
// text, a record, an archetype). Then the clause is dropped in an instance
// of a generic and an error elsewhere, like every clause about untracked
// contents (opaque.go).
//
// Order keeps definitions and proofs well founded. The body of a spec fn
// sees only the spec fns declared before it, also when it is converted
// later, at its instance (SpecDef.order). A lemma's instances share the
// declaration index of the lemma and so its place in the order and its
// recursive group (scc.go).

// registerSpecParams validates the type parameters of a spec fn, a lemma
// or an axiom.
func (c *checker) registerSpecParams(d *syntax.FnDecl) {
	c.checkTypeParams(d)
	kind := kindName(d)
	if d.Opaque {
		throw(diag.Errorf(d.Pos, "an 'opaque spec fn' cannot have type parameters").
			Note("'reveal %s;' could not say which instance it means; drop 'opaque', or leave out the body and state it with an axiom", d.Name))
	}
	isTP := map[string]bool{}
	for _, tp := range d.TypeParams {
		if len(tp.Bounds) > 0 {
			throw(diag.Errorf(tp.Pos, "the type parameter '%s' of a %s takes no bounds", tp.Name, kind).
				Note("write '%s: type': each instance is checked at its type", tp.Name))
		}
		isTP[tp.Name] = true
	}
	found := map[string]bool{}
	for _, p := range d.Params {
		if n := specTypeParam(p.Ty, isTP); n != "" {
			found[n] = true
			continue
		}
		syntax.MapTypes(p.Ty, func(t syntax.TypeExpr) syntax.TypeExpr {
			if n, ok := t.(*syntax.TNamed); ok && isTP[n.Name] {
				errf(p.Pos, "in a %s, the type parameter '%s' is used as '%s', 'arr(%s)', 'arr(arr(%s))' or 'seq(%s)'", kind, n.Name, n.Name, n.Name, n.Name, n.Name)
			}
			return t
		})
	}
	for _, tp := range d.TypeParams {
		if !found[tp.Name] {
			throw(diag.Errorf(tp.Pos, "no parameter of '%s' has the type parameter '%s'", d.Name, tp.Name).
				Note("a call finds the type from its arguments: add a parameter of type '%s' or 'arr(%s)'", tp.Name, tp.Name))
		}
	}
}

// kindName is the word for d in a message.
func kindName(d *syntax.FnDecl) string {
	if d.Kind == syntax.KSpec {
		return "'spec fn'"
	}
	return d.Kind.String()
}

// specTypeParam is the type parameter in the type of a parameter: T in
// 'T', 'arr(T)', 'arr(arr(T))' and 'seq(T)'; "" if there is none there.
func specTypeParam(t syntax.TypeExpr, isTP map[string]bool) string {
	for {
		switch x := t.(type) {
		case *syntax.TArr:
			if x.Len != nil {
				return ""
			}
			t = x.Elem
			continue
		case *syntax.TNamed:
			if x.Name == "seq" && len(x.TypeArgs) == 1 && len(x.Args) == 0 {
				t = x.TypeArgs[0]
				continue
			}
			if isTP[x.Name] && len(x.Args)+len(x.TypeArgs) == 0 {
				return x.Name
			}
		}
		return ""
	}
}

// sortType is the type argument that stands for the sort s.
func sortType(s static.Sort) syntax.TypeExpr {
	switch s {
	case static.SBool:
		return &syntax.TBool{}
	case static.SReal:
		return &syntax.TReal{}
	case static.SFloat, static.SF32:
		return &syntax.TFloat{W32: s == static.SF32}
	}
	if s.IsStruct() {
		return &syntax.TNamed{Name: s.StructName()}
	}
	return &syntax.TInt{}
}

// typeSort is the sort of the static values of type t; ok is false when
// they have none.
func (c *checker) typeSort(t syntax.TypeExpr) (s static.Sort, ok bool) {
	switch t := t.(type) {
	case *syntax.TInt, *syntax.TNat, *syntax.TU64, *syntax.TI128:
		return static.SInt, true
	case *syntax.TBool:
		return static.SBool, true
	case *syntax.TReal:
		return static.SReal, true
	case *syntax.TFloat:
		return floatSort(t.W32), true
	case *syntax.TNamed:
		if _, ok := c.tagElemType(t); ok {
			return static.SInt, true
		}
		return c.structSort(t.Name)
	}
	return 0, false
}

// specArg is an argument of a generic spec fn converted while its type
// arguments were looked for: the term, and a seq's length.
type specArg struct{ val, length static.Term }

// specTypeArgs finds the type arguments of a call of the generic spec fn,
// lemma or axiom d: those written, 'f[T = float](..)', and the rest from
// the sorts of the arguments. It returns the arguments that it converted.
func (c *checker) specTypeArgs(e *syntax.CallE, d *syntax.FnDecl, look lookupFn, implicit implicitFn) ([]static.Sort, []specArg) {
	isTP := map[string]bool{}
	for _, tp := range d.TypeParams {
		isTP[tp.Name] = true
	}
	sorts := map[string]static.Sort{}
	for _, sa := range e.StaticArgs {
		if !isTP[sa.Name] {
			continue
		}
		t := c.explicitTypeArg(sa)
		s, ok := c.typeSort(t)
		if !ok {
			throwIf(true, diag.Errorf(sa.Pos, "'%s' of '%s' cannot be %s: its values have no static value", sa.Name, d.Name, syntax.TypeString(t)).
				Note("in specifications a type parameter stands for an int type, bool, float, f32, a simple enum or an extern struct without a str field"))
		}
		sorts[sa.Name] = s
	}
	args := make([]specArg, len(e.Args))
	for i, a := range e.Args {
		p := d.Params[i]
		tp := specTypeParam(p.Ty, isTP)
		if tp == "" {
			continue
		}
		// arr(T) and seq(T) are one level of contents, arr(arr(T)) two.
		depth, elem := 0, static.Sort(0)
		for t := p.Ty; ; depth++ {
			arr, ok := t.(*syntax.TArr)
			if !ok {
				break
			}
			t = arr.Elem
		}
		var t, n static.Term
		if sq, ok := p.Ty.(*syntax.TNamed); ok && sq.Name == "seq" {
			depth = 1
			if t, n, ok = seqOf(a, look, implicit); !ok {
				throw(seqArgErr(a, d.Name, p.Name))
			}
		} else {
			t = convWhole(a, look, implicit)
		}
		want, given := sorts[tp]
		if given { // the sort is known: bools may be read as ints (boolint.go)
			s := want
			for j := 0; j < depth; j++ {
				s = static.ArrayOf(s)
			}
			if t = coerceTo(t, s, look); s == static.SReal {
				t, _ = asReal(a, t)
			}
		}
		have, level := t.Sort(), 0
		for elem = have; elem.IsArray() || elem.Is2D(); level++ {
			if elem.Is2D() {
				elem = static.CellsOf(elem) // a row is an array, whatever holds it (rowsort.go)
			} else {
				elem = static.ElemOf(elem)
			}
		}
		if level != depth {
			what := "one value"
			if depth > 0 {
				what = "the contents of an " + strings.Repeat("arr(", depth) + tp + strings.Repeat(")", depth)
			}
			throwIf(have.IsArray() || have.Is2D(), diag.Errorf(a.Info().Pos, "'%s' takes %s here, found %s", d.Name, what, have))
		}
		if given && elem != want {
			throwIf(true, diag.Errorf(a.Info().Pos, "the type parameter '%s' of '%s' would be both %s and %s", tp, d.Name, want, elem))
		}
		sorts[tp] = elem
		args[i] = specArg{t, n}
	}
	list := make([]static.Sort, len(d.TypeParams))
	for i, tp := range d.TypeParams {
		list[i] = sorts[tp.Name]
	}
	return list, args
}

// generic reports whether s is the declaration of a generic spec fn, not
// an instance.
func (s *SpecDef) generic() bool { return len(s.Decl.TypeParams) > 0 }

// at is the instance of a generic spec fn for a call at pos.
func (s *SpecDef) at(sorts []static.Sort, pos diag.Pos) *SpecDef {
	c := s.c
	names := make([]string, len(sorts))
	sub := map[string]syntax.TypeExpr{}
	plain := true
	for i, x := range sorts {
		t := sortType(x)
		names[i] = syntax.TypeString(t)
		sub[s.Decl.TypeParams[i].Name] = t
		plain = plain && x == static.SInt
	}
	key := s.Decl.Name + "[" + strings.Join(names, ", ") + "]"
	if v, ok := c.specInsts.Load(key); ok {
		return v.(*SpecDef)
	}
	// Two checks may make an instance at the same time: the two are equal,
	// and the first is kept.
	d := c.inst(s.Decl, sub)
	d.InstPos = pos
	var inst *SpecDef
	func() {
		defer inInstance(&syntax.FnDecl{Name: key, InstPos: pos})
		inst = c.elabSpecAt(d, s.order)
	}()
	if !plain {
		inst.Inst = static.SortsID(sorts)
	}
	v, _ := c.specInsts.LoadOrStore(key, inst)
	return v.(*SpecDef)
}

// specLook is what a name means in the body of a spec fn: its parameters,
// and the spec fns declared before it. (The body of a generic one is
// converted when all of them are known.)
func (c *checker) specLook(names map[string]sym, order int) lookupFn {
	look := c.scoped(names)
	return func(n string) (sym, bool) {
		x, ok := look(n)
		if ok && x.spec != nil && x.spec.order >= order {
			return sym{}, false
		}
		return x, ok
	}
}

// lemmaInstance finds the instance of a generic lemma or axiom for a call.
func (fs *fstate) lemmaInstance(e *syntax.CallE, g *generic) *Sig {
	d := g.decl
	e.Erased = true // also when an instance drops the call (opaque.go)
	if len(e.Args) != len(d.Params) {
		argCount(e, len(d.Params))
	}
	fs.erased++
	defer func() { fs.erased-- }()
	for _, a := range e.Args {
		fs.pure(a)
	}
	sorts, _ := fs.c.specTypeArgs(e, d, fs.look, nil)
	targs := make([]syntax.TypeExpr, len(sorts))
	for i, s := range sorts {
		targs[i] = sortType(s)
	}
	sig := fs.c.instantiate(g, targs, e.Pos, fs.sig)
	e.CName = sig.Decl.CName
	return sig
}

// hasTypeParam reports whether d has a type parameter of this name.
func hasTypeParam(d *syntax.FnDecl, name string) bool {
	for _, tp := range d.TypeParams {
		if tp.Name == name {
			return true
		}
	}
	return false
}
