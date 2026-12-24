package check

import (
	"fmt"
	"hash/fnv"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Generic functions are checked by monomorphization: each distinct list
// of type arguments produces a copy of the declaration with the
// parameters substituted, which is then elaborated and checked like any
// other function (and compiled to its own C function). Proofs and
// linearity are therefore verified for every concrete type, and a
// generic body that is never used is never checked.

type generic struct {
	decl  *syntax.FnDecl
	index int
}

// registerGeneric validates a generic declaration's type parameters.
func (c *checker) registerGeneric(d *syntax.FnDecl, index int) {
	if d.Name == "main" {
		errf(d.Pos, "'main' cannot be generic")
	}
	if d.Kind != syntax.KFn {
		c.registerSpecParams(d) // genspec.go
		// An instance has a name of its own, so checkDecl cannot see this.
		if d.Kind == syntax.KLemma && len(d.Decreases) == 0 && callsSelf(d.Body, d.Name) {
			errf(d.Pos, "recursive lemma '%s' needs a 'decreases' clause to show it terminates", d.Name)
		}
	} else {
		c.checkTypeParams(d)
	}
	c.generics[d.Name] = &generic{d, index}
}

// checkTypeParams checks the names of d's type parameters.
func (c *checker) checkTypeParams(d *syntax.FnDecl) {
	seen := map[string]bool{}
	for _, tp := range d.TypeParams {
		if seen[tp.Name] {
			errf(tp.Pos, "duplicate type parameter '%s'", tp.Name)
		}
		seen[tp.Name] = true
		if c.declared[tp.Name] != "" {
			errf(tp.Pos, "type parameter '%s' hides the type of the same name", tp.Name)
		}
	}
	for _, sp := range d.StaticParams {
		if seen[sp.Name] {
			errf(sp.Pos, "'%s' is both a type parameter and a static parameter", sp.Name)
		}
	}
}

// typeArg turns the type of an argument into a type argument. Type
// arguments carry no indices: an int(5) passed as T makes T = int.
func typeArg(t Ty) (syntax.TypeExpr, bool) {
	switch t := t.(type) {
	case TyInt:
		return &syntax.TInt{}, true
	case TyBool:
		return &syntax.TBool{}, true
	case TyStr:
		return &syntax.TStr{}, true
	case TyFloat:
		return &syntax.TFloat{W32: t.W32}, true
	case TyU64:
		return &syntax.TU64{}, true
	case TyI128:
		return &syntax.TI128{}, true
	case TyUnit:
		return &syntax.TUnit{}, true
	case TyEnum:
		return &syntax.TNamed{Name: t.Name}, true
	case TyRec:
		return &syntax.TNamed{Name: t.Name}, true
	case TyArr:
		if t.Elem == textElem { // a text, of any length
			return &syntax.TNamed{Name: "text"}, true
		}
		return &syntax.TArr{Elem: elemTypeArg(t.Elem)}, true // arr(int): any length
	case TyFn:
		return fnTypeArg(t.syn), true
	case TyChan:
		name := "receiver"
		if t.Send {
			name = "sender"
		}
		if t.Task {
			name = "task"
		}
		return &syntax.TNamed{Name: name, TypeArgs: []syntax.TypeExpr{msgTypeArg(t)}}, true
	case TyTup: // each part
		parts := make([]syntax.TypeExpr, len(t.Elems))
		for i, e := range t.Elems {
			p, ok := typeArg(e)
			if !ok {
				return nil, false
			}
			parts[i] = p
		}
		return &syntax.TTuple{Elems: parts}, true
	}
	return nil, false
}

func elemTypeArg(e Elem) syntax.TypeExpr {
	switch e.Kind {
	case syntax.RBool:
		return &syntax.TBool{}
	case syntax.RStr:
		return &syntax.TStr{}
	case syntax.RFloat, syntax.RF32:
		return &syntax.TFloat{W32: e.Kind == syntax.RF32}
	case syntax.RU64:
		return &syntax.TU64{}
	case syntax.RI128:
		return &syntax.TI128{}
	case syntax.REnum, syntax.RRec:
		return &syntax.TNamed{Name: e.Name}
	case syntax.RArr: // a row: a text or an array without its length
		if e == textItem {
			return &syntax.TNamed{Name: "text"}
		}
		return &syntax.TArr{Elem: elemTypeArg(innerOf(e))}
	case syntax.RTup: // tuparr.go
		ps := tupParts(e)
		parts := make([]syntax.TypeExpr, len(ps))
		for i, p := range ps {
			parts[i] = elemTypeArg(p)
		}
		return &syntax.TTuple{Elems: parts}
	}
	if w := fixedElem(e); w != "" {
		return &syntax.TNat{Fixed: w}
	}
	return &syntax.TInt{}
}

// elemTypeArgFor is the type argument for elements el of an array or
// a channel: a function type's comes from its key (fnTypeArg).
func (c *checker) elemTypeArgFor(el Elem, pos diag.Pos) syntax.TypeExpr {
	if el.Kind == syntax.RFn {
		v, ok := c.fnWants.Load(el.Name)
		if !ok {
			panic("check: unknown function element type " + el.Name)
		}
		return fnTypeArg(v.(TyFn).syn)
	}
	if el.Kind == syntax.RTup { // parts may be function types
		ps := tupParts(el)
		parts := make([]syntax.TypeExpr, len(ps))
		for i, p := range ps {
			parts[i] = c.elemTypeArgFor(p, pos)
		}
		return &syntax.TTuple{Elems: parts}
	}
	return elemTypeArg(el)
}

// elemTypeArgOf reads the element type of arr_empty[T = ...] or
// channel[T = ...]: a type argument, or any function type (an array or
// a channel holds one with a contract too).
func (c *checker) elemTypeArgOf(sa syntax.StaticArg) syntax.TypeExpr {
	if f, ok := sa.Ty.(*syntax.TFn); ok {
		return c.resolveType(syntax.CloneType(f))
	}
	return c.explicitTypeArg(sa)
}

// explicitTypeArg reads 'T = int' or 'T = State' from a call.
func (c *checker) explicitTypeArg(sa syntax.StaticArg) syntax.TypeExpr {
	t := sa.Ty
	if ix, ok := sa.Val.(*syntax.IndexE); t == nil && ok {
		// 'T = option[U]' with U a name parses as an index expression.
		if g := syntax.IndexAsType(ix, nil); g != nil {
			return c.explicitTypeArg(syntax.StaticArg{Name: sa.Name, Ty: g, Pos: sa.Pos})
		}
	}
	if t == nil {
		v, ok := sa.Val.(*syntax.VarE)
		if !ok {
			errf(sa.Pos, "'%s' is a type parameter: give it a type, like %s = int", sa.Name, sa.Name)
		}
		t = syntax.WordType(v)
	}
	switch t := t.(type) {
	case *syntax.TProj: // an associated type (assoc.go): what it names
		return c.explicitTypeArg(syntax.StaticArg{Ty: c.resolveType(t), Pos: sa.Pos})
	case *syntax.TInt:
		if t.Idx == nil {
			return t
		}
	case *syntax.TBool:
		if t.Idx == nil {
			return t
		}
	case *syntax.TNat, *syntax.TStr, *syntax.TFloat, *syntax.TUnit, *syntax.TU64, *syntax.TI128:
		return t
	case *syntax.TFn: // T = own fn(int) -> int
		a := fnTypeArg(c.resolveType(syntax.CloneType(t)).(*syntax.TFn))
		c.fnType(a) // known by its key from now on (elements, wants)
		return a
	case *syntax.TArr:
		if t.Len == nil { // arr(int): an array of any length
			t = c.resolveType(t).(*syntax.TArr) // first: the element may be an instance, arr(vec[int])
			c.arrElemOf(t.Elem)
			return t
		}
	case *syntax.TTuple: // (int, text): each part a type argument
		parts := make([]syntax.TypeExpr, len(t.Elems))
		for i, e := range t.Elems {
			if _, isRef := e.(*syntax.TRef); isRef {
				errf(e.TPos(), "a part of a tuple cannot be borrowed: a tuple holds its parts")
			}
			parts[i] = c.explicitTypeArg(syntax.StaticArg{Ty: e, Pos: e.TPos()})
		}
		return &syntax.TTuple{Pos: t.Pos, Elems: parts}
	case *syntax.TNamed:
		if len(t.TypeArgs) > 0 && len(t.Args) == 0 {
			return c.resolveType(t)
		}
		if c.externs[t.Name] != nil {
			errf(t.Pos, "the extern type '%s' cannot be a type argument; wrap it in a record", t.Name)
		}
		if syntax.IsDyn(t.Name) {
			return c.resolveType(t) // dyn.go
		}
		if isTextType(t) {
			return t
		}
		// A type parameter's archetype (T@f) is known, and so is a generic
		// type's instance substituted for T (arr_empty[T = K] at K =
		// option[int]).
		_, isEnum := c.enums.get(t.Name)
		_, isRec := c.recs.get(t.Name)
		if c.declared[t.Name] == "" && !(isEnum && strings.Contains(t.Name, "@")) && !((isEnum || isRec) && strings.Contains(t.Name, "[")) {
			errf(t.Pos, "unknown type '%s'", t.Name)
		}
		if len(t.Args) == 0 {
			return c.resolveType(t)
		}
	}
	errf(sa.Pos, "a type argument is a plain type without indices: int, nat, u8 (or another fixed-width int), float, bool, str, unit, an enum, a record, text, arr(T) or a function type")
	return nil
}

// argOf is the type t expects of a value as a type argument (nil: none
// fits), for expect.arg.
func argOf(t Ty) syntax.TypeExpr {
	if a, ok := typeArg(t); ok {
		return a
	}
	return nil
}

// annotArg is an annotation (resolved) as a type argument, without its
// indices ('int(0)' is int, 'text(n)' text, 'arr(int, n)' arr(int)), or
// nil when it is not one (a tuple).
func (c *checker) annotArg(t syntax.TypeExpr) (out syntax.TypeExpr) {
	var a syntax.TypeExpr
	switch t := t.(type) {
	case *syntax.TInt:
		a = &syntax.TInt{Pos: t.Pos}
	case *syntax.TBool:
		a = &syntax.TBool{Pos: t.Pos}
	case *syntax.TArr:
		a = &syntax.TArr{Pos: t.Pos, Elem: t.Elem}
	case *syntax.TNamed:
		if isTextType(t) {
			return &syntax.TNamed{Pos: t.Pos, Name: "text"}
		}
		a = &syntax.TNamed{Pos: t.Pos, Name: t.Name, TypeArgs: t.TypeArgs}
	case *syntax.TNat, *syntax.TStr, *syntax.TFloat, *syntax.TUnit, *syntax.TU64, *syntax.TI128, *syntax.TFn:
		a = t
	default:
		return nil
	}
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(fail); !ok {
				panic(r)
			}
			out = nil // not a type argument: the annotation's own check reports it
		}
	}()
	return c.explicitTypeArg(syntax.StaticArg{Ty: a, Pos: t.TPos()})
}

// tupleFits reports whether te is the tuple type prev but for parts that are
// an int in te and a nat or a fixed width in prev.
func tupleFits(prev, te syntax.TypeExpr) bool {
	p, ok := prev.(*syntax.TTuple)
	t, ok2 := te.(*syntax.TTuple)
	if !ok || !ok2 || len(p.Elems) != len(t.Elems) {
		return false
	}
	for i := range p.Elems {
		_, nat := p.Elems[i].(*syntax.TNat)
		_, isInt := t.Elems[i].(*syntax.TInt)
		if !(nat && isInt) && !tupleFits(p.Elems[i], t.Elems[i]) && syntax.TypeString(p.Elems[i]) != syntax.TypeString(t.Elems[i]) {
			return false
		}
	}
	return true
}

// wideType reports whether t is u64 or i128.
func wideType(t syntax.TypeExpr) bool {
	switch t.(type) {
	case *syntax.TU64, *syntax.TI128:
		return true
	}
	return false
}

// bindTypeArgs matches a parameter's surface type against the
// argument's type to find the type parameters it mentions.
func (c *checker) bindTypeArgs(pt syntax.TypeExpr, got Ty, isTP map[string]bool, out map[string]syntax.TypeExpr, pos diag.Pos, fn string) {
	record := func(name string, te syntax.TypeExpr) {
		// A scalar value is an int whatever its declared width, so an int
		// fits a nat or u8 found elsewhere (an explicit T = u8, an
		// arr(u8)): the instance's parameter types prove the range.
		prev, ok := out[name]
		_, prevNat := prev.(*syntax.TNat)
		_, isNat := te.(*syntax.TNat)
		if ok && prevNat && syntax.TypeString(te) == "int" {
			return
		}
		// A constant int fits a u64 or an i128 too (u64.go: asU64; a
		// non-constant int argument is then rejected where the parameter
		// is).
		if ok && wideType(prev) && syntax.TypeString(te) == "int" {
			return
		}
		if ok && wideType(te) && syntax.TypeString(prev) == "int" {
			out[name] = te
			return
		}
		if ok && isNat && syntax.TypeString(prev) == "int" {
			out[name] = te
			return
		}
		if ok && tupleFits(prev, te) { // the same for the parts of a tuple
			return
		}
		if ok && syntax.TypeString(prev) != syntax.TypeString(te) {
			err := diag.Errorf(pos, "type parameter '%s' of '%s' would be both %s and %s", name, fn, syntax.TypeString(prev), syntax.TypeString(te))
			if a, b := syntax.TypeString(prev), syntax.TypeString(te); a == "text" && b == "str" || a == "str" && b == "text" {
				err.Note("a parameter of type '%s' takes a str as a str; only a '&text' parameter borrows one as a text. Make a text of it: text_of(s)", name)
			}
			throw(err)
		}
		out[name] = te
	}
	switch pt := pt.(type) {
	case *syntax.TRef:
		c.bindTypeArgs(pt.Inner, got, isTP, out, pos, fn)
	case *syntax.TNamed:
		if ch, ok := got.(TyChan); ok && len(pt.TypeArgs) == 1 && (pt.Name == "sender" || pt.Name == "receiver" || pt.Name == "task") {
			if n, ok := pt.TypeArgs[0].(*syntax.TNamed); ok && isTP[n.Name] && !ch.Arr && ch.Elem != unitElem {
				record(n.Name, c.elemTypeArgFor(ch.Elem, pos))
			}
			return
		}
		if len(pt.TypeArgs) > 0 { // option[T] against option[int]
			if te, ok := typeArg(got); ok {
				if n, ok := te.(*syntax.TNamed); ok {
					c.bindNamed(pt, n.Name, isTP, record)
				}
			}
			return
		}
		if isTP[pt.Name] {
			te, ok := typeArg(got)
			if !ok {
				errf(pos, "cannot pass %s as type parameter '%s' of '%s'; type parameters stand for int, bool, str, unit, enums, records, texts, arrays and function types", shape(got), pt.Name, fn)
			}
			record(pt.Name, te)
		}
	case *syntax.TArr:
		if a, ok := got.(TyArr); ok {
			if n, ok := pt.Elem.(*syntax.TNamed); ok && isTP[n.Name] {
				record(n.Name, c.elemTypeArgFor(a.Elem, pos))
			}
		}
	case *syntax.TTuple:
		if tup, ok := got.(TyTup); ok && len(tup.Elems) == len(pt.Elems) {
			for i, e := range pt.Elems {
				c.bindTypeArgs(e, tup.Elems[i], isTP, out, pos, fn)
			}
		}
	case *syntax.TFn:
		// fn(T) -> T against a function value's type.
		f, ok := got.(TyFn)
		if !ok || len(f.syn.Params) != len(pt.Params) {
			return
		}
		gs := c.fnSig(f)
		for i, p := range pt.Params {
			c.bindTypeArgs(p.Ty, gs.Params[i].Ty, isTP, out, pos, fn)
		}
		if pt.Ret != nil && len(pt.Ret.Tys) == 1 {
			c.bindTypeArgs(pt.Ret.Tys[0], gs.RetTy, isTP, out, pos, fn)
		}
	}
}

// instantiate returns the signature of gen applied to targs, creating
// and queueing the instance the first time. from is the function whose
// body needs it (nil: none).
func (c *checker) instantiate(g *generic, targs []syntax.TypeExpr, pos diag.Pos, from *Sig) (sig *Sig) {
	return c.instantiateAs(g, targs, pos, from, false)
}

// instantiateAs is instantiate; root makes the instance that checks a
// bounded generic against its bounds (bounds.go), whose errors are the
// declaration's own.
func (c *checker) instantiateAs(g *generic, targs []syntax.TypeExpr, pos diag.Pos, from *Sig, root bool) (sig *Sig) {
	names := make([]string, len(targs))
	sub := map[string]syntax.TypeExpr{}
	arch := false
	for i, t := range targs {
		names[i] = syntax.TypeString(t)
		sub[g.decl.TypeParams[i].Name] = t
		arch = arch || isArch(names[i])
	}
	key := g.decl.Name + "[" + strings.Join(names, ", ") + "]"
	c.mu.Lock()
	defer c.mu.Unlock()
	if s, ok := c.insts[key]; ok {
		return s
	}
	growing(g.decl, key, from, pos)
	d := c.inst(g.decl, sub)
	d.Name = key
	// Named from the key, so the C output does not depend on the order
	// in which parallel checking reached the instances.
	h := fnv.New32a()
	h.Write([]byte(key))
	d.CName = fmt.Sprintf("ti_%s_%08x", g.decl.Name, h.Sum32())
	d.InstPos = pos
	if g.decl.Trait == "" {
		markKnown(d) // opaque.go
	}
	if root {
		defer archErr()
	} else {
		defer inInstance(d)
	}
	sig = c.elabSig(d, g.index)
	sig.Arch, sig.ArchRoot = arch, root
	sig.from, sig.gen = from, g.decl
	// Indices flow through T: the instance states which inputs its
	// results are, before its own 'ensures' (see passthru.go).
	if pt := c.passThrough(g, sig); len(pt) > 0 {
		off := len(sig.Ens) - len(sig.EnsPos)
		ens := append(append(append([]static.Term{}, sig.Ens[:off]...), pt...), sig.Ens[off:]...)
		sig.Ens, sig.Inferred = ens, len(pt)
	}
	c.insts[key] = sig
	c.sigs[key] = sig
	c.pending = append(c.pending, sig)
	return sig
}

// maxGrowth is how many times a generic may need a larger instance of
// itself. In a generic that is checked per instance nothing ends such a
// chain but a trait whose impls differ, and then each step needs a type of
// its own.
const maxGrowth = 8

// growing rejects the instance name of the generic d, needed at pos by
// from, when it ends a chain of ever larger instances of d: 'f(Some(x))'
// in f[T] needs f[option[T]], which needs f[option[option[T]]], and so on
// without end, whatever the program does at run time.
func growing(d *syntax.FnDecl, name string, from *Sig, pos diag.Pos) {
	size := typeSize(name)
	n := 0
	for s := from; s != nil; s = s.from {
		if s.gen == d && typeSize(s.Decl.Name) < size {
			size = typeSize(s.Decl.Name)
			n++
		}
	}
	if n < maxGrowth {
		return
	}
	throw(diag.Errorf(pos, "'%s' "+growingMsg, d.Name).
		Note("each instance of a generic is compiled on its own, so calling it at a type that holds its own type parameter, like 'option[T]' in a function of T, never ends").
		Note("call it at the same types, or keep the growing part in a value: a recursive enum or an array"))
}

const growingMsg = "needs itself at ever larger types"

// typeSize counts the types written in an instance's name.
func typeSize(name string) int {
	return strings.Count(name, "[") + strings.Count(name, "(") + strings.Count(name, ",")
}

// inInstance adds the instance to an error raised while elaborating or
// checking it: the positions point into the generic declaration.
func inInstance(d *syntax.FnDecl) {
	if r := recover(); r != nil {
		if fl, ok := r.(fail); ok {
			fl.err.Note("in '%s', needed at %s", d.Name, posRef(fl.err.Pos, d.InstPos))
			archClean(fl.err)
		}
		panic(r)
	}
}

// archErr shows archetypes by their names in an error raised while
// elaborating a bounded generic's own check.
func archErr() {
	if r := recover(); r != nil {
		if fl, ok := r.(fail); ok {
			archClean(fl.err)
		}
		panic(r)
	}
}

// noteInstance adds inInstance's note to an error found in the body of
// instance d.
func noteInstance(d *syntax.FnDecl, e *diag.Error) {
	defer func() { _ = recover() }()
	defer inInstance(d)
	throw(e)
}

// widthsFromResult gives a type parameter the fixed width that the
// call's expected result has: 'some(x)' where an option[u32] is expected
// is some[T = u32]. A value alone says int whatever its width (typeArg),
// so only parameters found to be int from plain values ('x: T', 'x: &T')
// change; the instance's parameter types then prove the range. A type
// parameter that no argument gives is taken from the result too.
func (fs *fstate) widthsFromResult(d *syntax.FnDecl, tys []Ty, isTP, given map[string]bool, targs map[string]syntax.TypeExpr, want expect) {
	if d.Ret == nil {
		return
	}
	firm := map[string]syntax.TypeExpr{} // found in an array, an option, ...
	for i, p := range d.Params {
		t := p.Ty
		if r, ok := t.(*syntax.TRef); ok {
			t = r.Inner
		}
		if n, ok := t.(*syntax.TNamed); ok && isTP[n.Name] {
			continue
		}
		fs.c.bindTypeArgs(p.Ty, tys[i], isTP, firm, d.Pos, d.Name)
	}
	record := func(name string, te syntax.TypeExpr) {
		if targs[name] == nil {
			targs[name] = te // no argument mentions it: 'slotmap_none()'
			return
		}
		n, fixed := te.(*syntax.TNat)
		have, isInt := targs[name].(*syntax.TInt)
		if fixed && n.Fixed != "" && isInt && have.Idx == nil && firm[name] == nil && !given[name] {
			targs[name] = te
		}
	}
	var walk func(t syntax.TypeExpr, x expect)
	walk = func(t syntax.TypeExpr, x expect) {
		switch t := t.(type) {
		case *syntax.TNamed:
			if len(t.TypeArgs) > 0 {
				fs.c.bindNamed(t, x.name, isTP, record)
			} else if isTP[t.Name] && targs[t.Name] == nil && x.arg != nil {
				targs[t.Name] = x.arg // a bare T that no argument gives: 'let z: int = default();'
			}
		case *syntax.TTuple:
			for i, e := range t.Elems {
				if i < len(x.parts) {
					walk(e, x.parts[i])
				}
			}
		}
	}
	if len(d.Ret.Tys) == 1 {
		walk(d.Ret.Tys[0], want)
	} else if len(d.Ret.Tys) == len(want.parts) {
		for i, t := range d.Ret.Tys {
			walk(t, want.parts[i])
		}
	}
}

// genericCall infers the type arguments of a call to a generic function
// from the arguments' types (computed with argTy) and instantiates it.
func (fs *fstate) genericCall(e *syntax.CallE, g *generic, argTy func(i int, borrow bool, how lending, want expect) Ty) (*Sig, []Ty) {
	d := g.decl
	if fs.ghost {
		errf(e.Pos, "lemmas cannot call runtime function '%s'", e.Name)
	}
	if len(e.Args) != len(d.Params) {
		errf(e.Pos, "'%s' takes %d argument(s), got %d", e.Name, len(d.Params), len(e.Args))
	}
	isTP := map[string]bool{}
	for _, tp := range d.TypeParams {
		isTP[tp.Name] = true
	}
	targs := map[string]syntax.TypeExpr{}
	var rest []syntax.StaticArg
	for _, sa := range e.StaticArgs {
		if isTP[sa.Name] {
			targs[sa.Name] = fs.c.explicitTypeArg(sa)
		} else {
			rest = append(rest, sa)
		}
	}
	e.StaticArgs = rest
	want := fs.expected() // of the call's result
	given := map[string]bool{}
	for n := range targs {
		given[n] = true
	}
	tys := make([]Ty, len(e.Args))
	// Function-typed arguments go last: once the other arguments fixed
	// the type parameters, a named function gets the instance's type
	// (fn(T) -> T as fn(int) -> int) rather than its own plain one.
	for pass := 0; pass < 2; pass++ {
		for i, p := range d.Params {
			_, isFn := p.Ty.(*syntax.TFn)
			if isFn != (pass == 1) {
				continue
			}
			r, ref := p.Ty.(*syntax.TRef)
			// '&T' for a T that turns out copyable (int) is a copy.
			copyOK := false
			how := lending(0)
			if ref {
				n, ok := r.Inner.(*syntax.TNamed)
				_, proj := r.Inner.(*syntax.TProj) // '&I.Item' at Item = int
				copyOK = ok && isTP[n.Name] || proj
				if copyOK {
					how = lendCopy | lendView
				} else if ok && n.Name == "text" {
					how = lendStr | lendView
				} else if _, ok := r.Inner.(*syntax.TArr); ok {
					how = lendView
				}
			}
			want := ""
			if copyOK {
				if n, ok := r.Inner.(*syntax.TNamed); ok {
					if t, ok := targs[n.Name].(*syntax.TI128); ok {
						want = fs.c.typeArgWant(t) // map_has(m, -5), K known from m
					}
				}
			} else if isFn {
				want = fs.c.fnWantIn(p.Ty.(*syntax.TFn), targs, isTP)
			} else if n, ok := p.Ty.(*syntax.TNamed); ok && isTP[n.Name] {
				want = fs.c.typeArgWant(targs[n.Name]) // keep[T = own fn() -> int](|| ..), vec_push(v, -5), vec_push(v, None)
			} else if ok && len(n.TypeArgs) > 0 && len(n.Args) == 0 {
				want = fs.c.knownWant(n, d.TypeParams, targs) // has(m, none()), T known from m
			}
			x := expect{name: want}
			if n, ok := p.Ty.(*syntax.TNamed); ok && isTP[n.Name] {
				x.arg = targs[n.Name] // vec_push(v, default()), T known from v
				x.parts = fs.c.typeArgParts(targs[n.Name])
			}
			tys[i] = argTy(i, ref, how, x)
			fs.c.bindTypeArgs(p.Ty, tys[i], isTP, targs, e.Args[i].Info().Pos, d.Name)
		}
	}
	fs.widthsFromResult(d, tys, isTP, given, targs, want)
	fs.c.eqInfer(d, isTP, targs) // assoc.go: T from 'I: Iter[Item = T]'
	var list []syntax.TypeExpr
	var missing []string
	for _, tp := range d.TypeParams {
		t, ok := targs[tp.Name]
		if !ok {
			missing = append(missing, tp.Name+" = ...")
			continue
		}
		list = append(list, t)
	}
	if len(missing) > 0 && d.Trait != "" && !mentionsSelf(d) {
		// A static trait method: no argument is a Self value.
		m, args := bareMethod(e.Name), "(...)"
		if len(d.Params) == 0 {
			args = "()"
		}
		throw(diag.Errorf(e.Pos, "cannot tell which type's '%s' to call", m).
			Note("'%s' is a method of trait '%s' with no 'Self' argument, so the type comes from the call", m, d.Trait).
			Note("name it, '%s[Self = int]%s', or give the result a type, 'let x: int = %s%s;'", e.Name, args, e.Name, args))
	}
	if len(missing) > 0 {
		throw(diag.Errorf(e.Pos, "cannot infer the type parameter(s) of '%s' from its arguments", e.Name).
			Note("pass them explicitly: %s[%s](...)", e.Name, strings.Join(missing, ", ")))
	}
	fs.c.checkBounds(d, list, e.Pos) // bounds.go
	if d.Trait != "" {
		// A trait method: the impl for Self (traits.go), unless Self is
		// an archetype, which knows only the trait's contract.
		if s := fs.c.traitImpl(d, list[0], e.Pos, fs.sig); s != nil {
			e.CName = s.Decl.CName
			return s, tys
		}
	}
	sig := fs.c.instantiate(g, list, e.Pos, fs.sig)
	e.CName = sig.Decl.CName
	if _, ok := dynTrait(list[0]); ok && d.Trait != "" {
		fs.dynCall(e, d, list[0].(*syntax.TNamed).Name) // dyn.go: through the object's table
	}
	return sig, tys
}
