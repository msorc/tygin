package check

import (
	"fmt"
	"strings"
	"sync/atomic"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// SpecDef is a 'spec fn': a static function usable in requires,
// ensures, asserts, invariants and lemmas. With a body it is a
// definition, expanded at each use (a spec body may only call earlier
// specs, so expansion terminates). Without one it is uninterpreted:
// the solver knows only what axioms and ensures say about it.
type SpecDef struct {
	Decl *syntax.FnDecl
	// Params are the solver's parameters: a 'seq(T)' parameter is two,
	// its contents and its length (Seq[i] for the i-th declared one).
	Params []*static.Var
	Seq    []bool
	Ret    static.Sort
	Body   static.Term // nil: uninterpreted

	// order is its place among the spec fns: a body sees earlier ones.
	// A generic one (genspec.go) only holds its declaration, and c makes
	// its instances; Inst tells their solver functions apart.
	order int
	c     *checker
	Inst  string
}

// apply builds the term for a use of the spec on args.
func (s *SpecDef) apply(args []static.Term) static.Term {
	if s.Body != nil && !s.Decl.Opaque { // an opaque one is a UF; 'reveal' states its definition (hints.go)
		m := map[string]static.Term{}
		for i, p := range s.Params {
			m[p.ID] = args[i]
		}
		return static.AsCall(static.Subst(s.Body, m), s.Decl.Name, s.shownArgs(args))
	}
	return s.uf(args)
}

// shownArgs are the arguments as a call writes them: a seq's contents
// without the length that goes with them.
func (s *SpecDef) shownArgs(args []static.Term) []static.Term {
	var out []static.Term
	i := 0
	for _, seq := range s.Seq {
		out = append(out, args[i])
		i++
		if seq {
			i++
		}
	}
	return out
}

// uf is the uninterpreted function application of the spec on args.
func (s *SpecDef) uf(args []static.Term) static.Term {
	sorts := make([]static.Sort, len(s.Params))
	for i, p := range s.Params {
		sorts[i] = p.S
	}
	name := "spec_" + s.Decl.Name
	if s.Inst != "" {
		name += "!" + s.Inst // '!' is in no Tygin name
	}
	return &static.UF{Name: name, Display: s.Decl.Name, ArgSorts: sorts, Ret: s.Ret, Args: args}
}

// specSort is the sort of a spec fn's (or lemma's) parameter or result
// type: int, bool, a float, a real, a simple enum (its tag, an int), an
// extern struct with a static value, or the contents of an array. Array
// elements may be any of these but a real; rows hold ints or tags.
func (c *checker) specSort(t syntax.TypeExpr, what string) static.Sort {
	switch t := t.(type) {
	case *syntax.TInt:
		if t.Idx == nil {
			return static.SInt
		}
	case *syntax.TBool:
		if t.Idx == nil {
			return static.SBool
		}
	case *syntax.TReal:
		return static.SReal
	case *syntax.TFloat:
		return floatSort(t.W32)
	case *syntax.TNamed:
		if _, ok := c.tagElemType(t); ok {
			return static.SInt
		}
		if s, ok := c.structSort(t.Name); ok && c.isCStruct(t.Name) && len(t.Args) == 0 && len(t.TypeArgs) == 0 {
			return s
		}
	case *syntax.TArr:
		if row, ok := t.Elem.(*syntax.TArr); ok && t.Len == nil && row.Len == nil {
			// The contents of an array of rows (rows.go): rows of ints or
			// simple enums, each with its length at -1.
			if c.specSort(row, what) == static.SArrInt {
				return static.SArr2Int
			}
		}
		if t.Len == nil {
			switch e := t.Elem.(type) {
			case *syntax.TInt:
				if e.Idx == nil {
					return static.SArrInt
				}
			case *syntax.TBool:
				if e.Idx == nil {
					return static.SArrBool
				}
			case *syntax.TFloat:
				return static.ArrayOf(floatSort(e.W32))
			case *syntax.TNamed:
				if _, ok := c.tagElemType(e); ok {
					return static.SArrInt
				}
				if s, ok := c.structSort(e.Name); ok && len(e.Args) == 0 && len(e.TypeArgs) == 0 {
					return static.ArrayOf(s)
				}
			}
		}
	}
	throw(diag.Errorf(t.TPos(), "%s must be plain 'int', 'bool', 'float', 'f32', 'real', a simple enum, an extern struct without a str field, or array contents", what).
		Note("write 'arr(T)' without a length for int, bool, float, f32, a simple enum or such an extern struct").
		Note("for 'arr(arr(T))', T must be int or a simple enum"))
	return 0
}

// seqSort is the contents sort of a 'seq(T)' type (T an int, a bool or
// a simple enum); ok is false for other types.
func (c *checker) seqSort(t syntax.TypeExpr, what string) (static.Sort, bool) {
	n, ok := t.(*syntax.TNamed)
	if !ok || n.Name != "seq" {
		return 0, false
	}
	if len(n.TypeArgs) != 1 || len(n.Args) != 0 {
		errf(n.Pos, "a seq is written seq(T), with T int, bool, float or a simple enum")
	}
	return c.specSort(&syntax.TArr{Pos: n.Pos, Elem: n.TypeArgs[0]}, what+" ('seq(T)')"), true
}

// elabSpec elaborates the declaration of a spec fn, the order-th one.
func (c *checker) elabSpec(d *syntax.FnDecl, order int) *SpecDef {
	if len(d.StaticParams) > 0 {
		throw(diag.Errorf(d.Pos, "a 'spec fn' cannot have index parameters").
			Note("take the index as an ordinary parameter: a spec fn's parameters are static values already"))
	}
	if len(d.Requires) > 0 || len(d.Ensures) > 0 || len(d.Decreases) > 0 {
		errf(d.Pos, "a 'spec fn' has no requires/ensures/decreases; state facts about it with an axiom or lemma")
	}
	if d.Ret == nil || len(d.Ret.Tys) != 1 {
		errf(d.Pos, "a 'spec fn' must return one 'int', 'bool', 'arr(int)' or 'arr(bool)'")
	}
	if d.Opaque && d.Body == nil {
		throw(diag.Errorf(d.Pos, "an 'opaque spec fn' needs a body: 'reveal %s;' states it", d.Name).
			Note("a spec fn without a body is uninterpreted already; drop 'opaque'"))
	}
	if d.Body != nil {
		walkExpr(d.Body, func(x syntax.Expr) {
			if call, ok := x.(*syntax.CallE); ok && callName(call) == d.Name {
				throw(diag.Errorf(call.Pos, "a 'spec fn' body cannot call itself").
					Note("declare '%s' without a body and state its equations as axioms", d.Name))
			}
		})
	}
	if len(d.TypeParams) == 0 {
		return c.elabSpecAt(d, order)
	}
	c.registerSpecParams(d)
	// The sort of the result is known at each instance; a user of the
	// declaration itself only asks whether it is contents.
	sub := map[string]syntax.TypeExpr{}
	for _, tp := range d.TypeParams {
		sub[tp.Name] = &syntax.TInt{}
	}
	shape := c.inst(d, sub)
	shape.Body = nil
	return &SpecDef{Decl: d, Ret: c.elabSpecAt(shape, order).Ret, order: order, c: c}
}

// elabSpecAt elaborates a spec fn that is not generic, or an instance.
func (c *checker) elabSpecAt(d *syntax.FnDecl, order int) *SpecDef {
	s := &SpecDef{Decl: d, order: order, c: c, Ret: c.specSort(d.Ret.Tys[0], "the result of a 'spec fn'")}
	names := map[string]sym{}
	for _, p := range d.Params {
		if _, dup := names[p.Name]; dup {
			errf(p.Pos, "parameter '%s' is declared twice", p.Name)
		}
		if sort, ok := c.seqSort(p.Ty, "a parameter of a 'spec fn'"); ok {
			v := c.freshVar(p.Name, sort)
			n := c.freshVar("len("+p.Name+")", static.SInt)
			s.Params = append(s.Params, v, n)
			s.Seq = append(s.Seq, true)
			names[p.Name] = sym{arrData: v, arrLen: n}
			continue
		}
		v := c.freshVar(p.Name, c.specSort(p.Ty, "a parameter of a 'spec fn'"))
		s.Params = append(s.Params, v)
		s.Seq = append(s.Seq, false)
		if v.S.IsStruct() {
			names[p.Name] = c.recParamSym(structValue(v))
			continue
		}
		names[p.Name] = dataSym(v)
	}
	if d.Body != nil {
		look := c.specLook(names, order)
		if inInstanceOf(d) {
			look = withBoolInt(look) // boolint.go
		}
		t := convWhole(d.Body, look, nil)
		if s.Ret == static.SReal {
			t, _ = asReal(d.Body, t)
		}
		wantSort(d.Body, t, s.Ret)
		s.Body = t
	}
	return s
}

// specCall converts a call to a spec fn inside a static expression.
func specCall(e *syntax.CallE, s *SpecDef, look lookupFn, implicit implicitFn) static.Term {
	if len(e.Args) != len(s.Decl.Params) {
		errf(e.Pos, "'%s' takes %d argument(s), found %d", e.Name, len(s.Decl.Params), len(e.Args))
	}
	for _, sa := range e.StaticArgs {
		if !hasTypeParam(s.Decl, sa.Name) {
			errf(sa.Pos, "'%s' has no type parameter named '%s'", e.Name, sa.Name)
		}
	}
	var known []specArg
	if s.generic() { // genspec.go
		var sorts []static.Sort
		sorts, known = s.c.specTypeArgs(e, s.Decl, look, implicit)
		s = s.at(sorts, e.Pos)
	}
	args := make([]static.Term, 0, len(s.Params))
	for i, a := range e.Args {
		if known != nil && known[i].val != nil {
			args = append(args, known[i].val)
			if s.Seq[i] {
				args = append(args, known[i].length)
			}
			continue
		}
		p := s.Params[len(args)]
		if s.Seq[i] {
			data, n, ok := seqOf(a, look, implicit)
			if !ok {
				throw(seqArgErr(a, e.Name, s.Decl.Params[i].Name))
			}
			wantSort(a, data, p.S)
			args = append(args, data, n)
			continue
		}
		if p.S.IsArray() {
			// Contents of another sort (bool contents for an arr(int)
			// parameter): in an instance of a generic, where the sort comes
			// from a type argument, the clause is dropped (opaque.go).
			t := coerceTo(conv(a, look, implicit), p.S, look) // boolint.go
			if t.Sort().IsArray() && t.Sort() != p.S {
				throwIf(true, diag.Errorf(a.Info().Pos, "'%s' takes the contents of an %s here, found %s", e.Name, p.S, t.Sort()))
			}
			wantSort(a, t, p.S)
			args = append(args, t)
			continue
		}
		if p.S.IsStruct() {
			t := convWhole(a, look, implicit)
			wantSort(a, t, p.S)
			args = append(args, t)
			continue
		}
		args = append(args, convAt(a, look, implicit, p.S))
	}
	return s.apply(args)
}

// seqArgErr is the error for an argument of a 'seq(T)' parameter whose
// length is not known.
func seqArgErr(a syntax.Expr, fn, param string) *diag.Error {
	return diag.Errorf(a.Info().Pos, "'%s' is passed as the seq '%s' of '%s', but its length is not known", format.ExprString(a), param, fn).
		Note("pass a slice a[i..j], an array, old(a), an array field or a seq parameter; plain contents (an 'arr(int)' parameter, a spec fn's result) have no length")
}

var boundCounter atomic.Int64

// boundID names a variable bound by a quantifier. Free variables are
// named "<name>_N" from each check's own counter (freshVar), so a bound
// one must use a character they never contain: "q_N" from this
// process-wide counter once met a program variable named 'q' when
// several programs were checked in one process, and the canonical
// renaming then took a free variable for a bound one.
func boundID() string { return fmt.Sprintf("q!%d", boundCounter.Add(1)) }

// checkerKey is the name a lookup answers with the checker (sym.c), for a
// conversion that needs the program's types. It cannot be a Tygin name.
const checkerKey = "\x00checker"

// bindQuant makes the variables of a quantifier and the lookup of its body.
// A variable ranges over all values of its sort: for a float these are the
// infinities, NaN and every real number, not only the doubles
// (static/float.go: Var.Any).
func bindQuant(e *syntax.QuantE, look lookupFn) ([]*static.Var, lookupFn) {
	k, _ := look(checkerKey)
	c := k.c
	vars := make([]*static.Var, len(e.Vars))
	inner := map[string]sym{}
	for i, n := range e.Vars {
		vars[i] = &static.Var{ID: boundID(), Display: n, S: c.quantSort(e, i)}
		if vars[i].S.IsStruct() {
			inner[n] = c.recParamSym(structValue(vars[i]))
			continue
		}
		inner[n] = sym{term: vars[i]}
	}
	return vars, func(n string) (sym, bool) {
		if s, ok := inner[n]; ok {
			return s, true
		}
		return look(n)
	}
}

// quantSort is the sort of variable i of a quantifier.
func (c *checker) quantSort(e *syntax.QuantE, i int) static.Sort {
	ty := e.Tys[i]
	switch t := ty.(type) {
	case *syntax.TInt:
		if t.Idx == nil {
			return static.SInt
		}
	case *syntax.TBool:
		if t.Idx == nil {
			return static.SBool
		}
	}
	s, ok := c.typeSort(ty) // genspec.go
	if e.Param[i] {
		// T of a generic. At an int type the ints: so does a spec fn's
		// instance, which is made by sort.
		if !ok {
			throwIf(true, diag.Errorf(e.VarPos[i], "'%s' cannot range over %s: its values have no static value", e.Vars[i], syntax.TypeString(ty)))
		}
		return s
	}
	if ok && (s != static.SInt && s != static.SBool) {
		return s
	}
	err := diag.Errorf(ty.TPos(), "a bound variable is an int, a bool, a float, an f32, a real or an extern struct without a str field, not %s", syntax.TypeString(ty))
	if ok {
		err.Note("a quantifier ranges over all ints: write '%s' without a type and its range as a condition, like 'forall k :: 0 <= k && k < 256 ==> ..'", e.Vars[i])
	}
	throw(err)
	return 0
}

// quant converts forall/exists. Bound names shadow outer ones.
func quant(e *syntax.QuantE, look lookupFn, implicit implicitFn) static.Term {
	vars, lookIn := bindQuant(e, look)
	body := conv(e.Body, lookIn, implicit)
	wantSort(e.Body, body, static.SBool)
	q := &static.Quant{All: e.All, Vars: vars, Body: body}
	for _, g := range e.Triggers {
		q.Triggers = append(q.Triggers, trigger(g, vars, lookIn, implicit))
	}
	return q
}

// trigger converts one trigger group '{a[i], f(j)}' of a quantifier
// over vars, and checks that the solver can use it as a pattern.
func trigger(g []syntax.Expr, vars []*static.Var, look lookupFn, implicit implicitFn) []static.Term {
	ts := make([]static.Term, len(g))
	for i, x := range g {
		ts[i] = convWhole(x, look, implicit) // 'forall k {p[k]} :: p[k].x ..'
		if call, ok := x.(*syntax.CallE); ok {
			if _, uf := ts[i].(*static.UF); !uf {
				throw(diag.Errorf(x.Info().Pos, "'%s' cannot be a trigger: a spec fn with a body is replaced by its body at each use", format.ExprString(x)).
					Note("declare it 'opaque spec fn %s' (then 'reveal %s;' where its definition is needed), or use an array read or an uninterpreted spec fn", call.Name, call.Name))
			}
		}
	}
	if why := static.TriggerOK(vars, ts); why != "" {
		if whole, ok := unsliced(g); ok {
			throw(diag.Errorf(g[0].Info().Pos, "this trigger cannot be used: a trigger cannot hold a slice a[i..j]").
				Note("name the whole sequence, here and in the body: {%s}; for a part that does not start at 0, add its start to the index", whole))
		}
		throw(diag.Errorf(g[0].Info().Pos, "this trigger cannot be used: %s", why).
			Note("a trigger lists terms of the body, like 'forall i {a[i]} :: 0 <= i && i < n ==> a[i] > 0': the solver uses the quantifier for each such term it meets, so together they must name every bound variable"))
	}
	return ts
}

// unsliced prints the trigger group g with each slice it reads or passes
// replaced by the sequence it is a part of; ok is false if it has none.
func unsliced(g []syntax.Expr) (string, bool) {
	found := false
	whole := func(e syntax.Expr) syntax.Expr {
		for {
			s, ok := e.(*syntax.SliceE)
			if !ok {
				return e
			}
			e, found = s.Arr, true
		}
	}
	parts := make([]string, len(g))
	for i, x := range g {
		x = syntax.CloneExpr(x)
		walkExpr(x, func(x syntax.Expr) {
			switch x := x.(type) {
			case *syntax.IndexE:
				x.Arr = whole(x.Arr)
			case *syntax.CallE:
				for j := range x.Args {
					x.Args[j] = whole(x.Args[j])
				}
			}
		})
		parts[i] = format.ExprString(x)
	}
	return strings.Join(parts, ", "), found
}

// staticOnly converts a static-only expression (a quantifier or a spec
// call) met while inferring, which is allowed only in erased code.
func (fs *fstate) staticOnly(e syntax.Expr, what string) Ty {
	if !fs.ghost && fs.erased == 0 {
		if v := fs.ghostIn(e); v != nil {
			throw(ghostAtRuntime(v.Pos, v.Name))
		}
		throw(diag.Errorf(e.Info().Pos, "%s can only be used in erased code", what).
			Note("use it in requires, ensures, assert, a loop invariant or a lemma"))
	}
	t := convWhole(e, fs.look, nil)
	fs.recordUses(e)
	fs.sliceBounds(e)
	switch {
	case t.Sort().IsStruct():
		return fs.snapElem(t) // an element of a snapshot (structarr.go)
	case t.Sort() == static.SBool:
		return TyBool{t}
	case t.Sort() == static.SReal:
		return TyData{Idx: t}
	case static.IsFloatSort(t.Sort()):
		return TyFloat{t, t.Sort() == static.SF32}
	case t.Sort().IsArray():
		return TyData{Idx: t, Len: lenOf(e, fs.look, nil)}
	case t.Sort().Is2D():
		return TyData{Idx: t} // the contents of an array of rows (rows.go)
	}
	return TyInt{Idx: t}
}

// Slice bounds. A slice a[i..j] of an array (or a seq) of length n is
// meaningful only for 0 <= i <= j <= n; outside that it is still a
// total value (zeros past the end, seg.go), so a wrong bound is not
// unsound: it is a specification that says something else than meant.
// So every slice whose array has a known length is proved in bounds
// where it is written: in erased code under the path facts, in a loop
// invariant at the head (after the invariants before it), in a
// 'requires' or 'ensures' under the whole precondition (and, for
// 'ensures', the postcondition). Inside a formula the guards on the way
// to the slice are assumed (the left side of '&&' and '==>', the
// negated left side of '||', an 'if' condition) and a quantifier's
// variables are universal, so 'forall k :: 0 <= k <= i ==> sorted(a[0..k])'
// asks for 0 <= k <= n only where 0 <= k <= i. Slices of contents
// without a length (a lemma's 'arr(int)' parameter) have no obligation,
// and neither do slices in spec fn bodies (definitions, total).

// sliceGoal is the bounds obligation of one slice.
type sliceGoal struct {
	pos    diag.Pos
	slice  string      // the slice as written
	bounds static.Term // 0 <= i && i <= j && j <= n
	goal   static.Term // bounds under the guards and quantifiers
	ens    bool        // written in an 'ensures': proved under the postcondition
}

// sliceGoals collects the bounds obligations of the slices in e.
func sliceGoals(e syntax.Expr, look lookupFn) []sliceGoal {
	found := false
	walkExpr(e, func(x syntax.Expr) {
		if _, ok := x.(*syntax.SliceE); ok {
			found = true
		}
	})
	if !found {
		return nil
	}
	var out []sliceGoal
	under := func(guards []static.Term, g static.Term) []static.Term {
		return append(guards[:len(guards):len(guards)], g)
	}
	var walk func(e syntax.Expr, look lookupFn, guards []static.Term, bound []*static.Var)
	walk = func(e syntax.Expr, look lookupFn, guards []static.Term, bound []*static.Var) {
		switch e := e.(type) {
		case *syntax.BinE:
			walk(e.L, look, guards, bound)
			switch e.Op {
			case "&&", "==>":
				walk(e.R, look, under(guards, conv(e.L, look, nil)), bound)
			case "||":
				walk(e.R, look, under(guards, static.Not(conv(e.L, look, nil))), bound)
			default:
				walk(e.R, look, guards, bound)
			}
		case *syntax.UnE:
			walk(e.X, look, guards, bound)
		case *syntax.IfE:
			walk(e.Cond, look, guards, bound)
			c := conv(e.Cond, look, nil)
			if t := blockValue(e.Then); t != nil {
				walk(t, look, under(guards, c), bound)
			}
			if el := blockValue(e.Else); el != nil {
				walk(el, look, under(guards, static.Not(c)), bound)
			}
		case *syntax.QuantE:
			vars, ilook := bindQuant(e, look)
			// 'forall' and 'exists' alike: the slice must make sense
			// for every value its guards allow.
			walk(e.Body, ilook, guards, append(bound[:len(bound):len(bound)], vars...))
		case *syntax.CallE:
			for _, a := range e.Args {
				walk(a, look, guards, bound)
			}
		case *syntax.IndexE:
			walk(e.Arr, look, guards, bound)
			walk(e.Idx, look, guards, bound)
		case *syntax.UpdE:
			walk(e.Arr, look, guards, bound)
			walk(e.Idx, look, guards, bound)
			walk(e.Val, look, guards, bound)
		case *syntax.SliceE:
			walk(e.Arr, look, guards, bound)
			walk(e.Lo, look, guards, bound)
			walk(e.Hi, look, guards, bound)
			n := lenOf(e.Arr, look, nil)
			if n == nil {
				return // contents without a length: nothing to check against
			}
			lo := conv(e.Lo, look, nil)
			hi := conv(e.Hi, look, nil)
			b := static.And(static.Bin("<=", static.Int(0), lo), static.Bin("<=", lo, hi), static.Bin("<=", hi, n))
			g := static.Implies(static.And(guards...), b)
			if len(bound) > 0 {
				g = &static.Quant{All: true, Vars: bound, Body: g}
			}
			out = append(out, sliceGoal{pos: e.Arr.Info().Pos, slice: format.ExprString(e), bounds: b, goal: g})
		}
	}
	walk(e, look, nil, nil)
	return out
}

// proveSlice proves one slice's bounds.
func (fs *fstate) proveSlice(g sliceGoal, goal static.Term) {
	fs.proveWhy(goal, g.pos, fmt.Sprintf("the slice '%s' may be out of bounds", g.slice), &failure{shown: g.bounds.String()},
		"a slice a[i..j] needs 0 <= i <= j <= len(a); state the bounds first (in 'requires', the loop invariant or an 'if')")
}

// sliceBounds proves the bounds of the slices in an erased expression
// e, under the current path facts.
func (fs *fstate) sliceBounds(e syntax.Expr) {
	for _, g := range sliceGoals(e, fs.look) {
		fs.proveSlice(g, g.goal)
	}
}

// sigSlices proves the bounds of the slices in the signature's
// 'requires' (under the precondition) and 'ensures' (under the
// postcondition too), at the start of the body.
func (fs *fstate) sigSlices() {
	for _, g := range fs.sig.Slices {
		goal := g.goal
		if g.ens {
			goal = static.Implies(static.And(fs.sig.Ens...), goal)
		}
		fs.proveSlice(g, goal)
	}
}
