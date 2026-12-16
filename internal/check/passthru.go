package check

import (
	"fmt"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Indices through type parameters.
//
// A type argument has no index (T = int, not int(5)), so a generic
// signature cannot say how its result relates to its arguments. Instead,
// each generic function gets an inferred postcondition from its body:
// for each result, the inputs it can be, and when. For
//
//	fn unwrap_or[T: type](o: option[T], d: T) -> T = match o { Some(v) => v, None => d }
//
// the summary says "the payload of o, if o is Some; d, if o is None",
// and the instance unwrap_or[int] gets
//
//	ensures (o == Some && result == o.value) || (o == None && result == d)
//
// where o.value is the payload index of option[int] (see promote). So
// unwrap_or(Some(3), 0) is an int(3).
//
// The analysis is syntactic and runs once over the generic declarations,
// before any body is checked, so instances' signatures are complete
// (and deterministic) when callers need them. It is not trusted: the
// summary is an ordinary 'ensures' of every instance, which the
// instance's body must prove. It is built to be provable: a source is
// only a parameter, a payload or field of a parameter, or a value built
// from sources by a constructor, reached through 'let', blocks, 'if',
// 'match' and calls of generic functions with summaries.

// tagAtom is a guard: "parameter p is variant v" (neg: "is not"), or,
// when cond is set, "cond holds" (neg: "does not hold") for a condition
// of an 'if' over parameters (see condOK).
type tagAtom struct {
	p, variant string
	cond       syntax.Expr
	neg        bool
}

func (g tagAtom) key() string {
	if g.cond != nil {
		return fmt.Sprintf("(%s)=%v", exprText(g.cond), !g.neg)
	}
	if g.neg {
		return g.p + "!=" + g.variant
	}
	return g.p + "=" + g.variant
}

type srcKind int

const (
	sParam   srcKind = iota // the parameter p itself
	sPayload                // payload idx of p's variant
	sField                  // record field of p
	sBuilt                  // a value built by a constructor from parts
	sAny                    // anything, but only when the guard holds
)

// src is one value a result can be, under a guard.
type src struct {
	guard   []tagAtom // all must hold; sorted
	kind    srcKind
	p       string
	variant string // sPayload: p's variant; sBuilt: the constructor ("" for a record)
	idx     int    // sPayload: payload position
	field   string // sField
	rec     string // sBuilt record: the type as written
	names   []string
	parts   []val // sBuilt: per payload position, or per record field in names
}

// val is what an expression can be: one of alts, or anything (!ok).
type val struct {
	ok   bool
	alts []src
}

var unknownVal = val{}

const maxAlts = 16

func (s src) key() string {
	var b strings.Builder
	for _, g := range s.guard {
		b.WriteString(g.key() + "&")
	}
	fmt.Fprintf(&b, "%d:%s:%s:%d:%s:%s(", s.kind, s.p, s.variant, s.idx, s.field, s.rec)
	for i, p := range s.parts {
		if i < len(s.names) {
			b.WriteString(s.names[i] + "=")
		}
		b.WriteString(p.key() + ",")
	}
	b.WriteString(")")
	return b.String()
}

func (v val) key() string {
	if !v.ok {
		return "?"
	}
	ks := make([]string, len(v.alts))
	for i, a := range v.alts {
		ks[i] = a.key()
	}
	return "{" + strings.Join(ks, "|") + "}"
}

// union is "a or b". The alternatives are kept sorted and unique.
func union(a, b val) val {
	if !a.ok || !b.ok {
		return unknownVal
	}
	for _, s := range append(append([]src{}, a.alts...), b.alts...) {
		if s.kind == sAny && len(s.guard) == 0 {
			return unknownVal
		}
	}
	seen := map[string]bool{}
	var out []src
	for _, s := range append(append([]src{}, a.alts...), b.alts...) {
		if k := s.key(); !seen[k] {
			seen[k] = true
			out = append(out, s)
		}
	}
	if len(out) > maxAlts {
		return unknownVal
	}
	sort.Slice(out, func(i, j int) bool { return out[i].key() < out[j].key() })
	return val{true, out}
}

func addGuard(s src, gs ...tagAtom) src {
	seen := map[string]bool{}
	var out []tagAtom
	for _, g := range append(append([]tagAtom{}, s.guard...), gs...) {
		if k := g.key(); !seen[k] {
			seen[k] = true
			out = append(out, g)
		}
	}
	sort.Slice(out, func(i, j int) bool { return out[i].key() < out[j].key() })
	// Bounded, so that the fixpoint settles: leaving guards out only
	// weakens a claim.
	var keep []tagAtom
	for _, g := range out {
		if len(g.key()) <= maxGuardText && len(keep) < maxGuards {
			keep = append(keep, g)
		}
	}
	s.guard = keep
	return s
}

const (
	maxGuards    = 4
	maxGuardText = 80
)

// condOK accepts the conditions a guard can state: comparisons and
// arithmetic over literals, variants and parameters still in scope.
// They mean the same as a static expression, and parameters do not
// change, so the condition can be stated about the inputs.
func condOK(e syntax.Expr, env passEnv, isVariant func(string) bool) bool {
	switch e := e.(type) {
	case *syntax.IntE, *syntax.BoolE:
		return true
	case *syntax.VarE:
		if en, ok := env[e.Name]; ok {
			return en.param == e.Name
		}
		return isVariant(e.Name)
	case *syntax.UnE:
		return (e.Op == "!" || e.Op == "-") && condOK(e.X, env, isVariant)
	case *syntax.BinE:
		switch e.Op {
		case "<", "<=", ">", ">=", "==", "!=", "&&", "||", "+", "-":
			return condOK(e.L, env, isVariant) && condOK(e.R, env, isVariant)
		}
	}
	return false
}

// exprText prints a condition accepted by condOK.
func exprText(e syntax.Expr) string {
	switch e := e.(type) {
	case *syntax.IntE:
		return intLit(e).String()
	case *syntax.BoolE:
		return fmt.Sprint(e.Val)
	case *syntax.VarE:
		return e.Name
	case *syntax.UnE:
		return e.Op + "(" + exprText(e.X) + ")"
	case *syntax.BinE:
		return "(" + exprText(e.L) + " " + e.Op + " " + exprText(e.R) + ")"
	}
	return "?"
}

// simpleArgs tells whether every parameter in cond is passed a literal
// or a name.
func simpleArgs(cond syntax.Expr, arg func(string) syntax.Expr) bool {
	ok := true
	walkExpr(cond, func(x syntax.Expr) {
		if v, isVar := x.(*syntax.VarE); isVar {
			switch arg(v.Name).(type) {
			case nil, *syntax.VarE, *syntax.IntE, *syntax.BoolE:
			default:
				ok = false
			}
		}
	})
	return ok
}

// renameCond restates a callee's condition over the call's arguments;
// it fails unless each parameter it uses is passed an expression that
// condOK accepts (over the caller's parameters).
func renameCond(e syntax.Expr, arg func(string) syntax.Expr, env passEnv, isVariant func(string) bool) (syntax.Expr, bool) {
	switch x := e.(type) {
	case *syntax.IntE, *syntax.BoolE:
		return e, true
	case *syntax.VarE:
		a := arg(x.Name)
		if a == nil {
			return e, isVariant(x.Name) // a variant constant
		}
		return a, condOK(a, env, isVariant)
	case *syntax.UnE:
		in, ok := renameCond(x.X, arg, env, isVariant)
		n := *x
		n.X = in
		return &n, ok
	case *syntax.BinE:
		l, ok1 := renameCond(x.L, arg, env, isVariant)
		r, ok2 := renameCond(x.R, arg, env, isVariant)
		n := *x
		n.L, n.R = l, r
		return &n, ok1 && ok2
	}
	return nil, false
}

// guarded is v on a path where gs hold. A path with an unknown result
// still says something: "if gs hold, anything".
func guarded(v val, gs ...tagAtom) val {
	if !v.ok {
		return union(val{true, []src{addGuard(src{kind: sAny}, gs...)}}, val{true, nil})
	}
	out := make([]src, len(v.alts))
	for i, s := range v.alts {
		out[i] = addGuard(s, gs...)
	}
	return union(val{true, out}, val{true, nil})
}

// entry is what a name in scope stands for; param is set while the name
// still means the parameter of that name.
type entry struct {
	v     val
	param string
}

type passEnv map[string]entry

func (e passEnv) copy() passEnv {
	n := make(passEnv, len(e))
	for k, v := range e {
		n[k] = v
	}
	return n
}

type passAn struct {
	c    *checker
	sums map[string][]val // per generic function, per result
	// restrict lists callees whose conditions are restated only over
	// literals and parameters: with any argument expression, recursion
	// can grow them forever (n == 0, n - 1 == 0, ...).
	restrict map[string]bool
}

func unknowns(n int) []val { return make([]val, n) }

// comps is what e can be, as n results (n > 1 for a tuple).
func (a *passAn) comps(e syntax.Expr, env passEnv, n int) []val {
	switch e := e.(type) {
	case *syntax.VarE:
		if n != 1 {
			return unknowns(n)
		}
		if en, ok := env[e.Name]; ok {
			return []val{en.v}
		}
		if a.isVariant(e.Name) {
			return []val{{true, []src{{kind: sBuilt, variant: e.Name}}}}
		}
	case *syntax.TupleE:
		if len(e.Elems) == n {
			out := make([]val, n)
			for i, x := range e.Elems {
				out[i] = a.comps(x, env, 1)[0]
			}
			return out
		}
	case *syntax.BlockE:
		inner := env.copy()
		for _, s := range e.Stmts {
			a.stmt(s, inner)
		}
		if e.Result != nil {
			return a.comps(e.Result, inner, n)
		}
	case *syntax.IfE:
		if e.Else != nil {
			t, f := a.comps(e.Then, env, n), a.comps(e.Else, env, n)
			if condOK(e.Cond, env, a.isVariant) {
				for i := range t {
					t[i] = guarded(t[i], tagAtom{cond: e.Cond})
					f[i] = guarded(f[i], tagAtom{cond: e.Cond, neg: true})
				}
			}
			for i := range t {
				t[i] = union(t[i], f[i])
			}
			return t
		}
	case *syntax.MatchE:
		return a.match(e, env, n)
	case *syntax.CallE:
		return a.call(e, env, n)
	case *syntax.RecE:
		if n == 1 {
			s := src{kind: sBuilt, rec: e.Type}
			for _, f := range e.Fields {
				s.names = append(s.names, f.Name)
				s.parts = append(s.parts, a.comps(f.Val, env, 1)[0])
			}
			return []val{{true, []src{s}}}
		}
	case *syntax.FieldE:
		if x, ok := e.X.(*syntax.VarE); ok && n == 1 {
			if en := env[x.Name]; en.param != "" {
				return []val{{true, []src{{kind: sField, p: en.param, field: e.Field}}}}
			}
		}
	}
	return unknowns(n)
}

func (a *passAn) isVariant(name string) bool {
	return a.c.variants[name] != nil || a.c.genVariants[name] != nil
}

func (a *passAn) stmt(s syntax.Stmt, env passEnv) {
	switch s := s.(type) {
	case *syntax.LetS:
		env[s.Name] = entry{v: a.comps(s.Val, env, 1)[0]}
	case *syntax.LetTupS:
		vs := a.comps(s.Val, env, len(s.Names))
		for i, n := range s.Names {
			env[n] = entry{v: vs[i]}
		}
		for _, sub := range s.Sub {
			if sub != nil {
				a.stmt(sub, env)
			}
		}
	case *syntax.LetRecS:
		p := ""
		if x, ok := s.Val.(*syntax.VarE); ok {
			p = env[x.Name].param
		}
		for _, fp := range s.Fields {
			if p != "" {
				env[fp.Name] = entry{v: val{true, []src{{kind: sField, p: p, field: fp.Field}}}}
			} else {
				env[fp.Name] = entry{}
			}
		}
	case *syntax.VarS:
		env[s.Name] = entry{} // mutable: its value is not tracked
	}
}

func (a *passAn) match(e *syntax.MatchE, env passEnv, n int) []val {
	p := ""
	if x, ok := e.Scrut.(*syntax.VarE); ok {
		p = env[x.Name].param
	}
	var out []val
	var covered []tagAtom // '_' matches none of the variants above it
	for _, arm := range e.Arms {
		inner := env.copy()
		known := p != "" && arm.Variant != "_"
		for i, b := range arm.Binds {
			if b == "_" {
				continue
			}
			if known {
				inner[b] = entry{v: val{true, []src{{guard: []tagAtom{{p: p, variant: arm.Variant}}, kind: sPayload, p: p, variant: arm.Variant, idx: i}}}}
			} else {
				inner[b] = entry{}
			}
		}
		r := a.comps(arm.Body, inner, n)
		if known {
			for i := range r {
				r[i] = guarded(r[i], tagAtom{p: p, variant: arm.Variant})
			}
			covered = append(covered, tagAtom{p: p, variant: arm.Variant, neg: true})
		} else if p != "" && len(covered) > 0 {
			for i := range r {
				r[i] = guarded(r[i], covered...)
			}
		}
		if out == nil {
			out = r
			continue
		}
		for i := range out {
			out[i] = union(out[i], r[i])
		}
	}
	if out == nil {
		return unknowns(n)
	}
	return out
}

func (a *passAn) call(e *syntax.CallE, env passEnv, n int) []val {
	if _, local := env[e.Name]; local {
		return unknowns(n) // a call through a function value
	}
	if a.isVariant(e.Name) {
		if n != 1 {
			return unknowns(n)
		}
		s := src{kind: sBuilt, variant: e.Name}
		for _, x := range e.Args {
			s.parts = append(s.parts, a.comps(x, env, 1)[0])
		}
		return []val{{true, []src{s}}}
	}
	g := a.c.generics[e.Name]
	sum, ok := a.sums[e.Name]
	if g == nil || !ok || len(sum) != n || len(e.Args) != len(g.decl.Params) {
		return unknowns(n)
	}
	out := make([]val, n)
	for i, v := range sum {
		out[i] = a.mapVal(v, g.decl, e.Args, env)
	}
	return out
}

// mapVal restates a callee's summary in terms of the call's arguments.
func (a *passAn) mapVal(v val, d *syntax.FnDecl, args []syntax.Expr, env passEnv) val {
	if !v.ok {
		return v
	}
	out := val{true, nil}
	for _, s := range v.alts {
		m, ok := a.mapSrc(s, d, args, env)
		if !ok {
			return unknownVal
		}
		out = union(out, m)
	}
	return out
}

func (a *passAn) mapSrc(s src, d *syntax.FnDecl, args []syntax.Expr, env passEnv) (val, bool) {
	argOf := func(p string) syntax.Expr {
		for i, q := range d.Params {
			if q.Name == p {
				return args[i]
			}
		}
		return nil
	}
	// The parameter of ours that an argument is, if it is one.
	paramOf := func(p string) string {
		if x, ok := argOf(p).(*syntax.VarE); ok && condOK(x, env, a.isVariant) {
			return env[x.Name].param
		}
		return ""
	}
	var gs []tagAtom
	for _, g := range s.guard { // a guard that cannot be restated is dropped: weaker, still true
		if g.cond != nil {
			if c, ok := renameCond(g.cond, argOf, env, a.isVariant); ok && (!a.restrict[d.Name] || simpleArgs(g.cond, argOf)) {
				gs = append(gs, tagAtom{cond: c, neg: g.neg})
			}
		} else if q := paramOf(g.p); q != "" {
			gs = append(gs, tagAtom{p: q, variant: g.variant, neg: g.neg})
		}
	}
	switch s.kind {
	case sParam:
		arg := argOf(s.p)
		if arg == nil {
			return val{}, false
		}
		av := a.comps(arg, env, 1)[0]
		if !av.ok {
			return val{}, false
		}
		out := make([]src, len(av.alts))
		for i, x := range av.alts {
			out[i] = addGuard(x, gs...)
		}
		return union(val{true, out}, val{true, nil}), true
	case sPayload, sField:
		q := paramOf(s.p)
		if q == "" {
			return val{}, false
		}
		s.p = q
		s.guard = nil
		return val{true, []src{addGuard(s, gs...)}}, true
	case sAny:
		s.guard = nil
		return union(val{true, []src{addGuard(s, gs...)}}, val{true, nil}), true
	case sBuilt:
		parts := make([]val, len(s.parts))
		for i, p := range s.parts {
			parts[i] = a.mapVal(p, d, args, env) // unknown just drops a conjunct
		}
		s.parts = parts
		s.guard = nil
		return val{true, []src{addGuard(s, gs...)}}, true
	}
	return val{}, false
}

func retArity(d *syntax.FnDecl) int {
	if d.Ret == nil {
		return 0
	}
	return len(d.Ret.Tys)
}

func (a *passAn) decl(d *syntax.FnDecl) []val {
	env := passEnv{}
	for _, p := range d.Params {
		env[p.Name] = entry{v: val{true, []src{{kind: sParam, p: p.Name}}}, param: p.Name}
	}
	early := false
	walkExpr(d.Body, func(x syntax.Expr) {
		if b, ok := x.(*syntax.BlockE); ok {
			for _, s := range b.Stmts {
				if _, ok := s.(*syntax.ReturnS); ok {
					early = true // a '?' in a loop returns from there: a result this analysis does not see
				}
			}
		}
	})
	if early {
		return unknowns(retArity(d))
	}
	out := a.comps(d.Body, env, retArity(d))
	// Only results of a type that mentions a type parameter get a
	// postcondition (passThrough), so only those may be relied on.
	for i := range out {
		if !mentionsTypeParam(d.Ret.Tys[i], d.TypeParams) {
			out[i] = unknownVal
		}
	}
	return out
}

// passSummaries computes the summaries of all generic functions as a
// fixpoint: recursive calls start out returning nothing and grow. A
// result that ends up with no alternatives (only recursion) is pinned to
// "anything" and the fixpoint is recomputed, so no summary is 'false'.
// So is one that does not settle (guards that keep growing).
func (c *checker) passSummaries() map[string][]val {
	names := make([]string, 0, len(c.generics))
	total := 0
	for n, g := range c.generics {
		if g.decl.Body == nil {
			continue // a trait's method: its impls are not known here
		}
		names = append(names, n)
		total += retArity(g.decl)
	}
	sort.Strings(names)
	pinned := map[string]map[int]bool{}
	pin := func(n string, i int) {
		if pinned[n] == nil {
			pinned[n] = map[int]bool{}
		}
		pinned[n][i] = true
	}
	restrict := map[string]bool{}
	for round := 0; round <= 2*total; round++ { // each round restricts or pins one more
		a := &passAn{c: c, sums: map[string][]val{}, restrict: restrict}
		for _, n := range names {
			a.sums[n] = make([]val, retArity(c.generics[n].decl))
			for i := range a.sums[n] {
				if !pinned[n][i] {
					a.sums[n][i] = val{true, nil}
				}
			}
		}
		var changed [][2]any
		for it := 0; it < 20; it++ {
			changed = nil
			for _, n := range names {
				next := a.decl(c.generics[n].decl)
				for i := range next {
					if pinned[n][i] {
						next[i] = unknownVal
					}
					if next[i].key() != a.sums[n][i].key() {
						changed = append(changed, [2]any{n, i})
					}
				}
				a.sums[n] = next
			}
			if changed == nil {
				break
			}
		}
		more := false
		for _, ch := range changed {
			if n := ch[0].(string); !restrict[n] {
				restrict[n], more = true, true
			}
		}
		if more {
			continue // try again with restated conditions kept small
		}
		for _, ch := range changed {
			pin(ch[0].(string), ch[1].(int))
		}
		for _, n := range names {
			for i, v := range a.sums[n] {
				if v.ok && len(v.alts) == 0 {
					pin(n, i)
					changed = append(changed, [2]any{n, i})
				}
			}
		}
		if changed == nil {
			return a.sums
		}
	}
	return nil
}

// passThrough turns the summary of generic g into postconditions of its
// instance sig: one per result whose declared type mentions a type
// parameter and whose instance type has indices.
func (c *checker) passThrough(g *generic, sig *Sig) []static.Term {
	sum := c.passSums[g.decl.Name]
	if sum == nil || g.decl.Ret == nil {
		return nil
	}
	targets := []Ty{sig.RetTy}
	if t, ok := sig.RetTy.(TyTup); ok {
		targets = t.Elems
	}
	if len(targets) != len(sum) {
		return nil
	}
	params := map[string]Ty{}
	for _, p := range sig.Params {
		params[p.Name] = p.Ty
	}
	var out []static.Term
	for i, v := range sum {
		if !mentionsTypeParam(g.decl.Ret.Tys[i], g.decl.TypeParams) || !hasIndex(targets[i]) || !v.ok || len(v.alts) == 0 {
			continue
		}
		if t, ok := c.matVal(targets[i], v, params); ok {
			out = append(out, t)
		}
	}
	return out
}

func mentionsTypeParam(t syntax.TypeExpr, tps []syntax.StaticParam) bool {
	found := false
	syntax.MapTypes(t, func(x syntax.TypeExpr) syntax.TypeExpr {
		if isTypeParam(x, tps) {
			found = true
		}
		return x
	})
	return found
}

func hasIndex(t Ty) bool {
	switch t := t.(type) {
	case TyInt, TyBool, TyU64, TyI128:
		return true
	case TyEnum:
		return len(t.Idx) > 0
	case TyRec:
		return len(t.Idx) > 0
	case TyArr:
		return true // T = text or arr(int): its length
	}
	return false
}

// matVal states "target is one of v's alternatives". Any alternative
// it cannot state makes the whole claim unstatable (dropping one would
// make the claim stronger, and false).
func (c *checker) matVal(target Ty, v val, params map[string]Ty) (static.Term, bool) {
	if !v.ok || len(v.alts) == 0 {
		return nil, false
	}
	var ors []static.Term
	for _, s := range v.alts {
		t, ok := c.matSrc(target, s, params)
		if !ok {
			return nil, false
		}
		ors = append(ors, t)
	}
	return static.Or(ors...), true
}

func (c *checker) matSrc(target Ty, s src, params map[string]Ty) (static.Term, bool) {
	var conj []static.Term
	for _, g := range s.guard {
		if g.cond != nil {
			if t := c.condTerm(g.cond, params); t != nil {
				if g.neg {
					t = static.Not(t)
				}
				conj = append(conj, t)
			}
			continue
		}
		if et, ok := params[g.p].(TyEnum); ok {
			if def := c.enums.at(et.Name); def != nil && def.Tagged {
				if vd := def.variant(g.variant); vd != nil {
					t := static.Eq(et.Idx[0], vd.tagConst())
					if g.neg {
						t = static.Not(t)
					}
					conj = append(conj, t)
				}
			}
		} // else drop the guard: weaker, still true
	}
	// fieldAt is the type of a field without holes of a value of type t.
	// A field whose type mentions one of its variant's own indices
	// (locals, like m in tail: list(m)) has no type in terms of t's
	// indices alone, so it gives no fact.
	fieldAt := func(fd FieldDef, ps []*static.Var, idx []static.Term, locals ...*static.Var) (Ty, bool) {
		for _, h := range fd.Holes {
			// A text's or an array's contents stay a hole (promote);
			// tyEq never states them, so only its length is used.
			if _, isText := fd.Ty.(TyArr); !isText || h.S == static.SInt || h.S == static.SBool {
				return nil, false
			}
		}
		ft := substTy(fd.Ty, inst(ps, idx))
		if len(locals) > 0 {
			mark := map[string]static.Term{}
			for _, l := range locals {
				mark[l.ID] = &static.Var{ID: "local?" + l.ID, Display: "local?" + l.ID, S: l.S}
			}
			if tyString(substTy(ft, mark)) != tyString(ft) {
				return nil, false
			}
		}
		return ft, true
	}
	switch s.kind {
	case sParam:
		pt, ok := params[s.p]
		if !ok {
			return nil, false
		}
		eq, ok := tyEq(target, pt)
		if !ok {
			return nil, false
		}
		conj = append(conj, eq)
	case sPayload:
		et, ok := params[s.p].(TyEnum)
		if !ok {
			return nil, false
		}
		def := c.enums.at(et.Name)
		vd := def.variant(s.variant)
		if vd == nil || s.idx >= len(vd.Fields) {
			return nil, false
		}
		ft, ok := fieldAt(vd.Fields[s.idx], def.Params, et.Idx, vd.Locals...)
		if !ok {
			return nil, false
		}
		eq, ok := tyEq(target, ft)
		if !ok {
			return nil, false
		}
		conj = append(conj, eq)
	case sField:
		rt, ok := params[s.p].(TyRec)
		if !ok {
			return nil, false
		}
		def := c.recs.at(rt.Name)
		fd, ok := def.field(s.field)
		if !ok {
			return nil, false
		}
		ft, ok := fieldAt(fd, def.Params, rt.Idx)
		if !ok {
			return nil, false
		}
		eq, ok := tyEq(target, ft)
		if !ok {
			return nil, false
		}
		conj = append(conj, eq)
	case sBuilt:
		// Parts that cannot be stated are left out: a weaker claim.
		if s.variant != "" {
			et, ok := target.(TyEnum)
			if !ok {
				return nil, false
			}
			def := c.enums.at(et.Name)
			vd := def.variant(s.variant)
			if vd == nil {
				return nil, false
			}
			if def.Tagged {
				conj = append(conj, static.Eq(et.Idx[0], vd.tagConst()))
			}
			for i, p := range s.parts {
				if i < len(vd.Fields) {
					if ft, ok := fieldAt(vd.Fields[i], def.Params, et.Idx, vd.Locals...); ok && hasIndex(ft) {
						if t, ok := c.matVal(ft, p, params); ok {
							conj = append(conj, t)
						}
					}
				}
			}
		} else {
			rt, ok := target.(TyRec)
			if !ok {
				return nil, false
			}
			def := c.recs.at(rt.Name)
			if def.Generic != s.rec && rt.Name != s.rec {
				return nil, false
			}
			for i, p := range s.parts {
				if fd, ok := def.field(s.names[i]); ok {
					if ft, ok := fieldAt(fd, def.Params, rt.Idx); ok && hasIndex(ft) {
						if t, ok := c.matVal(ft, p, params); ok {
							conj = append(conj, t)
						}
					}
				}
			}
		}
	}
	return static.And(conj...), true
}

// condTerm is a guard's condition over the instance's parameters, or
// nil if it does not translate (the guard is then left out).
func (c *checker) condTerm(e syntax.Expr, params map[string]Ty) (t static.Term) {
	names := map[string]sym{}
	for n, ty := range params {
		switch ty := ty.(type) {
		case TyInt:
			names[n] = sym{term: ty.Idx}
		case TyU64:
			names[n] = sym{term: ty.Idx}
		case TyI128:
			names[n] = sym{term: ty.Idx}
		case TyBool:
			names[n] = sym{term: ty.Idx}
		case TyFloat:
			if ty.Idx != nil {
				names[n] = sym{term: ty.Idx}
			} else {
				names[n] = sym{other: floatName(ty.W32)}
			}
		case TyEnum:
			names[n] = c.enumSym(ty)
		default:
			names[n] = sym{other: shape(ty)}
		}
	}
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(fail); !ok {
				panic(r)
			}
			t = nil
		}
	}()
	t = conv(e, c.scoped(names), nil)
	if t.Sort() != static.SBool {
		return nil
	}
	return t
}

// tyEq says that two values of the same type have the same indices.
func tyEq(a, b Ty) (static.Term, bool) {
	switch a := a.(type) {
	case TyInt:
		if b, ok := b.(TyInt); ok {
			return static.Eq(a.Idx, b.Idx), true
		}
	case TyU64:
		if b, ok := b.(TyU64); ok {
			return static.Eq(a.Idx, b.Idx), true
		}
	case TyI128:
		if b, ok := b.(TyI128); ok {
			return static.Eq(a.Idx, b.Idx), true
		}
	case TyBool:
		if b, ok := b.(TyBool); ok {
			return static.Eq(a.Idx, b.Idx), true
		}
	case TyEnum:
		if b, ok := b.(TyEnum); ok && a.Name == b.Name && len(a.Idx) == len(b.Idx) {
			return eqAll(a.Idx, b.Idx), true
		}
	case TyRec:
		if b, ok := b.(TyRec); ok && a.Name == b.Name && len(a.Idx) == len(b.Idx) {
			return eqAll(a.Idx, b.Idx), true
		}
	case TyStr:
		if _, ok := b.(TyStr); ok {
			return static.Bool(true), true
		}
	case TyFloat:
		if b, ok := b.(TyFloat); ok && a.W32 == b.W32 {
			return static.Bool(true), true
		}
	case TyUnit:
		if _, ok := b.(TyUnit); ok {
			return static.Bool(true), true
		}
	case TyArr:
		// Texts and arrays (T = text, T = arr(int)): the same length.
		// Contents are not stated.
		if b, ok := b.(TyArr); ok && a.Elem == b.Elem {
			return static.Eq(a.Len, b.Len), true
		}
	}
	return nil, false
}

func eqAll(a, b []static.Term) static.Term {
	var conj []static.Term
	for i := range a {
		conj = append(conj, static.Eq(a[i], b[i]))
	}
	return static.And(conj...)
}
