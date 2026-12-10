package check

import (
	"fmt"
	"sort"
	"strconv"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

type checker struct {
	solver   *static.Solver
	sigs     map[string]*Sig
	recs     map[string]*RecDef
	enums    map[string]*EnumDef
	variants map[string]*VariantDef
	declared map[string]string // every user type name: "type" or "enum"
	generics map[string]*generic
	insts    map[string]*Sig // instances of generics, by "f[int, State]"
	pending  []*Sig          // instances whose bodies still need checking
	ninst    int
	counter  int
}

var builtins = map[string]bool{
	"len": true, "arr_new": true, "free": true, "print": true, "println": true, "read_int": true,
}

// Check type-checks a program. It returns all diagnostics found; at
// most one per declaration (the first problem in each).
func Check(prog *syntax.Program, solver *static.Solver) []*diag.Error {
	c := &checker{solver: solver, sigs: map[string]*Sig{}, recs: map[string]*RecDef{},
		enums: map[string]*EnumDef{}, variants: map[string]*VariantDef{}, declared: map[string]string{},
		generics: map[string]*generic{}, insts: map[string]*Sig{}}
	var errs []*diag.Error
	guard := func(f func()) {
		defer func() {
			if r := recover(); r != nil {
				if fl, ok := r.(fail); ok {
					errs = append(errs, fl.err)
					return
				}
				panic(r)
			}
		}()
		f()
	}
	for _, ed := range prog.Enums {
		if c.declared[ed.Name] == "" {
			c.declared[ed.Name] = "enum"
		}
	}
	for _, td := range prog.Types {
		if c.declared[td.Name] == "" {
			c.declared[td.Name] = "type"
		}
	}
	// Enums first, in order (an enum may use earlier enums), then records.
	for _, ed := range prog.Enums {
		guard(func() { c.enums[ed.Name] = c.elabEnum(ed) })
	}
	if len(errs) > 0 {
		return errs
	}
	for _, td := range prog.Types {
		guard(func() { c.recs[td.Name] = c.elabType(td) })
	}
	if len(errs) > 0 {
		return errs
	}
	for i, d := range prog.Decls {
		guard(func() {
			if d.Owner != "" {
				if _, ok := c.recs[d.Owner]; !ok {
					errf(d.Pos, "'impl %s': no such type", d.Owner)
				}
			}
			if builtins[d.Name] {
				errf(d.Pos, "'%s' is a built-in and cannot be redefined", d.Name)
			}
			if v := c.variants[d.Name]; v != nil {
				errf(d.Pos, "'%s' is already a variant of enum '%s'", d.Name, v.Enum.Name)
			}
			if prev, dup := c.sigs[d.Name]; dup {
				throw(diag.Errorf(d.Pos, "'%s' is defined twice", d.Name).
					Note("first definition at line %d", prev.Decl.Pos.Line))
			}
			if prev, dup := c.generics[d.Name]; dup {
				throw(diag.Errorf(d.Pos, "'%s' is defined twice", d.Name).
					Note("first definition at line %d", prev.decl.Pos.Line))
			}
			if len(d.TypeParams) > 0 {
				c.registerGeneric(d, i)
				return
			}
			c.sigs[d.Name] = c.elabSig(d, i)
		})
	}
	if len(errs) > 0 {
		return errs
	}
	for _, d := range prog.Decls {
		if len(d.TypeParams) == 0 {
			guard(func() { c.checkDecl(c.sigs[d.Name]) })
		}
	}
	// Check instances of generics; checking one may queue more. Each
	// becomes an ordinary declaration for the code generator.
	for len(c.pending) > 0 {
		sig := c.pending[0]
		c.pending = c.pending[1:]
		guard(func() {
			defer inInstance(sig.Decl)
			c.checkDecl(sig)
		})
		prog.Decls = append(prog.Decls, sig.Decl)
	}
	if m, ok := c.sigs["main"]; !ok {
		errs = append(errs, diag.Errorf(diag.Pos{Line: 1, Col: 1}, "program has no 'fn main()'"))
	} else if m.Decl.Kind != syntax.KFn || len(m.Params) != 0 {
		errs = append(errs, diag.Errorf(m.Decl.Pos, "'main' must be a function with no parameters"))
	} else if _, ok := m.RetTy.(TyUnit); !ok || len(m.Hyps) > 0 {
		errs = append(errs, diag.Errorf(m.Decl.Pos, "'main' must return unit and have no 'requires'"))
	}
	return errs
}

// ---- per-function state ----

type binding struct {
	name     string
	ty       Ty
	borrowed bool
	pos      diag.Pos
}

func (b *binding) linear() bool {
	return isLinear(b.ty) && !b.borrowed
}

type scope struct {
	name string
	b    *binding
	up   *scope
}

type fstate struct {
	c        *checker
	sig      *Sig
	vars     []*static.Var
	hyps     []static.Term
	scope    *scope
	ghost    bool
	consumed map[*binding]diag.Pos
}

func (fs *fstate) fresh(display string, s static.Sort) *static.Var {
	v := fs.c.freshVar(display, s)
	fs.vars = append(fs.vars, v)
	return v
}

func (fs *fstate) assume(t static.Term) {
	if b, ok := t.(static.BoolC); ok && b.V {
		return
	}
	fs.hyps = append(fs.hyps, t)
}

func (fs *fstate) bind(name string, ty Ty, borrowed bool, pos diag.Pos) *binding {
	b := &binding{name: name, ty: ty, borrowed: borrowed, pos: pos}
	fs.scope = &scope{name: name, b: b, up: fs.scope}
	return b
}

func (fs *fstate) lookupBinding(name string) *binding {
	for s := fs.scope; s != nil; s = s.up {
		if s.name == name {
			return s.b
		}
	}
	return nil
}

func (fs *fstate) look(name string) (sym, bool) {
	if b := fs.lookupBinding(name); b != nil {
		switch t := b.ty.(type) {
		case TyInt:
			return sym{term: t.Idx}, true
		case TyBool:
			return sym{term: t.Idx}, true
		case TyArr:
			return sym{arrLen: t.Len}, true
		case TyEnum:
			return fs.c.enumSym(t), true
		default:
			return sym{other: tyString(b.ty)}, true
		}
	}
	if v, ok := fs.sig.Names[name]; ok {
		return sym{term: v}, true
	}
	return fs.c.constSym(name)
}

// prove discharges goal under the current path facts, or fails with a
// readable message and a counterexample.
func (fs *fstate) prove(goal static.Term, pos diag.Pos, msg string, notes ...string) {
	r, model, err := fs.c.solver.Check(fs.vars, fs.hyps, goal)
	if err != nil {
		throw(diag.Errorf(pos, "SMT solver error: %v", err))
	}
	if r == static.Valid {
		return
	}
	e := diag.Errorf(pos, "%s", msg)
	for _, n := range notes {
		e.Note("%s", n)
	}
	if b, ok := goal.(static.BoolC); !ok || b.V {
		e.Note("cannot prove: %s", goal)
	}
	if r == static.Invalid {
		if cx := formatModel(goal, fs.hyps, model); cx != "" {
			e.Note("counterexample: %s", cx)
		}
	} else {
		e.Note("the solver gave up (timeout or nonlinear arithmetic); an 'assert' or a lemma call may help")
	}
	throw(e)
}

func formatModel(goal static.Term, hyps []static.Term, model map[string]string) string {
	vs := map[string]*static.Var{}
	static.FreeVars(goal, vs)
	var parts []string
	seen := map[string]bool{}
	ids := make([]string, 0, len(vs))
	for id := range vs {
		ids = append(ids, id)
	}
	sort.Strings(ids)
	for _, id := range ids {
		v := vs[id]
		val, ok := model[id]
		if !ok || v.Display == "" || seen[v.Display] {
			continue
		}
		seen[v.Display] = true
		if n, err := strconv.Atoi(val); err == nil && v.Names != nil && n >= 0 && n < len(v.Names) {
			val = v.Names[n]
		}
		parts = append(parts, fmt.Sprintf("%s = %s", v.Display, val))
	}
	return strings.Join(parts, ", ")
}

func copyConsumed(m map[*binding]diag.Pos) map[*binding]diag.Pos {
	n := make(map[*binding]diag.Pos, len(m))
	for k, v := range m {
		n[k] = v
	}
	return n
}

// ---- declarations ----

func (c *checker) checkDecl(sig *Sig) {
	d := sig.Decl
	if d.Kind == syntax.KAxiom {
		return
	}
	fs := &fstate{c: c, sig: sig, ghost: d.Kind == syntax.KLemma, consumed: map[*binding]diag.Pos{}}
	fs.vars = append(fs.vars, sig.Statics...)
	for _, h := range sig.Hyps {
		fs.assume(h)
	}
	var params []*binding
	for i, p := range sig.Params {
		params = append(params, fs.bind(p.Name, p.Ty, p.Borrow, d.Params[i].Pos))
	}
	if d.Kind == syntax.KLemma && sig.Dec == nil && callsSelf(d.Body, d.Name) {
		errf(d.Pos, "recursive lemma '%s' needs a 'decreases' clause to show it terminates", d.Name)
	}
	body := fs.infer(d.Body)
	fs.checkReturn(body, d.Body)
	for _, b := range params {
		if b.linear() {
			if _, ok := fs.consumed[b]; !ok {
				throw(leakErr(b).Note("or take it as '&%s' to borrow it instead", shape(b.ty)))
			}
		}
	}
}

func callsSelf(e syntax.Expr, name string) bool {
	found := false
	walkExpr(e, func(x syntax.Expr) {
		if c, ok := x.(*syntax.CallE); ok && c.Name == name {
			found = true
		}
	})
	return found
}

func walkExpr(e syntax.Expr, f func(syntax.Expr)) {
	if e == nil {
		return
	}
	f(e)
	switch e := e.(type) {
	case *syntax.BinE:
		walkExpr(e.L, f)
		walkExpr(e.R, f)
	case *syntax.UnE:
		walkExpr(e.X, f)
	case *syntax.CallE:
		for _, a := range e.Args {
			walkExpr(a, f)
		}
	case *syntax.IndexE:
		walkExpr(e.Arr, f)
		walkExpr(e.Idx, f)
	case *syntax.FieldE:
		walkExpr(e.X, f)
	case *syntax.TupleE:
		for _, x := range e.Elems {
			walkExpr(x, f)
		}
	case *syntax.RecE:
		for _, fi := range e.Fields {
			walkExpr(fi.Val, f)
		}
	case *syntax.MatchE:
		walkExpr(e.Scrut, f)
		for _, a := range e.Arms {
			walkExpr(a.Body, f)
		}
	case *syntax.IfE:
		walkExpr(e.Cond, f)
		walkExpr(e.Then, f)
		walkExpr(e.Else, f)
	case *syntax.BlockE:
		for _, s := range e.Stmts {
			switch s := s.(type) {
			case *syntax.LetS:
				walkExpr(s.Val, f)
			case *syntax.AssertS:
				walkExpr(s.Cond, f)
			case *syntax.AssignIdxS:
				walkExpr(s.Arr, f)
				walkExpr(s.Idx, f)
				walkExpr(s.Val, f)
			case *syntax.ExprS:
				walkExpr(s.X, f)
			case *syntax.LetTupS:
				walkExpr(s.Val, f)
			case *syntax.LetRecS:
				walkExpr(s.Val, f)
			}
		}
		walkExpr(e.Result, f)
	}
}

// matchTy checks that got has the shape of want, calling solve on each
// pair of corresponding indices.
func matchTy(want, got Ty, pos diag.Pos, solve func(want, have static.Term)) {
	bad := func() {
		errf(pos, "expected %s, found %s", shape(want), shape(got))
	}
	switch w := want.(type) {
	case TyUnit:
		if _, ok := got.(TyUnit); !ok {
			bad()
		}
	case TyStr:
		if _, ok := got.(TyStr); !ok {
			bad()
		}
	case TyInt:
		g, ok := got.(TyInt)
		if !ok {
			bad()
		}
		solve(w.Idx, g.Idx)
	case TyBool:
		g, ok := got.(TyBool)
		if !ok {
			bad()
		}
		solve(w.Idx, g.Idx)
	case TyArr:
		g, ok := got.(TyArr)
		if !ok || g.Elem != w.Elem {
			bad()
		}
		solve(w.Len, g.Len)
	case TyRec:
		g, ok := got.(TyRec)
		if !ok || g.Name != w.Name {
			bad()
		}
		for i := range w.Idx {
			solve(w.Idx[i], g.Idx[i])
		}
	case TyEnum:
		g, ok := got.(TyEnum)
		if !ok || g.Name != w.Name {
			bad()
		}
		for i := range w.Idx {
			solve(w.Idx[i], g.Idx[i])
		}
	case TyTup:
		g, ok := got.(TyTup)
		if !ok || len(g.Elems) != len(w.Elems) {
			bad()
		}
		for i := range w.Elems {
			matchTy(w.Elems[i], g.Elems[i], pos, solve)
		}
	}
}

// leakErr explains a linear value that was never used up.
func leakErr(b *binding) *diag.Error {
	if r, ok := b.ty.(TyRec); ok {
		return diag.Errorf(b.pos, "%s '%s' is never used up", r.Name, b.name).
			Note("'%s' values are linear: pass '%s' to a function that consumes it, or return it", r.Name, b.name)
	}
	return diag.Errorf(b.pos, "array '%s' is never freed", b.name).
		Note("owned arrays are linear: call free(%s), return it, or pass it on before it goes out of scope", b.name)
}

func resultPos(e syntax.Expr) diag.Pos {
	if b, ok := e.(*syntax.BlockE); ok && b.Result != nil {
		return resultPos(b.Result)
	}
	return e.Info().Pos
}

// checkReturn matches the body's type against the declared return type,
// solving existentials, and proves 'ensures'.
func (fs *fstate) checkReturn(got Ty, body syntax.Expr) {
	sig := fs.sig
	pos := resultPos(body)
	exist := map[string]bool{}
	for _, v := range sig.RetVars {
		exist[v.ID] = true
	}
	m := map[string]static.Term{}
	var eqs []static.Term
	solve := func(want, have static.Term) {
		if v, ok := want.(*static.Var); ok && exist[v.ID] {
			if _, done := m[v.ID]; !done {
				m[v.ID] = have
				return
			}
		}
		fv := map[string]*static.Var{}
		static.FreeVars(want, fv)
		for id := range fv {
			if exist[id] {
				if _, done := m[id]; !done {
					errf(pos, "cannot infer the result index '%s' from the expression %s; name it directly, e.g. '-> int(%s)'", fv[id], want, fv[id])
				}
			}
		}
		eqs = append(eqs, static.Eq(want, have))
	}
	if _, isUnit := got.(TyUnit); isUnit {
		if b, ok := body.(*syntax.BlockE); ok && b.Result == nil && len(b.Stmts) > 0 {
			if _, ret := sig.RetTy.(TyUnit); !ret {
				if _, last := b.Stmts[len(b.Stmts)-1].(*syntax.ExprS); last {
					throw(diag.Errorf(b.Stmts[len(b.Stmts)-1].StmtPos(), "the body produces unit, but '%s' returns %s", sig.Decl.Name, shape(sig.RetTy)).
						Note("remove the trailing ';' so this expression becomes the result"))
				}
			}
		}
	}
	if _, ok := sig.RetTy.(TyUnit); ok {
		if _, ok := got.(TyUnit); !ok {
			throw(diag.Errorf(pos, "this function returns unit, but the body produces %s", shape(got)).
				Note("add '-> %s' to the signature, or end the body with ';'", shape(got)))
		}
	}
	matchTy(sig.RetTy, got, pos, solve)
	for _, v := range sig.RetVars {
		if _, ok := m[v.ID]; !ok {
			m[v.ID] = fs.fresh(v.Display, v.S) // unconstrained existential
		}
	}
	for _, eq := range eqs {
		fs.prove(static.Subst(eq, m), pos, "the result does not match the declared return type",
			fmt.Sprintf("declared: %s", tyString(substTy(sig.RetTy, m))),
			fmt.Sprintf("actual:   %s", tyString(got)))
	}
	for i, e := range sig.Ens {
		p := pos
		note := "postcondition"
		if off := len(sig.Ens) - len(sig.Decl.Ensures); i >= off {
			p = sig.Decl.Ensures[i-off].Info().Pos
			note = "the 'ensures' clause"
		}
		fs.prove(static.Subst(e, m), p, "postcondition may not hold",
			fmt.Sprintf("%s must hold for every value the function returns", note))
	}
}
