package syntax

import (
	"strings"

	"github.com/msorc/tygin/internal/diag"
)

// Instantiate copies a generic function, replacing each type parameter
// by its argument. The copy shares nothing with d that the checker
// writes to, so every instance is checked and annotated on its own.
func Instantiate(d *FnDecl, sub map[string]TypeExpr) *FnDecl {
	return InstantiateWith(d, sub, nil)
}

// Resolver replaces an associated type whose base the substitution
// changed ('I.Item' at I = countdown) by the type it stands for, or
// returns nil to keep the projection.
type Resolver func(p *TProj) TypeExpr

// InstantiateWith is Instantiate, resolving with proj every projection
// whose base mentions a substituted type parameter.
func InstantiateWith(d *FnDecl, sub map[string]TypeExpr, proj Resolver) *FnDecl {
	n := (&cloner{sub: sub, proj: proj}).fn(d)
	n.TypeParams, n.AssocBounds = nil, nil
	return n
}

// fn copies a function with its type parameters.
func (c *cloner) fn(d *FnDecl) *FnDecl {
	n := *d
	n.StaticParams = append([]StaticParam(nil), d.StaticParams...)
	n.Params = make([]Param, len(d.Params))
	for i, p := range d.Params {
		n.Params[i] = Param{Name: p.Name, Ty: c.ty(p.Ty), Pos: p.Pos}
	}
	if d.Ret != nil {
		r := &Ret{Names: append([]string(nil), d.Ret.Names...)}
		for _, t := range d.Ret.Tys {
			r.Tys = append(r.Tys, c.ty(t))
		}
		n.Ret = r
	}
	n.Requires = c.exprs(d.Requires)
	n.Ensures = c.exprs(d.Ensures)
	n.Decreases = c.exprs(d.Decreases)
	n.Body = c.expr(d.Body)
	return &n
}

// InstantiateEnum copies a generic enum with its type parameters
// replaced; the copy is named by the caller.
func InstantiateEnum(d *EnumDecl, sub map[string]TypeExpr, proj Resolver) *EnumDecl {
	c := &cloner{sub: sub, proj: proj}
	n := *d
	n.TypeParams = nil
	n.Params = append([]StaticParam(nil), d.Params...)
	n.Variants = make([]VariantDecl, len(d.Variants))
	for i, v := range d.Variants {
		nv := VariantDecl{Pos: v.Pos, Name: v.Name, Where: c.expr(v.Where)}
		for _, f := range v.Fields {
			nv.Fields = append(nv.Fields, FieldDecl{Name: f.Name, Ty: c.ty(f.Ty), Pos: f.Pos})
		}
		n.Variants[i] = nv
	}
	return &n
}

// InstantiateType copies a generic record type with its type
// parameters replaced.
func InstantiateType(d *TypeDecl, sub map[string]TypeExpr, proj Resolver) *TypeDecl {
	c := &cloner{sub: sub, proj: proj}
	n := *d
	n.TypeParams = nil
	n.Params = append([]StaticParam(nil), d.Params...)
	n.Requires = c.exprs(d.Requires)
	n.Fields = nil
	for _, f := range d.Fields {
		n.Fields = append(n.Fields, FieldDecl{Name: f.Name, Ty: c.ty(f.Ty), Pos: f.Pos, Pub: f.Pub})
	}
	return &n
}

// SubstType copies t with the type parameters in sub replaced, resolving
// projections with proj (as InstantiateWith does).
func SubstType(t TypeExpr, sub map[string]TypeExpr, proj Resolver) TypeExpr {
	return (&cloner{sub: sub, proj: proj}).ty(t)
}

// EqsString writes a bound's equality constraints: '[Item = int]'.
func EqsString(bound string, eqs []AssocEq, ty func(TypeExpr) string) string {
	var parts []string
	for _, eq := range eqs {
		if eq.Bound == bound {
			parts = append(parts, eq.Name+" = "+ty(eq.Ty))
		}
	}
	if len(parts) == 0 {
		return ""
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

// CloneParams copies static parameters with their bounds.
func CloneParams(sps []StaticParam) []StaticParam {
	if sps == nil {
		return nil
	}
	out := make([]StaticParam, len(sps))
	for i, sp := range sps {
		sp.Bounds = append([]string(nil), sp.Bounds...)
		if sp.Eqs != nil {
			eqs := make([]AssocEq, len(sp.Eqs))
			for j, eq := range sp.Eqs {
				eq.Ty = CloneType(eq.Ty)
				eqs[j] = eq
			}
			sp.Eqs = eqs
		}
		if sp.Proj != nil {
			sp.Proj = CloneType(sp.Proj).(*TProj)
		}
		out[i] = sp
	}
	return out
}

// MapTypes rewrites, bottom-up, every type inside t with f.
func MapTypes(t TypeExpr, f func(TypeExpr) TypeExpr) TypeExpr {
	switch x := t.(type) {
	case *TArr:
		n := *x
		n.Elem = MapTypes(x.Elem, f)
		t = &n
	case *TRef:
		n := *x
		n.Inner = MapTypes(x.Inner, f)
		t = &n
	case *TTuple:
		n := *x
		n.Elems = nil
		for _, e := range x.Elems {
			n.Elems = append(n.Elems, MapTypes(e, f))
		}
		t = &n
	case *TNamed:
		n := *x
		n.TypeArgs = nil
		for _, a := range x.TypeArgs {
			n.TypeArgs = append(n.TypeArgs, MapTypes(a, f))
		}
		t = &n
	case *TProj:
		n := *x
		n.Base = MapTypes(x.Base, f)
		t = &n
	case *TFn:
		n := *x
		n.Params = make([]Param, len(x.Params))
		for i, p := range x.Params {
			n.Params[i] = Param{Name: p.Name, Ty: MapTypes(p.Ty, f), Pos: p.Pos}
		}
		if x.Ret != nil {
			r := &Ret{Names: x.Ret.Names}
			for _, rt := range x.Ret.Tys {
				r.Tys = append(r.Tys, MapTypes(rt, f))
			}
			n.Ret = r
		}
		t = &n
	}
	return f(t)
}

// StripFns replaces every function type inside t by unit: what a
// function value's parameters mention is not held by the value.
func StripFns(t TypeExpr) TypeExpr {
	return MapTypes(t, func(x TypeExpr) TypeExpr {
		if f, ok := x.(*TFn); ok {
			return &TUnit{Pos: f.Pos}
		}
		return x
	})
}

// FnKindPrefix is how a function type of kind k ("", "own", "once")
// starts before 'fn'.
func FnKindPrefix(k string) string {
	if k == "" {
		return ""
	}
	return k + " "
}

// FnKeyKind is the kind of the function type spelled key (an element
// or message type's name, which starts with the kind).
func FnKeyKind(key string) string {
	switch {
	case strings.HasPrefix(key, "own fn("):
		return "own"
	case strings.HasPrefix(key, "once fn("):
		return "once"
	}
	return ""
}

// CloneType copies a type (with the expressions inside it).
func CloneType(t TypeExpr) TypeExpr { return (&cloner{}).ty(t) }

// CloneExpr copies an expression.
func CloneExpr(e Expr) Expr { return (&cloner{}).expr(e) }

// TypeString renders an index-free type, for naming instances.
func TypeString(t TypeExpr) string {
	switch t := t.(type) {
	case *TInt:
		return "int"
	case *TBool:
		return "bool"
	case *TNat:
		return t.Name()
	case *TStr:
		return "str"
	case *TFloat:
		if t.W32 {
			return "f32"
		}
		return "float"
	case *TReal:
		return "real"
	case *TU64:
		return "u64"
	case *TI128:
		return "i128"
	case *TUnit:
		return "unit"
	case *TNamed:
		if len(t.TypeArgs) == 0 {
			return t.Name
		}
		parts := make([]string, len(t.TypeArgs))
		for i, a := range t.TypeArgs {
			parts[i] = TypeString(a)
			if i < len(t.ArgNames) {
				parts[i] = t.ArgNames[i] + " = " + parts[i]
			}
		}
		return t.Name + "[" + strings.Join(parts, ", ") + "]"
	case *TRef:
		return "&" + TypeString(t.Inner)
	case *TProj:
		if t.Explicit {
			return "(" + TypeString(t.Base) + " as " + t.Trait + ")." + t.Name
		}
		return TypeString(t.Base) + "." + t.Name
	case *TArr:
		return "arr(" + TypeString(t.Elem) + ")"
	case *TTuple:
		parts := make([]string, len(t.Elems))
		for i, e := range t.Elems {
			parts[i] = TypeString(e)
		}
		return "(" + strings.Join(parts, ", ") + ")"
	case *TFn:
		if t.ArgKey != "" {
			return t.ArgKey
		}
		parts := make([]string, len(t.Params))
		for i, p := range t.Params {
			parts[i] = TypeString(p.Ty)
		}
		s := FnKindPrefix(t.Kind) + "fn(" + strings.Join(parts, ", ") + ")"
		if t.Ret != nil {
			rs := make([]string, len(t.Ret.Tys))
			for i, r := range t.Ret.Tys {
				rs[i] = TypeString(r)
			}
			if len(rs) == 1 {
				s += " -> " + rs[0]
			} else {
				s += " -> (" + strings.Join(rs, ", ") + ")"
			}
		}
		return s
	}
	return "?"
}

type cloner struct {
	sub   map[string]TypeExpr
	proj  Resolver
	con   func(*VarE) Expr // the literal of a constant, or nil (SubstConsts)
	plain bool             // drop the constants' names (PlainType)
}

// constName is the Const of a copied literal.
func (c *cloner) constName(n string) string {
	if c.plain {
		return ""
	}
	return n
}

func (c *cloner) triggers(gs [][]Expr) [][]Expr {
	if gs == nil {
		return nil
	}
	out := make([][]Expr, len(gs))
	for i, g := range gs {
		out[i] = c.exprs(g)
	}
	return out
}

func (c *cloner) exprs(es []Expr) []Expr {
	if es == nil {
		return nil
	}
	out := make([]Expr, len(es))
	for i, e := range es {
		out[i] = c.expr(e)
	}
	return out
}

func (c *cloner) sargs(sa []StaticArg) []StaticArg {
	if sa == nil {
		return nil
	}
	out := make([]StaticArg, len(sa))
	for i, a := range sa {
		// 'g[T = T]' parses its argument as a name; it may be a type parameter.
		if v, ok := a.Val.(*VarE); ok && a.Ty == nil {
			if r, isTP := c.sub[v.Name]; isTP {
				out[i] = StaticArg{Name: a.Name, Ty: (&cloner{}).ty(r), Pos: a.Pos}
				continue
			}
		}
		// 'g[T = option[T]]' parses its argument as an index expression.
		if ix, ok := a.Val.(*IndexE); ok && a.Ty == nil {
			if t := IndexAsType(ix, c.sub); t != nil {
				out[i] = StaticArg{Name: a.Name, Ty: c.ty(t), Pos: a.Pos}
				continue
			}
		}
		out[i] = StaticArg{Name: a.Name, Val: c.expr(a.Val), Ty: c.ty(a.Ty), Pos: a.Pos}
	}
	return out
}

func node(n Node) Node { return Node{Pos: n.Pos} }

func (c *cloner) expr(e Expr) Expr {
	switch e := e.(type) {
	case nil:
		return nil
	case *IntE:
		return &IntE{Node: node(e.Node), Val: e.Val, Wide: e.Wide, Big: e.Big, Const: c.constName(e.Const), Type: e.Type}
	case *BoolE:
		return &BoolE{Node: node(e.Node), Val: e.Val, Const: c.constName(e.Const)}
	case *StrE:
		return &StrE{Node: node(e.Node), Val: e.Val, Const: c.constName(e.Const)}
	case *FloatE:
		return &FloatE{Node: node(e.Node), Val: e.Val, Text: e.Text, F32: e.F32, Const: c.constName(e.Const)}
	case *UnitE:
		return &UnitE{Node: node(e.Node)}
	case *VarE:
		if c.con != nil {
			if lit := c.con(e); lit != nil {
				return lit
			}
		}
		return &VarE{Node: node(e.Node), Name: e.Name}
	case *BinE:
		return &BinE{Node: node(e.Node), Op: e.Op, Iff: e.Iff, OpPos: e.OpPos, L: c.expr(e.L), R: c.expr(e.R), Known: e.Known}
	case *UnE:
		return &UnE{Node: node(e.Node), Op: e.Op, X: c.expr(e.X)}
	case *CallE:
		n := &CallE{Node: node(e.Node), Name: e.Name, StaticArgs: c.sargs(e.StaticArgs), Args: c.exprs(e.Args), Bare: e.Bare, Fmt: e.Fmt, Method: e.Method, Spawn: e.Spawn, Overloads: e.Overloads, Known: e.Known}
		if e.Field != nil {
			n.Field = c.expr(e.Field).(*FieldE)
		}
		return n
	case *ClosureE:
		n := &ClosureE{Node: node(e.Node), Ret: c.ret(e.Ret), Requires: c.exprs(e.Requires), Ensures: c.exprs(e.Ensures), Body: c.expr(e.Body)}
		for _, p := range e.Params {
			n.Params = append(n.Params, Param{Name: p.Name, Ty: c.ty(p.Ty), Pos: p.Pos})
		}
		return n
	case *IndexE:
		return &IndexE{Node: node(e.Node), Arr: c.expr(e.Arr), Idx: c.expr(e.Idx)}
	case *UpdE:
		return &UpdE{Node: node(e.Node), Arr: c.expr(e.Arr), Idx: c.expr(e.Idx), Val: c.expr(e.Val)}
	case *SliceE:
		return &SliceE{Node: node(e.Node), Arr: c.expr(e.Arr), Lo: c.expr(e.Lo), Hi: c.expr(e.Hi)}
	case *IfE:
		return &IfE{Node: node(e.Node), Cond: c.expr(e.Cond), Then: c.expr(e.Then), Else: c.expr(e.Else), Op: e.Op}
	case *RecE:
		r := &RecE{Node: node(e.Node), Type: e.Type, StaticArgs: c.sargs(e.StaticArgs)}
		for _, f := range e.Fields {
			r.Fields = append(r.Fields, FieldInit{Name: f.Name, Val: c.expr(f.Val), Pos: f.Pos})
		}
		return r
	case *FieldE:
		return &FieldE{Node: node(e.Node), X: c.expr(e.X), Field: e.Field}
	case *TupleE:
		return &TupleE{Node: node(e.Node), Elems: c.exprs(e.Elems)}
	case *BlockE:
		b := &BlockE{Node: node(e.Node), Result: c.expr(e.Result)}
		for _, s := range e.Stmts {
			b.Stmts = append(b.Stmts, c.stmt(s))
		}
		return b
	case *QuantE:
		n := &QuantE{Node: node(e.Node), All: e.All, Vars: append([]string(nil), e.Vars...), Param: append([]bool(nil), e.Param...),
			VarPos: append([]diag.Pos(nil), e.VarPos...), Triggers: c.triggers(e.Triggers), Body: c.expr(e.Body)}
		for i, t := range e.Tys {
			if nt, ok := t.(*TNamed); ok && c.sub[nt.Name] != nil {
				n.Param[i] = true
			}
			n.Tys = append(n.Tys, c.ty(t))
		}
		return n
	case *MatchE:
		m := &MatchE{Node: node(e.Node), Scrut: c.expr(e.Scrut), Try: e.Try}
		for _, a := range e.Arms {
			m.Arms = append(m.Arms, &MatchArm{Pos: a.Pos, Variant: a.Variant,
				Binds: append([]string(nil), a.Binds...), BindPos: append([]diag.Pos(nil), a.BindPos...), Body: c.expr(a.Body)})
		}
		return m
	case *TryE:
		n := &TryE{Node: node(e.Node), X: c.expr(e.X), Bad: e.Bad}
		for _, st := range e.Cleanup {
			n.Cleanup = append(n.Cleanup, c.stmt(st))
		}
		return n
	case *SelectE:
		m := &SelectE{Node: node(e.Node)}
		for _, a := range e.Arms {
			m.Arms = append(m.Arms, &SelectArm{Pos: a.Pos, Bind: a.Bind, BindPos: a.BindPos, Op: c.expr(a.Op).(*CallE), Body: c.expr(a.Body)})
		}
		return m
	}
	panic("syntax: cannot clone expression")
}

func (c *cloner) stmt(s Stmt) Stmt {
	switch s := s.(type) {
	case *LetS:
		return &LetS{Pos: s.Pos, Name: s.Name, Ty: c.ty(s.Ty), Val: c.expr(s.Val), Ghost: s.Ghost, Borrow: s.Borrow}
	case *AssertS:
		n := &AssertS{Pos: s.Pos, Cond: c.expr(s.Cond), Assume: s.Assume}
		if s.By != nil {
			n.By = c.expr(s.By).(*BlockE)
		}
		return n
	case *RevealS:
		return &RevealS{Pos: s.Pos, Fn: c.expr(s.Fn).(*VarE)}
	case *AssignIdxS:
		return &AssignIdxS{Pos: s.Pos, Arr: c.expr(s.Arr), Idx: c.expr(s.Idx), Val: c.expr(s.Val), Op: s.Op}
	case *AssignFieldS:
		return &AssignFieldS{Pos: s.Pos, Place: c.expr(s.Place).(*FieldE), Val: c.expr(s.Val), Op: s.Op}
	case *ExprS:
		return &ExprS{Pos: s.Pos, X: c.expr(s.X), Defer: s.Defer}
	case *DeferS:
		return &DeferS{Pos: s.Pos, X: c.expr(s.X), Err: s.Err, Bad: s.Bad, Block: s.Block}
	case *LetTupS:
		n := &LetTupS{Pos: s.Pos, Names: append([]string(nil), s.Names...), NamePos: append([]diag.Pos(nil), s.NamePos...), Val: c.expr(s.Val)}
		if s.Sub != nil {
			n.Sub = make([]*LetTupS, len(s.Sub))
			for i, sub := range s.Sub {
				if sub != nil {
					n.Sub[i] = c.stmt(sub).(*LetTupS)
				}
			}
		}
		return n
	case *VarS:
		return &VarS{Pos: s.Pos, Name: s.Name, Ty: c.ty(s.Ty), Val: c.expr(s.Val), Ghost: s.Ghost}
	case *AssignS:
		return &AssignS{Pos: s.Pos, Name: s.Name, Val: c.expr(s.Val), Ghost: s.Ghost, Op: s.Op, Reduce: s.Reduce}
	case *BreakS:
		return &BreakS{Pos: s.Pos}
	case *ContinueS:
		return &ContinueS{Pos: s.Pos}
	case *SpawnS:
		return &SpawnS{Pos: s.Pos, Call: c.expr(s.Call).(*CallE)}
	case *WhileS:
		return &WhileS{Pos: s.Pos, Cond: c.expr(s.Cond), Invs: c.exprs(s.Invs), Decreases: c.exprs(s.Decreases), Body: c.expr(s.Body).(*BlockE)}
	case *ForS:
		var par *ParS
		if s.Par != nil {
			par = &ParS{Pos: s.Par.Pos, Owns: c.exprs(s.Par.Owns), Ensures: c.exprs(s.Par.Ensures)}
			for _, r := range s.Par.Reduce {
				r2 := *r
				r2.RT = nil
				par.Reduce = append(par.Reduce, &r2)
			}
		}
		return &ForS{Par: par, Pos: s.Pos, Var: s.Var, VarPos: s.VarPos, Elem: s.Elem, ElemPos: s.ElemPos, Iter: c.expr(s.Iter),
			Lo: c.expr(s.Lo), Hi: c.expr(s.Hi), Rev: s.Rev, Step: c.expr(s.Step), Invs: c.exprs(s.Invs), Body: c.expr(s.Body).(*BlockE), Cursor: s.Cursor, Next: s.Next}
	case *ReturnS:
		return &ReturnS{Pos: s.Pos, Val: c.expr(s.Val)}
	case *LetRecS:
		return &LetRecS{Pos: s.Pos, Type: s.Type, Fields: append([]FieldPat(nil), s.Fields...), Val: c.expr(s.Val)}
	}
	panic("syntax: cannot clone statement")
}

// atPos gives a substituted type argument inferred at a call (which has
// no position) the position of the type parameter it replaces, so
// errors about it point into the declaration.
func atPos(t TypeExpr, at diag.Pos) TypeExpr {
	if t.TPos() != (diag.Pos{}) {
		return t
	}
	switch t := t.(type) {
	case *TInt:
		t.Pos = at
	case *TBool:
		t.Pos = at
	case *TNat:
		t.Pos = at
	case *TStr:
		t.Pos = at
	case *TFloat:
		t.Pos = at
	case *TReal:
		t.Pos = at
	case *TU64:
		t.Pos = at
	case *TI128:
		t.Pos = at
	case *TUnit:
		t.Pos = at
	case *TArr:
		t.Pos = at
	case *TNamed:
		t.Pos = at
	case *TProj:
		t.Pos = at
	}
	return t
}

func (c *cloner) ty(t TypeExpr) TypeExpr {
	switch t := t.(type) {
	case nil:
		return nil
	case *TInt:
		return &TInt{Pos: t.Pos, Idx: c.expr(t.Idx)}
	case *TBool:
		return &TBool{Pos: t.Pos, Idx: c.expr(t.Idx)}
	case *TNat:
		return &TNat{Pos: t.Pos, Fixed: t.Fixed}
	case *TUnit:
		return &TUnit{Pos: t.Pos}
	case *TStr:
		return &TStr{Pos: t.Pos}
	case *TFloat:
		return &TFloat{Pos: t.Pos, W32: t.W32}
	case *TReal:
		return &TReal{Pos: t.Pos}
	case *TU64:
		return &TU64{Pos: t.Pos, Idx: c.expr(t.Idx)}
	case *TI128:
		return &TI128{Pos: t.Pos, Idx: c.expr(t.Idx)}
	case *TArr:
		return &TArr{Pos: t.Pos, Elem: c.ty(t.Elem), Len: c.expr(t.Len)}
	case *TRef:
		return &TRef{Pos: t.Pos, Inner: c.ty(t.Inner)}
	case *TNamed:
		if r, ok := c.sub[t.Name]; ok && len(t.Args) == 0 && len(t.TypeArgs) == 0 {
			return atPos((&cloner{}).ty(r), t.Pos)
		}
		n := &TNamed{Pos: t.Pos, Name: t.Name, Args: c.exprs(t.Args), ArgNames: append([]string(nil), t.ArgNames...)}
		for _, a := range t.TypeArgs {
			n.TypeArgs = append(n.TypeArgs, c.ty(a))
		}
		return n
	case *TTuple:
		n := &TTuple{Pos: t.Pos}
		for _, e := range t.Elems {
			n.Elems = append(n.Elems, c.ty(e))
		}
		return n
	case *TProj:
		n := &TProj{Pos: t.Pos, Base: c.ty(t.Base), Trait: t.Trait, Name: t.Name, Explicit: t.Explicit}
		if c.proj != nil && c.touches(t.Base) {
			if r := c.proj(n); r != nil {
				return r
			}
		}
		return n
	case *TFn:
		n := &TFn{Pos: t.Pos, Kind: t.Kind, Requires: c.exprs(t.Requires), Ensures: c.exprs(t.Ensures), ArgKey: t.ArgKey}
		for _, p := range t.Params {
			n.Params = append(n.Params, Param{Name: p.Name, Ty: c.ty(p.Ty), Pos: p.Pos})
		}
		n.Ret = c.ret(t.Ret)
		return n
	}
	panic("syntax: cannot clone type")
}

// touches tells whether the (original) type t mentions a type parameter
// that c substitutes.
func (c *cloner) touches(t TypeExpr) bool {
	found := false
	MapTypes(t, func(x TypeExpr) TypeExpr {
		if n, ok := x.(*TNamed); ok && len(n.TypeArgs) == 0 && len(n.Args) == 0 && c.sub[n.Name] != nil {
			found = true
		}
		return x
	})
	return found
}

func (c *cloner) ret(r *Ret) *Ret {
	if r == nil {
		return nil
	}
	n := &Ret{Names: append([]string(nil), r.Names...)}
	for _, rt := range r.Tys {
		n.Tys = append(n.Tys, c.ty(rt))
	}
	return n
}

// IndexAsType reads the expression g[U] of a static argument ('T =
// option[U]', U a name or such an expression again) as the generic
// type g[U], or gives nil. With tps not nil, some name inside must be
// one of tps (a type parameter): otherwise it may be an index value.
func IndexAsType(ix *IndexE, tps map[string]TypeExpr) TypeExpr {
	found := tps == nil
	var conv func(ix *IndexE) TypeExpr
	conv = func(ix *IndexE) TypeExpr {
		g, ok := ix.Arr.(*VarE)
		if !ok {
			return nil
		}
		var arg TypeExpr
		switch x := ix.Idx.(type) {
		case *VarE:
			if _, ok := tps[x.Name]; ok {
				found = true
			}
			arg = WordType(x)
		case *IndexE:
			arg = conv(x)
		}
		if arg == nil {
			return nil
		}
		return &TNamed{Pos: g.Pos, Name: g.Name, TypeArgs: []TypeExpr{arg}}
	}
	t := conv(ix)
	if t == nil || !found {
		return nil
	}
	return t
}

// WordType is the type that a name stands for where an expression was
// parsed: 'u8' and the like are no keywords.
func WordType(v *VarE) TypeExpr {
	switch {
	case IsFixed(v.Name):
		return &TNat{Pos: v.Pos, Fixed: v.Name}
	case v.Name == "u64":
		return &TU64{Pos: v.Pos}
	case v.Name == "i128":
		return &TI128{Pos: v.Pos}
	case v.Name == "f32":
		return &TFloat{Pos: v.Pos, W32: true}
	}
	return &TNamed{Pos: v.Pos, Name: v.Name}
}
