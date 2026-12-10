package check

import (
	"fmt"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

type fail struct{ err *diag.Error }

func throw(e *diag.Error) { panic(fail{e}) }
func errf(p diag.Pos, format string, args ...any) {
	throw(diag.Errorf(p, format, args...))
}

// sym is what a name means inside a static expression.
type sym struct {
	term   static.Term // int/bool value
	arrLen static.Term // set if the name is an array
	other  string      // non-nil description if unusable statically
}

type lookupFn func(name string) (sym, bool)
type implicitFn func(name string, pos diag.Pos) static.Term

// conv translates a surface expression into a static term.
func conv(e syntax.Expr, look lookupFn, implicit implicitFn) static.Term {
	switch e := e.(type) {
	case *syntax.IntE:
		return static.Int(e.Val)
	case *syntax.BoolE:
		return static.Bool(e.Val)
	case *syntax.VarE:
		if s, ok := look(e.Name); ok {
			switch {
			case s.term != nil:
				return s.term
			case s.arrLen != nil:
				errf(e.Pos, "'%s' is an array; in a static expression write len(%s) for its length", e.Name, e.Name)
			default:
				errf(e.Pos, "'%s' (%s) cannot appear in a static expression", e.Name, s.other)
			}
		}
		if implicit != nil {
			return implicit(e.Name, e.Pos)
		}
		errf(e.Pos, "unknown name '%s' in static expression", e.Name)
	case *syntax.UnE:
		x := conv(e.X, look, implicit)
		if e.Op == "-" {
			wantSort(e.X, x, static.SInt)
			return static.Neg(x)
		}
		wantSort(e.X, x, static.SBool)
		return static.Not(x)
	case *syntax.BinE:
		l := conv(e.L, look, implicit)
		r := conv(e.R, look, implicit)
		switch e.Op {
		case "+", "-", "*":
			wantSort(e.L, l, static.SInt)
			wantSort(e.R, r, static.SInt)
			return static.Bin(e.Op, l, r)
		case "/", "%":
			wantSort(e.L, l, static.SInt)
			wantSort(e.R, r, static.SInt)
			if e.Op == "/" {
				return TruncDiv(l, r)
			}
			return TruncMod(l, r)
		case "<", "<=", ">", ">=":
			wantSort(e.L, l, static.SInt)
			wantSort(e.R, r, static.SInt)
			return static.Bin(e.Op, l, r)
		case "==", "!=":
			if l.Sort() != r.Sort() {
				errf(e.Pos, "cannot compare %s with %s", l.Sort(), r.Sort())
			}
			if e.Op == "==" {
				return static.Eq(l, r)
			}
			return static.Bin("distinct", l, r)
		case "&&", "||":
			wantSort(e.L, l, static.SBool)
			wantSort(e.R, r, static.SBool)
			if e.Op == "&&" {
				return static.And(l, r)
			}
			return static.Bin("or", l, r)
		}
	case *syntax.CallE:
		if e.Name == "len" && len(e.Args) == 1 {
			if v, ok := e.Args[0].(*syntax.VarE); ok {
				if s, ok := look(v.Name); ok && s.arrLen != nil {
					return s.arrLen
				}
			}
			errf(e.Pos, "len(...) in a static expression needs an array variable")
		}
		errf(e.Pos, "function calls are not allowed in static expressions (only len(a))")
	case *syntax.IfE:
		c := conv(e.Cond, look, implicit)
		wantSort(e.Cond, c, static.SBool)
		th := blockValue(e.Then)
		el := blockValue(e.Else)
		if th == nil || el == nil {
			errf(e.Pos, "a static 'if' needs a value in both branches")
		}
		a := conv(th, look, implicit)
		b := conv(el, look, implicit)
		if a.Sort() != b.Sort() {
			errf(e.Pos, "branches of static 'if' have different sorts")
		}
		return static.Ite(c, a, b)
	}
	errf(e.Info().Pos, "this expression is not allowed in a static (compile-time) position")
	return nil
}

func blockValue(e syntax.Expr) syntax.Expr {
	switch b := e.(type) {
	case *syntax.BlockE:
		if len(b.Stmts) == 0 {
			return b.Result
		}
		return nil
	case nil:
		return nil
	}
	return e
}

func wantSort(e syntax.Expr, t static.Term, s static.Sort) {
	if t.Sort() != s {
		errf(e.Info().Pos, "expected a static %s here, found %s", s, t.Sort())
	}
}

func elemKind(t syntax.TypeExpr) syntax.RKind {
	switch t := t.(type) {
	case *syntax.TInt:
		if t.Idx == nil {
			return syntax.RInt
		}
	case *syntax.TBool:
		if t.Idx == nil {
			return syntax.RBool
		}
	}
	errf(t.TPos(), "array elements must be plain 'int' or 'bool' in this version")
	return 0
}

func (c *checker) freshVar(display string, s static.Sort) *static.Var {
	c.counter++
	base := display
	clean := []byte{}
	for i := 0; i < len(base); i++ {
		ch := base[i]
		if ch == '_' || (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9') {
			clean = append(clean, ch)
		}
	}
	if len(clean) == 0 || (clean[0] >= '0' && clean[0] <= '9') {
		clean = append([]byte("t"), clean...)
	}
	return &static.Var{ID: fmt.Sprintf("%s_%d", clean, c.counter), Display: display, S: s}
}

func (c *checker) elabSig(d *syntax.FnDecl, index int) *Sig {
	s := &Sig{Decl: d, Index: index, Names: map[string]*static.Var{}}
	names := map[string]sym{}
	look := func(n string) (sym, bool) { x, ok := names[n]; return x, ok }
	addStatic := func(name string, sort static.Sort) *static.Var {
		v := c.freshVar(name, sort)
		s.Statics = append(s.Statics, v)
		s.Names[name] = v
		names[name] = sym{term: v}
		return v
	}
	implicit := func(name string, pos diag.Pos) static.Term {
		if name == "result" {
			errf(pos, "'result' is only available in 'ensures'")
		}
		return addStatic(name, static.SInt)
	}

	for _, sp := range d.StaticParams {
		if _, dup := names[sp.Name]; dup {
			errf(sp.Pos, "duplicate static parameter '%s'", sp.Name)
		}
		sort := static.SInt
		if sp.Sort == "bool" {
			sort = static.SBool
		}
		addStatic(sp.Name, sort)
	}
	// Pre-create indices for plain int/nat/bool params so that any
	// parameter type may refer to any of them (e.g. a: arr(int, n), n: nat).
	seen := map[string]bool{}
	for _, p := range d.Params {
		if seen[p.Name] {
			errf(p.Pos, "duplicate parameter '%s'", p.Name)
		}
		seen[p.Name] = true
		if _, clash := names[p.Name]; clash {
			errf(p.Pos, "parameter '%s' shadows a static parameter of the same name", p.Name)
		}
		switch t := p.Ty.(type) {
		case *syntax.TInt:
			if t.Idx == nil {
				addStatic(p.Name, static.SInt)
			}
		case *syntax.TNat:
			v := addStatic(p.Name, static.SInt)
			s.Hyps = append(s.Hyps, static.Bin(">=", v, static.Int(0)))
		case *syntax.TBool:
			if t.Idx == nil {
				addStatic(p.Name, static.SBool)
			}
		}
	}
	for _, p := range d.Params {
		ty := p.Ty
		borrow := false
		if r, ok := ty.(*syntax.TRef); ok {
			switch r.Inner.(type) {
			case *syntax.TArr, *syntax.TNamed:
			default:
				errf(r.Pos, "only arrays and records can be borrowed with '&'; ints and bools are copied")
			}
			borrow, ty = true, r.Inner
		}
		var et Ty
		switch t := ty.(type) {
		case *syntax.TInt:
			if t.Idx == nil {
				et = TyInt{s.Names[p.Name]}
			} else {
				idx := conv(t.Idx, look, implicit)
				wantSort(t.Idx, idx, static.SInt)
				et = TyInt{idx}
				names[p.Name] = sym{term: idx}
			}
		case *syntax.TNat:
			et = TyInt{s.Names[p.Name]}
		case *syntax.TBool:
			if t.Idx == nil {
				et = TyBool{s.Names[p.Name]}
			} else {
				idx := conv(t.Idx, look, implicit)
				wantSort(t.Idx, idx, static.SBool)
				et = TyBool{idx}
				names[p.Name] = sym{term: idx}
			}
		case *syntax.TArr:
			if d.Kind != syntax.KFn {
				errf(t.Pos, "lemmas and axioms take only int and bool parameters")
			}
			k := elemKind(t.Elem)
			n := conv(t.Len, look, implicit)
			wantSort(t.Len, n, static.SInt)
			et = TyArr{k, n}
			names[p.Name] = sym{arrLen: n}
		case *syntax.TNamed:
			if d.Kind != syntax.KFn {
				errf(t.Pos, "lemmas and axioms take only int and bool parameters")
			}
			rt := c.recType(t, look, implicit)
			et = rt
			names[p.Name] = sym{other: "a " + t.Name}
			s.Hyps = append(s.Hyps, c.invariants(rt)...)
		case *syntax.TTuple:
			errf(t.Pos, "tuples cannot be parameters; pass the parts separately")
		case *syntax.TUnit:
			et = TyUnit{}
			names[p.Name] = sym{other: "unit"}
		case *syntax.TStr:
			et = TyStr{}
			names[p.Name] = sym{other: "str"}
		case *syntax.TRef:
			errf(t.Pos, "'&&' types are not allowed")
		}
		s.Params = append(s.Params, ParamSig{Name: p.Name, Ty: et, Borrow: borrow})
	}
	// Array lengths are non-negative.
	for _, p := range s.Params {
		if a, ok := p.Ty.(TyArr); ok {
			s.Hyps = append(s.Hyps, static.Bin(">=", a.Len, static.Int(0)))
		}
	}
	for _, r := range d.Requires {
		t := conv(r, look, nil)
		wantSort(r, t, static.SBool)
		s.Hyps = append(s.Hyps, t)
	}
	if d.Decreases != nil {
		t := conv(d.Decreases, look, nil)
		wantSort(d.Decreases, t, static.SInt)
		s.Dec = t
	}

	// Results: unknown names become existentials.
	existential := func(name string, pos diag.Pos) static.Term {
		if x, ok := names[name]; ok && x.term != nil {
			return x.term
		}
		v := c.freshVar(name, static.SInt)
		s.RetVars = append(s.RetVars, v)
		names[name] = sym{term: v}
		return v
	}
	if d.Ret == nil {
		s.RetTy = TyUnit{}
	} else {
		if d.Kind != syntax.KFn {
			errf(d.Pos, "lemmas and axioms return nothing; state facts with 'ensures'")
		}
		var comps []Ty
		single := len(d.Ret.Tys) == 1
		for i, rty := range d.Ret.Tys {
			name := d.Ret.Names[i]
			if name != "" {
				if _, clash := names[name]; clash {
					errf(rty.TPos(), "result name '%s' clashes with a parameter or index", name)
				}
			}
			comps = append(comps, c.retComp(s, d, name, single, rty, names, look, existential))
		}
		if single {
			s.RetTy = comps[0]
		} else {
			s.RetTy = TyTup{comps}
		}
	}
	for _, e := range d.Ensures {
		t := conv(e, look, nil)
		wantSort(e, t, static.SBool)
		s.Ens = append(s.Ens, t)
	}
	return s
}

// retComp elaborates one result component and binds its name (or
// 'result' for a single unnamed result) for use in 'ensures'.
func (c *checker) retComp(s *Sig, d *syntax.FnDecl, name string, single bool, rty syntax.TypeExpr,
	names map[string]sym, look lookupFn, existential implicitFn) Ty {
	bindName := name
	if bindName == "" && single {
		bindName = "result"
		if _, taken := names["result"]; taken {
			bindName = ""
		}
	}
	display := bindName
	if display == "" {
		display = "result"
	}
	bind := func(sy sym) {
		if bindName != "" {
			names[bindName] = sy
		}
	}
	addExist := func(sort static.Sort) *static.Var {
		v := c.freshVar(display, sort)
		s.RetVars = append(s.RetVars, v)
		return v
	}
	switch t := rty.(type) {
	case *syntax.TInt:
		if t.Idx == nil {
			v := addExist(static.SInt)
			bind(sym{term: v})
			return TyInt{v}
		}
		idx := conv(t.Idx, look, existential)
		wantSort(t.Idx, idx, static.SInt)
		bind(sym{term: idx})
		return TyInt{idx}
	case *syntax.TNat:
		v := addExist(static.SInt)
		s.Ens = append(s.Ens, static.Bin(">=", v, static.Int(0)))
		bind(sym{term: v})
		return TyInt{v}
	case *syntax.TBool:
		if t.Idx == nil {
			v := addExist(static.SBool)
			bind(sym{term: v})
			return TyBool{v}
		}
		idx := conv(t.Idx, look, existential)
		wantSort(t.Idx, idx, static.SBool)
		bind(sym{term: idx})
		return TyBool{idx}
	case *syntax.TArr:
		k := elemKind(t.Elem)
		n := conv(t.Len, look, existential)
		wantSort(t.Len, n, static.SInt)
		bind(sym{arrLen: n})
		return TyArr{k, n}
	case *syntax.TNamed:
		rt := c.recType(t, look, existential)
		s.Ens = append(s.Ens, c.invariants(rt)...)
		bind(sym{other: "a " + t.Name})
		return rt
	case *syntax.TUnit:
		return TyUnit{}
	case *syntax.TStr:
		return TyStr{}
	case *syntax.TTuple:
		errf(t.Pos, "nested tuples are not supported")
	case *syntax.TRef:
		errf(t.Pos, "functions cannot return borrowed values; return the owned value instead")
	}
	return nil
}

// recType elaborates a record type use like order(0, p).
func (c *checker) recType(t *syntax.TNamed, look lookupFn, implicit implicitFn) TyRec {
	def, ok := c.recs[t.Name]
	if !ok {
		errf(t.Pos, "unknown type '%s'", t.Name)
	}
	if len(t.Args) != len(def.Params) {
		errf(t.Pos, "type '%s' takes %d index argument(s), got %d", t.Name, len(def.Params), len(t.Args))
	}
	idx := make([]static.Term, len(t.Args))
	for i, a := range t.Args {
		idx[i] = conv(a, look, implicit)
		wantSort(a, idx[i], def.Params[i].S)
	}
	return TyRec{t.Name, idx}
}

// invariants instantiates a record type's 'requires' clauses.
func (c *checker) invariants(t TyRec) []static.Term {
	def := c.recs[t.Name]
	m := def.inst(t.Idx)
	var out []static.Term
	for _, inv := range def.Inv {
		out = append(out, static.Subst(inv, m))
	}
	return out
}

func (c *checker) elabType(td *syntax.TypeDecl) *RecDef {
	if _, dup := c.recs[td.Name]; dup {
		errf(td.Pos, "type '%s' is defined twice", td.Name)
	}
	switch td.Name {
	case "int", "bool", "nat", "unit", "str", "arr":
		errf(td.Pos, "'%s' is a built-in type", td.Name)
	}
	def := &RecDef{Decl: td}
	names := map[string]sym{}
	look := func(n string) (sym, bool) { x, ok := names[n]; return x, ok }
	for _, sp := range td.Params {
		if _, dup := names[sp.Name]; dup {
			errf(sp.Pos, "duplicate index '%s'", sp.Name)
		}
		sort := static.SInt
		if sp.Sort == "bool" {
			sort = static.SBool
		}
		v := c.freshVar(sp.Name, sort)
		def.Params = append(def.Params, v)
		names[sp.Name] = sym{term: v}
	}
	for _, r := range td.Requires {
		t := conv(r, look, nil)
		wantSort(r, t, static.SBool)
		def.Inv = append(def.Inv, t)
	}
	seen := map[string]bool{}
	for _, f := range td.Fields {
		if seen[f.Name] {
			errf(f.Pos, "duplicate field '%s'", f.Name)
		}
		seen[f.Name] = true
		fd := FieldDef{Name: f.Name}
		switch t := f.Ty.(type) {
		case *syntax.TInt:
			fd.Kind = syntax.RInt
			if t.Idx != nil {
				fd.Idx = conv(t.Idx, look, nil)
				wantSort(t.Idx, fd.Idx, static.SInt)
			}
		case *syntax.TNat:
			fd.Kind, fd.Nat = syntax.RInt, true
		case *syntax.TBool:
			fd.Kind = syntax.RBool
			if t.Idx != nil {
				fd.Idx = conv(t.Idx, look, nil)
				wantSort(t.Idx, fd.Idx, static.SBool)
			}
		case *syntax.TStr:
			fd.Kind = syntax.RStr
		default:
			errf(f.Ty.TPos(), "record fields must be int, nat, bool or str in this version")
		}
		def.Fields = append(def.Fields, fd)
	}
	return def
}
