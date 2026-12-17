package syntax

import "github.com/msorc/tygin/internal/diag"

// ConstDecl is 'const NAME = e' or 'const NAME: T = e': a name for a
// value known at compile time. The checker computes it and puts a
// literal in place of every use (check/consts.go), so nothing after it
// knows constants.
type ConstDecl struct {
	Pos  diag.Pos // of the name
	Name string
	Pub  bool     // 'pub const': files that import this one may name it
	Ty   TypeExpr // nil: the type of Val
	Val  Expr
}

// isConst tells whether 'const' starts here: a keyword only at the top
// level, where no declaration starts with another name.
func (p *parser) isConst() bool {
	t := p.peek()
	return t.Kind == Ident && t.Text == "const"
}

func (p *parser) constDecl() *ConstDecl {
	p.next()
	name := p.ident("a constant name")
	cd := &ConstDecl{Pos: name.Pos, Name: name.Text}
	if p.accept(":") {
		cd.Ty = p.typ()
	}
	p.expect("=")
	cd.Val = p.expr()
	p.accept(";")
	return cd
}

// SubstConsts replaces every use of a constant in prog's declarations
// by the literal that look gives for it (nil: the name is not a
// constant there). Declarations that use none are left as they are;
// the others keep their identity but get new bodies and types.
func SubstConsts(prog *Program, look func(v *VarE) Expr) {
	hit := false
	c := &cloner{con: func(v *VarE) Expr {
		e := look(v)
		hit = hit || e != nil
		return e
	}}
	ty := func(t *TypeExpr) {
		if hit = false; *t != nil {
			if n := c.ty(*t); hit {
				*t = n
			}
		}
	}
	expr := func(e *Expr) {
		if hit = false; *e != nil {
			if n := c.expr(*e); hit {
				*e = n
			}
		}
	}
	exprs := func(es []Expr) {
		for i := range es {
			expr(&es[i])
		}
	}
	fn := func(d *FnDecl) {
		for i := range d.Params {
			ty(&d.Params[i].Ty)
		}
		if d.Ret != nil {
			for i := range d.Ret.Tys {
				ty(&d.Ret.Tys[i])
			}
		}
		exprs(d.Requires)
		exprs(d.Ensures)
		exprs(d.Decreases)
		expr(&d.Body)
		ty(&d.For)
	}
	for _, ed := range prog.Enums {
		for i := range ed.Variants {
			v := &ed.Variants[i]
			for j := range v.Fields {
				ty(&v.Fields[j].Ty)
			}
			expr(&v.Where)
		}
	}
	for _, td := range prog.Types {
		for i := range td.Fields {
			ty(&td.Fields[i].Ty)
		}
		exprs(td.Requires)
	}
	for _, td := range prog.Traits {
		for _, d := range td.Methods {
			fn(d)
		}
	}
	for _, d := range prog.Decls {
		fn(d)
	}
}

// PlainType copies t with every literal that stands for a constant
// spelled as a plain literal.
func PlainType(t TypeExpr) TypeExpr { return (&cloner{plain: true}).ty(t) }

// Binders calls f on every value name that d binds anywhere inside it:
// parameters, results, lets, match bindings, quantified variables, ...
func Binders(d *FnDecl, f func(name string, pos diag.Pos)) {
	statics := func(sps []StaticParam) {
		for _, sp := range sps {
			f(sp.Name, sp.Pos)
		}
	}
	ret := func(r *Ret, at diag.Pos) {
		if r == nil {
			return
		}
		for i, n := range r.Names {
			if n != "" {
				if i < len(r.Tys) && r.Tys[i] != nil {
					at = r.Tys[i].TPos()
				}
				f(n, at)
			}
		}
	}
	var tuple func(s *LetTupS)
	tuple = func(s *LetTupS) {
		for i, n := range s.Names {
			if i < len(s.Sub) && s.Sub[i] != nil {
				tuple(s.Sub[i])
			} else if n != "_" {
				f(n, s.NamePos[i])
			}
		}
	}
	visit := func(x Expr) {
		switch x := x.(type) {
		case *BlockE:
			for _, s := range x.Stmts {
				switch s := s.(type) {
				case *LetS:
					f(s.Name, s.Pos)
				case *VarS:
					f(s.Name, s.Pos)
				case *ForS:
					if s.Var != "" {
						f(s.Var, s.VarPos)
					}
					if s.Elem != "" {
						f(s.Elem, s.ElemPos)
					}
				case *LetTupS:
					tuple(s)
				case *LetRecS:
					for _, fp := range s.Fields {
						f(fp.Name, fp.Pos)
					}
				}
			}
		case *MatchE:
			for _, a := range x.Arms {
				for i, b := range a.Binds {
					f(b, a.BindPos[i])
				}
			}
		case *QuantE:
			for i, v := range x.Vars {
				f(v, x.VarPos[i])
			}
		case *ClosureE:
			for _, p := range x.Params {
				f(p.Name, p.Pos)
			}
			ret(x.Ret, x.Pos)
		case *SelectE:
			for _, a := range x.Arms {
				if a.Bind != "" {
					f(a.Bind, a.BindPos)
				}
			}
		}
	}
	statics(d.TypeParams)
	statics(d.StaticParams)
	for _, p := range d.Params {
		f(p.Name, p.Pos)
	}
	ret(d.Ret, d.Pos)
	for _, e := range d.Requires {
		walk(e, visit)
	}
	for _, e := range d.Ensures {
		walk(e, visit)
	}
	walk(d.Body, visit)
}

// Walk calls f on e and every expression inside it, statements included.
func Walk(e Expr, f func(Expr)) { walk(e, f) }

// ConstOf is the name of the constant that the literal e stands for, or
// "" (a written literal, or another expression).
func ConstOf(e Expr) string {
	switch e := e.(type) {
	case *IntE:
		return e.Const
	case *BoolE:
		return e.Const
	case *FloatE:
		return e.Const
	case *StrE:
		return e.Const
	}
	return ""
}
