package syntax

import "github.com/msorc/tygin/internal/diag"

// DeriveDecl is 'derive Json for order { max_qty as "maxQty", strict }':
// the checker writes the impl of the trait for the record or enum For
// (check/derive.go).
type DeriveDecl struct {
	Pos      diag.Pos // of 'derive'
	Trait    string
	TraitPos diag.Pos
	// TypeParams of 'derive[T: Json] Json for page[T];'.
	TypeParams []StaticParam
	For        TypeExpr
	Opts       []DeriveOpt
	Braces     bool // written with '{ .. }', even without an option
}

// DeriveOpt is one entry between the braces: 'field as "name"' (a variant
// in an enum), or 'strict' (As nil).
type DeriveOpt struct {
	Pos   diag.Pos // of the field, the variant or 'strict'
	Name  string   // as written: options are not renamed
	As    *string
	AsPos diag.Pos
}

// Strict is the 'strict' option, or nil.
func (d *DeriveDecl) Strict() *DeriveOpt {
	for i := range d.Opts {
		if d.Opts[i].As == nil {
			return &d.Opts[i]
		}
	}
	return nil
}

// isDerive tells whether 'derive' starts here: a keyword only at the top
// level, before a trait's name or '['.
func (p *parser) isDerive() bool {
	t, n := p.peek(), p.peekN(1)
	return t.Kind == Ident && t.Text == "derive" && (n.Kind == Ident || n.Text == "[" || n.Text == "for")
}

func (p *parser) deriveDecl() *DeriveDecl {
	d := &DeriveDecl{Pos: p.next().Pos}
	if p.accept("[") {
		d.TypeParams = p.typeParams(true)
	}
	if p.is("for") {
		panic(bail{diag.Errorf(p.peek().Pos, "expected the trait to derive, found 'for'").
			Note("write 'derive Json for order;'")})
	}
	tr := p.qident("the trait to derive")
	d.Trait, d.TraitPos = tr.Text, tr.Pos
	p.expect("for")
	d.For = p.typ()
	if p.accept(";") {
		return d
	}
	if !p.is("{") {
		panic(bail{diag.Errorf(p.peek().Pos, "expected ';' or '{' after 'derive %s for %s', found %s", d.Trait, TypeString(d.For), p.peek()).
			Note("the braces hold names for JSON and 'strict': derive Json for order { max_qty as \"maxQty\", strict }")})
	}
	p.next()
	d.Braces = true
	for !p.is("}") {
		d.Opts = append(d.Opts, p.deriveOpt(d))
		if !p.accept(",") {
			break
		}
	}
	p.expect("}")
	return d
}

func (p *parser) deriveOpt(d *DeriveDecl) DeriveOpt {
	n := p.ident("a field, a variant or 'strict'")
	o := DeriveOpt{Pos: n.Pos, Name: n.Text}
	if as := p.peek(); as.Kind != Ident || as.Text != "as" {
		if n.Text != "strict" {
			panic(bail{diag.Errorf(as.Pos, "expected 'as' after '%s', found %s", n.Text, as).
				Note("write '%s as \"name\"'; a field without an option keeps its own name in JSON", n.Text)})
		}
		if d.Strict() != nil {
			p.fail(n, "'strict' is given twice")
		}
		return o
	}
	p.next()
	s := p.peek()
	if s.Kind != StrLit {
		p.fail(s, "expected the name in JSON in quotes after 'as', found %s", s)
	}
	p.next()
	o.As, o.AsPos = &s.Text, s.Pos
	return o
}

// ParseGenerated parses source that the compiler wrote. Every token of
// line i (from 1) gets the position at(i).
func ParseGenerated(src string, at func(line int) diag.Pos) (*Program, *diag.Error) {
	toks, _, err := LexFile("", src)
	if err != nil {
		return nil, err
	}
	for i := range toks {
		toks[i].Pos, toks[i].End = at(toks[i].Pos.Line), diag.Pos{}
	}
	return (&parser{toks: toks, lay: newLayout()}).program()
}

// Fill copies d with the types and expressions that stand for the names in
// types and exprs.
func Fill(d *FnDecl, types map[string]TypeExpr, exprs map[string]Expr) *FnDecl {
	c := &cloner{sub: types, con: func(v *VarE) Expr {
		if e := exprs[v.Name]; e != nil {
			return CloneExpr(e)
		}
		return nil
	}}
	n := c.fn(d)
	if d.For != nil {
		n.For = c.ty(d.For)
		if t, ok := n.For.(*TNamed); ok && d.Owner != "" {
			n.Owner = t.Name
		}
	}
	return n
}

// SubstNames copies e with the expressions that look gives for names used
// as values (nil: the name stays). The caller sees to bound names.
func SubstNames(e Expr, look func(v *VarE) Expr) Expr {
	return (&cloner{con: look}).expr(e)
}
