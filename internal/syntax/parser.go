package syntax

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/msorc/tygin/internal/diag"
)

type parser struct {
	toks       []Token
	i          int
	noStruct   bool // in the head of an if/while/for/match or a clause: 'x {' starts the block (see bracketed)
	fieldsNext bool // in the requires of a type: its fields follow, "{ name: type"
	// noClauses is set while a function's result type is parsed: a
	// 'requires' there belongs to the function, not to a function type
	// (a result fn type with a contract is written in parentheses).
	noClauses bool
	proof     bool // parsing the signature of a spec fn, lemma or axiom: 'real' is a type
	inTrait   bool // parsing a trait's method signatures: no bodies
	inImpl    bool // parsing a function of an impl block
	lay       *Layout
	aliases   map[string]bool // aliases of qualified imports (see qualify)
}

// Parse lexes and parses a whole program.
func Parse(src string) (*Program, *diag.Error) { return ParseFile("", src) }

// ParseFile parses a program from a named file: positions carry file
// (empty for the root file), and comments are kept in Program.Comments.
func ParseFile(file, src string) (*Program, *diag.Error) {
	toks, comments, err := LexFile(file, src)
	if err != nil {
		return nil, err
	}
	p := &parser{toks: toks, lay: newLayout()}
	prog, err := p.program()
	if prog != nil {
		prog.Comments = comments
		prog.Layout = p.lay
	}
	return prog, err
}

func newLayout() *Layout {
	return &Layout{
		Ends:    map[any]diag.Pos{},
		Parens:  map[Expr]bool{},
		IntText: map[*IntE]string{},
		StrText: map[Expr]string{},
		EqBody:  map[*FnDecl]bool{},
		Opens:   map[any]diag.Pos{},
	}
}

// last is the position of the last consumed token.
func (p *parser) last() diag.Pos {
	if p.i == 0 {
		return p.toks[0].Pos
	}
	if t := p.toks[p.i-1]; t.End.Line > 0 {
		return t.End
	}
	return p.toks[p.i-1].Pos
}

func (p *parser) end(n any) { p.lay.Ends[n] = p.last() }

// plainStr is the string token t of an 'import', 'link' or 'extern': it
// is written between "..." quotes only, as it names a file or a
// C symbol.
func (p *parser) plainStr(t Token) Token {
	if t.Raw != "" && t.Kind == StrLit {
		p.fail(t, "a path or a C name is written \"...\", not between \"\"\" quotes")
	}
	return t
}

type bail struct{ err *diag.Error }

func (p *parser) peek() Token { return p.toks[p.i] }
func (p *parser) peekN(n int) Token {
	if p.i+n < len(p.toks) {
		return p.toks[p.i+n]
	}
	return p.toks[len(p.toks)-1]
}
func (p *parser) next() Token {
	t := p.toks[p.i]
	if t.Kind != EOF {
		p.i++
	}
	return t
}
func (p *parser) is(text string) bool {
	t := p.peek()
	return (t.Kind == Punct || t.Kind == Keyword) && t.Text == text
}
func (p *parser) accept(text string) bool {
	if p.is(text) {
		p.next()
		return true
	}
	return false
}
func (p *parser) fail(t Token, format string, args ...any) {
	panic(bail{diag.Errorf(t.Pos, format, args...)})
}
func (p *parser) expect(text string) Token {
	if !p.is(text) {
		p.fail(p.peek(), "expected '%s', found %s", text, p.peek())
	}
	return p.next()
}

// tuplePart reports whether s is a tuple part number as written after
// a '.': decimal digits without a leading zero (t.0, t.1, ...).
func tuplePart(s string) bool {
	if s == "" || len(s) > 2 || (len(s) > 1 && s[0] == '0') {
		return false
	}
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

func (p *parser) ident(what string) Token {
	t := p.qident(what)
	if strings.Contains(t.Text, ".") {
		p.fail(t, "expected %s, found the qualified name '%s'", what, t.Text)
	}
	return t
}

// qident is ident that also accepts a qualified name 'alias.name'.
func (p *parser) qident(what string) Token {
	t := p.peek()
	if t.Kind != Ident {
		p.fail(t, "expected %s, found %s", what, t)
	}
	return p.next()
}

// qualify joins 'alias . name' into one identifier token 'alias.name'
// for every alias of a qualified import, so a qualified name works
// wherever a plain one does (calls, types, variants, patterns). A name
// after a '.' is a field and is left alone.
func (p *parser) qualify(ims []Import) {
	aliases := map[string]bool{}
	for _, im := range ims {
		if im.Alias != "" {
			aliases[im.Alias] = true
		}
	}
	p.aliases = aliases
	if len(aliases) == 0 {
		return
	}
	p.toks = append(append([]Token(nil), p.toks[:p.i]...), qualifyToks(p.toks[p.i:], aliases)...)
}

func qualifyToks(in []Token, aliases map[string]bool) []Token {
	var toks []Token
	for i := 0; i < len(in); i++ {
		t := in[i]
		afterDot := len(toks) > 0 && toks[len(toks)-1].Kind == Punct && toks[len(toks)-1].Text == "."
		if t.Kind == Ident && aliases[t.Text] && !afterDot && i+2 < len(in) &&
			in[i+1].Kind == Punct && in[i+1].Text == "." && in[i+2].Kind == Ident {
			t.Text += "." + in[i+2].Text
			i += 2
		}
		toks = append(toks, t)
	}
	return toks
}

func (p *parser) program() (prog *Program, err *diag.Error) {
	defer func() {
		if r := recover(); r != nil {
			b, ok := r.(bail)
			if !ok {
				panic(r)
			}
			prog, err = nil, b.err
		}
	}()
	prog = &Program{}
	for p.is("import") || p.isPubImport() || p.isLink() || p.isOverflow() || p.isCheckedLine() {
		if p.isCheckedLine() {
			t := p.next()
			if prog.Checked {
				p.fail(t, "this file already has a 'checked' line")
			}
			p.accept(";")
			prog.Checked, prog.CheckedPos = true, t.Pos
			continue
		}
		if p.isOverflow() {
			t := p.next()
			m := p.next()
			if prog.Overflow != "" {
				p.fail(t, "this file already has an 'overflow' line")
			}
			p.accept(";")
			prog.Overflow, prog.OverflowPos = m.Text, t.Pos
			continue
		}
		if p.isLink() {
			t := p.next()
			path := p.plainStr(p.next())
			if path.Text == "" || path.Text[0] == '-' || strings.ContainsAny(path.Text, " \t\n") {
				p.fail(path, "'link' takes a library name like \"m\" or a file like \"glue.c\", found %s", path)
			}
			p.accept(";")
			prog.Links = append(prog.Links, Link{Path: path.Text, Pos: t.Pos})
			continue
		}
		t := p.next()
		pub := t.Text == "pub"
		if pub {
			p.next() // 'import'
		}
		path := p.peek()
		if path.Kind != StrLit {
			p.fail(path, "expected a file path in quotes after 'import', found %s", path)
		}
		p.plainStr(p.next())
		im := Import{Path: path.Text, Pos: t.Pos, Pub: pub}
		if a := p.peek(); a.Kind == Ident && a.Text == "as" {
			if pub {
				panic(bail{diag.Errorf(a.Pos, "'pub import' takes no 'as'").
					Note("'pub import' passes the imported file's pub names on to this file's importers unqualified; import it with 'as' without 'pub' to use it qualified here")})
			}
			p.next()
			im.Alias = p.ident("a name for the import after 'as'").Text
		}
		p.accept(";")
		prog.Imports = append(prog.Imports, im)
	}
	p.qualify(prog.Imports)
	for p.peek().Kind != EOF {
		start := p.peek().Pos
		var it Item
		var pubTok *Token
		if p.is("pub") {
			t := p.next()
			pubTok = &t
		}
		switch {
		case p.is("import"):
			p.fail(p.peek(), "'import' must come before all declarations")
		case p.isLink():
			p.fail(p.peek(), "'link' must come before all declarations (with the imports)")
		case p.is("extern") && p.peekN(1).Kind == Ident && p.peekN(1).Text == "struct":
			td := p.externStruct()
			prog.Types = append(prog.Types, td)
			it.Type = td
		case p.is("extern") && p.peekN(1).Text == "type":
			xd := p.externType()
			prog.Externs = append(prog.Externs, xd)
			it.Extern = xd
		case p.isConst():
			cd := p.constDecl()
			prog.Consts = append(prog.Consts, cd)
			it.Const = cd
		case p.isOperator():
			od := p.operatorDecl()
			prog.Operators = append(prog.Operators, od)
			it.Operator = od
		case p.isDerive():
			dd := p.deriveDecl()
			prog.Derives = append(prog.Derives, dd)
			it.Derive = dd
		case p.is("type"):
			td := p.typeDecl()
			prog.Types = append(prog.Types, td)
			it.Type = td
		case p.is("enum"):
			ed := p.enumDecl()
			prog.Enums = append(prog.Enums, ed)
			it.Enum = ed
		case p.isTrait():
			td := p.traitDecl()
			prog.Traits = append(prog.Traits, td)
			it.Trait = td
		case p.is("impl"):
			p.next()
			var tps []StaticParam
			if p.accept("[") {
				// 'impl[T: Hash] Hash for option[T]': a generic impl.
				tps = p.typeParams(true)
			}
			owner := p.qident("a type name")
			ib := &ImplBlock{Pos: start, Type: owner.Text, TypeParams: tps}
			if tps != nil && !p.is("for") {
				panic(bail{diag.Errorf(p.peek().Pos, "only an impl of a trait takes type parameters, like 'impl[T: Hash] Hash for box[T]'").
					Note("the functions of 'impl %s' are generic one by one: 'fn get[T: Copy](b: &%s[T]) -> T'", owner.Text, owner.Text)})
			}
			if p.accept("for") {
				// 'impl Tr for T': the trait's methods for type T.
				ib.Trait, ib.Type = owner.Text, ""
				ib.For = p.typ()
				if n, ok := ib.For.(*TNamed); ok {
					ib.Type = n.Name
				}
			}
			p.expect("{")
			for !p.is("}") {
				if p.peek().Kind == EOF {
					p.fail(p.peek(), "unterminated 'impl' block")
				}
				if p.is("extern") {
					p.fail(p.peek(), "an extern fn cannot be inside 'impl'; declare it at the top level and call it from the impl's functions")
				}
				if p.is("type") {
					if ib.Trait == "" {
						panic(bail{diag.Errorf(p.peek().Pos, "'type' inside 'impl %s' binds an associated type, which only an impl of a trait has", ib.Type).
							Note("declare types at the top level; 'impl Tr for %s { type Item = int; ... }' binds a trait's associated type", ib.Type)})
					}
					ab := p.assocBind()
					ab.Trait, ab.For = ib.Trait, CloneType(ib.For)
					ab.ImplParams = CloneParams(ib.TypeParams)
					prog.AssocBinds = append(prog.AssocBinds, ab)
					ib.Types = append(ib.Types, ab)
					continue
				}
				pub := false
				if p.is("pub") {
					t := p.next()
					if ib.Trait != "" {
						panic(bail{diag.Errorf(t.Pos, "the functions of 'impl %s for ...' take no 'pub'", ib.Trait).
							Note("a trait's methods are visible wherever the trait is; write 'pub trait %s' where it is declared", ib.Trait)})
					}
					pub = true
				}
				p.inImpl = true
				d := p.decl()
				p.inImpl = false
				d.Pub = pub
				d.Owner = ib.Type
				if ib.Trait != "" {
					d.Trait, d.For = ib.Trait, CloneType(ib.For)
					d.ImplParams = CloneParams(ib.TypeParams)
				}
				prog.Decls = append(prog.Decls, d)
				ib.Fns = append(ib.Fns, d)
			}
			p.expect("}")
			ib.End = p.last()
			it.Impl = ib
		default:
			d := p.decl()
			prog.Decls = append(prog.Decls, d)
			it.Fn = d
		}
		if pubTok != nil {
			p.markPub(*pubTok, &it)
		}
		it.Pos, it.End = start, p.last()
		prog.Items = append(prog.Items, it)
	}
	return prog, nil
}

// isPubImport tells whether 'pub import' starts here.
func (p *parser) isPubImport() bool {
	return p.is("pub") && p.peekN(1).Kind == Keyword && p.peekN(1).Text == "import"
}

// markPub applies a 'pub' written before the item it.
func (p *parser) markPub(t Token, it *Item) {
	switch {
	case it.Enum != nil:
		it.Enum.Pub = true
	case it.Type != nil:
		it.Type.Pub = true
	case it.Extern != nil:
		it.Extern.Pub = true
	case it.Trait != nil:
		it.Trait.Pub = true
	case it.Const != nil:
		it.Const.Pub = true
	case it.Fn != nil:
		d := it.Fn
		if d.Test || d.Bench {
			p.fail(t, "a test or bench fn takes no 'pub': 'tygin test' runs it from its own file")
		}
		if d.Name == "main" {
			p.fail(t, "'main' takes no 'pub': it is where the program starts, not a function other files call")
		}
		d.Pub = true
	case it.Impl != nil:
		panic(bail{diag.Errorf(t.Pos, "an impl takes no 'pub'").
			Note("an impl of a trait is visible wherever its trait and type are; in 'impl T { ... }' write 'pub' before each function that other files may call")})
	case it.Operator != nil:
		panic(bail{diag.Errorf(t.Pos, "an 'operator' line takes no 'pub'").
			Note("an operator applies wherever its types are visible; make the function it names 'pub' if other files call it by name")})
	case it.Derive != nil:
		panic(bail{diag.Errorf(t.Pos, "a 'derive' takes no 'pub'").
			Note("what it writes is visible wherever the trait and the type are")})
	}
}

// isTrait tells whether 'trait Name {' starts here ('trait' is not a
// keyword: it is one only at the top level, before a name and '{').
func (p *parser) isTrait() bool {
	t := p.peek()
	return t.Kind == Ident && t.Text == "trait" && p.peekN(1).Kind == Ident && (p.peekN(2).Text == "{" || p.peekN(2).Text == ":")
}

// traitDecl parses 'trait Name: Super + Other { fn m(x: &Self, ...) ->
// T requires .. ensures ..; ... }': method signatures, each with an
// optional default body.
func (p *parser) traitDecl() *TraitDecl {
	t := p.next()
	name := p.ident("a trait name")
	td := &TraitDecl{Pos: t.Pos, Name: name.Text}
	if p.accept(":") {
		for {
			st := p.qident("a supertrait (a trait, or Eq, Ord, Copy, Show)")
			for _, s := range td.Supers {
				if s == st.Text {
					p.fail(st, "supertrait '%s' is given twice", st.Text)
				}
			}
			td.Supers = append(td.Supers, st.Text)
			if !p.accept("+") {
				break
			}
		}
	}
	p.expect("{")
	for !p.is("}") {
		if p.peek().Kind == EOF {
			p.fail(p.peek(), "unterminated 'trait' block")
		}
		if p.is("type") {
			td.Assoc = append(td.Assoc, p.assocDecl())
			continue
		}
		if p.is("pub") {
			panic(bail{diag.Errorf(p.peek().Pos, "a trait's methods take no 'pub'").
				Note("they are visible wherever the trait is: write 'pub trait %s'", td.Name)})
		}
		if !p.is("fn") {
			p.fail(p.peek(), "a trait holds method signatures 'fn name(x: &Self, ...) -> T' and associated types 'type Item;', found %s", p.peek())
		}
		saved := p.inTrait
		p.inTrait = true
		d := p.decl()
		p.inTrait = saved
		d.Trait = td.Name
		td.Methods = append(td.Methods, d)
	}
	p.expect("}")
	p.end(td)
	return td
}

// assocDecl parses 'type Name;' or 'type Name: Bound + Other;' in a trait.
func (p *parser) assocDecl() *AssocDecl {
	t := p.expect("type")
	name := p.ident("the name of an associated type")
	ad := &AssocDecl{Pos: t.Pos, Name: name.Text}
	if p.accept(":") {
		var eqs []AssocEq
		ad.Bounds, eqs = p.boundList(name.Text)
		if len(eqs) > 0 {
			panic(bail{diag.Errorf(eqs[0].Pos, "an associated type's bounds cannot fix '%s' ('%s[%s = ...]')", eqs[0].Name, eqs[0].Bound, eqs[0].Name).
				Note("equality constraints go on a function's type parameters: 'fn f[I: %s[%s = int]](..)'", eqs[0].Bound, eqs[0].Name)})
		}
	}
	if p.is("=") {
		panic(bail{diag.Errorf(p.peek().Pos, "an associated type has no default: each impl binds it ('type %s = int;')", name.Text).
			Note("declare it 'type %s;' (or with bounds, 'type %s: Ord + Copy;') in the trait", name.Text, name.Text)})
	}
	p.expect(";")
	p.end(ad)
	return ad
}

// assocBind parses 'type Name = T;' in an impl of a trait.
func (p *parser) assocBind() *AssocBind {
	t := p.expect("type")
	name := p.ident("the name of an associated type")
	ab := &AssocBind{Pos: t.Pos, Name: name.Text}
	if !p.is("=") {
		panic(bail{diag.Errorf(p.peek().Pos, "expected '=' and a type after 'type %s' in an impl, found %s", name.Text, p.peek()).
			Note("an impl binds each associated type of its trait: 'type %s = int;'", name.Text)})
	}
	p.next()
	ab.Ty = p.typ()
	p.expect(";")
	p.end(ab)
	return ab
}

// boundList parses 'Ord + Copy + Hash' (the bounds of what).
func (p *parser) boundList(what string) ([]string, []AssocEq) {
	var out []string
	var eqs []AssocEq
	for {
		bt := p.qident("a bound (Eq, Ord, Copy, Show or a trait)")
		for _, b := range out {
			if b == bt.Text {
				p.fail(bt, "bound '%s' is given twice", bt.Text)
			}
		}
		out = append(out, bt.Text)
		eqs = append(eqs, p.boundEqs(bt)...)
		if !p.accept("+") {
			return out, eqs
		}
	}
}

// boundEqs parses the equality constraints after a trait bound
// ('Iter[Item = int, Key = str]'), if any.
func (p *parser) boundEqs(bt Token) []AssocEq {
	if !p.is("[") {
		return nil
	}
	p.next()
	var out []AssocEq
	p.bracketed(func() {
		for !p.is("]") {
			nt := p.ident("the name of an associated type")
			if !p.is("=") {
				panic(bail{diag.Errorf(p.peek().Pos, "expected '=' after '%s' in '%s[...]'", nt.Text, bt.Text).
					Note("a bound fixes associated types by name: '%s[%s = int]'", bt.Text, nt.Text)})
			}
			p.next()
			out = append(out, AssocEq{Bound: bt.Text, Name: nt.Text, Ty: p.typ(), Pos: nt.Pos})
			if !p.accept(",") {
				break
			}
		}
	})
	p.expect("]")
	if len(out) == 0 {
		p.fail(bt, "'%s[]' fixes nothing; write '%s' or '%s[Item = int]'", bt.Text, bt.Text, bt.Text)
	}
	return out
}

// projs parses the '.Name' parts after the base of an associated type
// ('T.Item', 'T.Item.Key').
func (p *parser) projs(base TypeExpr) TypeExpr {
	for p.is(".") && p.peekN(1).Kind == Ident {
		p.next()
		n := p.next()
		base = &TProj{Pos: base.TPos(), Base: base, Name: n.Text}
	}
	return base
}

// isLink tells whether a 'link "..."' line starts here ('link' is not
// a keyword: it is one only before a string at the top level).
func (p *parser) isLink() bool {
	t := p.peek()
	return t.Kind == Ident && t.Text == "link" && p.peekN(1).Kind == StrLit
}

// isOverflow tells whether an 'overflow off|warn|check' line starts here
// (a contextual word, only in the header, only before one of the three).
func (p *parser) isOverflow() bool {
	t, m := p.peek(), p.peekN(1)
	return t.Kind == Ident && t.Text == "overflow" && m.Kind == Ident &&
		(m.Text == "off" || m.Text == "warn" || m.Text == "check")
}

// isCheckedLine tells whether the file header line 'checked' starts
// here: the word alone on its line (or followed by ';'), so that it is
// not the start of a 'checked fn' declaration.
func (p *parser) isCheckedLine() bool {
	t, n := p.peek(), p.peekN(1)
	return t.Kind == Ident && t.Text == "checked" && (n.Text == ";" && n.Kind != StrLit || n.Kind == EOF || n.Pos.Line > t.Pos.Line)
}

// externType parses 'extern type name drop "c_function"'.
func (p *parser) externType() *ExternTypeDecl {
	t := p.expect("extern")
	p.expect("type")
	name := p.ident("a type name")
	xd := &ExternTypeDecl{Pos: t.Pos, Name: name.Text}
	if d := p.peek(); d.Kind != Ident || d.Text != "drop" || p.peekN(1).Kind != StrLit {
		panic(bail{diag.Errorf(d.Pos, "expected 'drop \"c_function\"' after 'extern type %s', found %s", name.Text, d).
			Note("a handle is linear and free(h) must release it: name the C function 'void f(void *)' that does, e.g. extern type %s drop \"%s_free\"", name.Text, name.Text)})
	}
	p.next()
	xd.Drop = p.plainStr(p.next()).Text
	if !cIdent(xd.Drop) {
		p.fail(p.toks[p.i-1], "the drop function %q is not a C identifier", xd.Drop)
	}
	p.accept(";")
	p.end(xd)
	return xd
}

// externStruct parses 'extern struct name { field: T, ... }': a C
// struct passed by value (check/cstruct.go); 'extern struct name[T:
// type] { ... }' is generic.
func (p *parser) externStruct() *TypeDecl {
	t := p.expect("extern")
	p.next() // struct
	name := p.ident("a struct name")
	td := &TypeDecl{Pos: t.Pos, Name: name.Text, CStruct: true}
	if p.accept("[") {
		td.TypeParams = p.typeParams(false)
	}
	if p.is("(") {
		p.fail(p.peek(), "an extern struct takes no indices: contracts name its fields (s.x)")
	}
	p.lay.Opens[td] = p.expect("{").Pos
	for !p.is("}") {
		pub := p.accept("pub")
		fn := p.ident("a field name")
		p.expect(":")
		ty := p.typ()
		td.Fields = append(td.Fields, FieldDecl{Name: fn.Text, Ty: ty, Pos: fn.Pos, Pub: pub})
		switch ty := ty.(type) {
		case *TInt:
			if ty.Idx != nil {
				p.fail(Token{Pos: ty.Pos, Text: "int"}, "a field of an extern struct is a plain C value: write 'int', not an index")
			}
		case *TNat, *TU64, *TI128:
			if u, ok := ty.(*TU64); ok && u.Idx != nil {
				p.fail(Token{Pos: u.Pos, Text: "u64"}, "a field of an extern struct is a plain C value: write 'u64', not an index")
			}
			if w, ok := ty.(*TI128); ok && w.Idx != nil {
				p.fail(Token{Pos: w.Pos, Text: "i128"}, "a field of an extern struct is a plain C value: write 'i128', not an index")
			}
		case *TBool:
			if ty.Idx != nil {
				p.fail(Token{Pos: ty.Pos, Text: "bool"}, "a field of an extern struct is a plain C value: write 'bool', not an index")
			}
		}
		if !p.accept(",") {
			break
		}
	}
	if len(td.Fields) == 0 {
		p.fail(p.peek(), "an extern struct needs at least one field: C has no empty structs")
	}
	p.expect("}")
	p.end(td)
	return td
}

// cIdent tells whether s is a C identifier.
func cIdent(s string) bool {
	for i, c := range s {
		if !(c == '_' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || i > 0 && c >= '0' && c <= '9') {
			return false
		}
	}
	return s != ""
}

// typeParams parses '[T: type, U: type]' after the '[' of a type
// declaration or an impl; only an impl's may fix associated types
// ('impl[A: Iter, B: Iter[Item = A.Item]]').
func (p *parser) typeParams(impl bool) []StaticParam {
	sps := p.staticParams("]", "a type parameter name")
	for i, sp := range sps {
		if sp.Proj != nil {
			panic(bail{diag.Errorf(sp.Pos, "bounds on an associated type ('%s: ...') go in a function's brackets", sp.Name).
				Note("a generic type or impl bounds its own type parameters only")})
		}
		if len(sp.Eqs) > 0 && !impl {
			eq := sp.Eqs[0]
			panic(bail{diag.Errorf(eq.Pos, "'%s[%s = ...]' fixes an associated type, which only a function's or an impl's type parameters may do", eq.Bound, eq.Name).
				Note("bound '%s' by '%s' here, and fix '%s' on the functions that use it: 'fn f[%s: %s[%s = int]](..)'", sp.Name, eq.Bound, eq.Name, sp.Name, eq.Bound, eq.Name)})
		}
		switch sp.Sort {
		case "type":
		case "int", "bool", "nat":
			p.fail(Token{Pos: sp.Pos, Text: sp.Name}, "a generic type takes type parameters only ('%s: type' or '%s: Ord'); index parameters go in parentheses", sp.Name, sp.Name)
		default: // '[K: Hash]': a bound (a trait, checked by the checker)
			sps[i].Sort, sps[i].Bounds = "type", []string{sp.Sort}
		}
	}
	return sps
}

func (p *parser) typeDecl() *TypeDecl {
	t := p.expect("type")
	name := p.ident("a type name")
	td := &TypeDecl{Pos: t.Pos, Name: name.Text}
	if p.accept("[") {
		td.TypeParams = p.typeParams(false)
	}
	if p.accept("(") {
		td.Params = p.staticParams(")", "a type index name")
	}
	for p.accept("requires") {
		p.fieldsNext = true
		td.Requires = append(td.Requires, p.clause())
		p.fieldsNext = false
	}
	p.lay.Opens[td] = p.expect("{").Pos
	for !p.is("}") {
		pub := p.accept("pub")
		fn := p.ident("a field name")
		p.expect(":")
		td.Fields = append(td.Fields, FieldDecl{Name: fn.Text, Ty: p.typ(), Pos: fn.Pos, Pub: pub})
		if !p.accept(",") {
			break
		}
	}
	p.expect("}")
	p.end(td)
	return td
}

// staticParams parses 'name[: sort], ...' up to and including close.
// A sort is int, bool or an enum name.
func (p *parser) staticParams(close, what string) []StaticParam {
	var out []StaticParam
	for !p.is(close) {
		if close == "]" && (p.is("(") || p.peek().Kind == Ident && p.peekN(1).Kind == Punct && p.peekN(1).Text == ".") {
			// 'I.Item: Ord + Copy': bounds on an associated type.
			pos := p.peek().Pos
			pt, ok := p.typ().(*TProj)
			if !ok {
				p.fail(Token{Pos: pos}, "expected a type parameter or an associated type like 'T.Item'")
			}
			if !p.accept(":") {
				panic(bail{diag.Errorf(p.peek().Pos, "expected ':' and bounds after '%s'", TypeString(pt)).
					Note("bounds on an associated type go in the brackets: '%s: Ord + Copy'", TypeString(pt))})
			}
			bounds, eqs := p.boundList(TypeString(pt))
			out = append(out, StaticParam{Name: TypeString(pt), Sort: "type", Pos: pos, Bounds: bounds, Proj: pt, Eqs: eqs})
			if !p.accept(",") {
				break
			}
			continue
		}
		nt := p.ident(what)
		sp := StaticParam{Name: nt.Text, Sort: "int", Pos: nt.Pos}
		if p.accept(":") {
			st := p.next()
			if st.Text != "int" && st.Text != "bool" && st.Text != "nat" && st.Text != "type" && st.Kind != Ident {
				p.fail(st, "an index has sort 'int', 'bool', 'nat' or an enum type, found %s", st)
			}
			sp.Sort = st.Text
			if st.Kind == Ident && p.is("[") {
				sp.Eqs = p.boundEqs(st) // 'I: Iter[Item = int]'
			}
			if st.Kind == Ident && BoundNames[st.Text] || p.is("+") || len(sp.Eqs) > 0 {
				// A bounded type parameter: 'T: Ord + Show', 'T: Hash + Eq'.
				// A trait alone ('T: Hash') reads as an enum sort here; the
				// checker tells them apart.
				if st.Kind != Ident {
					p.fail(st, "write bounds without '%s': '%s: Ord + Show'", st.Text, sp.Name)
				}
				sp.Sort, sp.Bounds = "type", []string{st.Text}
				for p.accept("+") {
					bt := p.next()
					if bt.Kind != Ident {
						p.fail(bt, "expected a bound (Eq, Ord, Copy, Show or a trait) after '+', found %s", bt)
					}
					for _, b := range sp.Bounds {
						if b == bt.Text {
							p.fail(bt, "bound '%s' is given twice", bt.Text)
						}
					}
					sp.Bounds = append(sp.Bounds, bt.Text)
					sp.Eqs = append(sp.Eqs, p.boundEqs(bt)...)
				}
			}
		}
		if p.aliases[sp.Name] && close == "]" && sp.Sort != "int" && sp.Sort != "bool" && sp.Sort != "nat" {
			panic(bail{diag.Errorf(nt.Pos, "type parameter '%s' has the name of an import ('as %s')", nt.Text, nt.Text).
				Note("'%s.x' would mean the import's 'x', never an associated type of the parameter; rename the parameter", nt.Text)})
		}
		out = append(out, sp)
		if !p.accept(",") {
			break
		}
	}
	p.expect(close)
	return out
}

// enumDecl parses 'enum E(i, ...) { V, W(f: T, U) where cond, ... }'.
func (p *parser) enumDecl() *EnumDecl {
	t := p.expect("enum")
	name := p.ident("an enum name")
	ed := &EnumDecl{Pos: t.Pos, Name: name.Text}
	if p.accept("[") {
		ed.TypeParams = p.typeParams(false)
	}
	if p.accept("(") {
		ed.Params = p.staticParams(")", "an enum index name")
	}
	p.expect("{")
	for !p.is("}") {
		vn := p.ident("a variant name")
		vd := VariantDecl{Pos: vn.Pos, Name: vn.Text}
		if p.accept("(") {
			for i := 0; !p.is(")"); i++ {
				ft := p.peek()
				fname := fmt.Sprintf("_%d", i)
				if ft.Kind == Ident && p.peekN(1).Text == ":" {
					fname = p.next().Text
					p.next()
				}
				vd.Fields = append(vd.Fields, FieldDecl{Name: fname, Ty: p.typ(), Pos: ft.Pos})
				if !p.accept(",") {
					break
				}
			}
			p.expect(")")
		}
		if p.accept("where") {
			vd.Where = p.clause()
		}
		ed.Variants = append(ed.Variants, vd)
		if !p.accept(",") {
			break
		}
	}
	p.expect("}")
	p.end(ed)
	return ed
}

func (p *parser) decl() *FnDecl {
	d := p.decl1()
	p.end(d)
	return d
}

func (p *parser) decl1() *FnDecl {
	t := p.next()
	d := &FnDecl{Pos: t.Pos}
	// 'checked fn' / 'trusted fn' (gradual verification): the words are
	// keywords only here, before 'fn'.
	if t.Kind == Ident && (t.Text == "test" || t.Text == "bench") {
		if !p.is("fn") {
			panic(bail{diag.Errorf(p.peek().Pos, "'%s' applies only to 'fn', found %s", t.Text, p.peek()).
				Note("write '%s fn name() { ... }'", t.Text)})
		}
		d.Test = true
		d.Bench = t.Text == "bench"
		t = p.next()
	} else if t.Kind == Ident && t.Text == "convert" {
		if !p.is("fn") {
			panic(bail{diag.Errorf(p.peek().Pos, "'convert' applies only to 'fn', found %s", p.peek()).
				Note("write 'convert fn name(e: E1) -> E2 = ...': the conversion '?' uses from errors of type E1 to E2")})
		}
		d.Convert = true
		t = p.next()
	} else if t.Kind == Ident && (t.Text == "checked" || t.Text == "trusted") {
		if t.Text == "checked" && p.peek().Pos.Line > t.Pos.Line {
			panic(bail{diag.Errorf(t.Pos, "a 'checked' line must come at the top of the file, before every declaration").
				Note("a 'checked' line alone makes every fn of the file a checked fn: it goes at the top of the file, with the imports; for one function write 'checked fn name(...)' on one line")})
		}
		if !p.is("fn") {
			panic(bail{diag.Errorf(p.peek().Pos, "'%s' applies only to 'fn', found %s", t.Text, p.peek()).
				Note("write '%s fn name(...)'; lemmas, axioms, spec fns and extern fns have no runtime checks to add", t.Text)})
		}
		d.Checked, d.Trusted = t.Text == "checked", t.Text == "trusted"
		t = p.next()
	} else if t.Kind == Ident && t.Text == "opaque" {
		if !p.is("spec") {
			panic(bail{diag.Errorf(p.peek().Pos, "'opaque' applies only to 'spec fn', found %s", p.peek()).
				Note("write 'opaque spec fn name(...) -> T = body', and 'reveal name;' where its definition is needed")})
		}
		d.Opaque = true
		t = p.next()
	}
	switch {
	case t.Kind == Keyword && t.Text == "extern":
		if !p.is("fn") {
			p.fail(p.peek(), "expected 'fn', 'type' or 'struct' after 'extern', found %s", p.peek())
		}
		p.next()
		d.Kind, d.Extern = KFn, true
	case t.Kind == Keyword && t.Text == "fn":
		d.Kind = KFn
	case t.Kind == Keyword && t.Text == "lemma":
		d.Kind = KLemma
	case t.Kind == Keyword && t.Text == "axiom":
		d.Kind = KAxiom
	case t.Kind == Keyword && t.Text == "spec":
		p.expect("fn")
		d.Kind = KSpec
	default:
		panic(bail{p.notDecl(t)})
	}
	d.Name = p.ident("a name").Text
	p.proof = d.Kind != KFn
	if p.accept("[") {
		for _, sp := range p.staticParams("]", "a static parameter name") {
			if sp.Proj != nil {
				d.AssocBounds = append(d.AssocBounds, sp)
			} else if sp.Sort == "type" {
				d.TypeParams = append(d.TypeParams, sp)
			} else {
				d.StaticParams = append(d.StaticParams, sp)
			}
		}
	}
	p.expect("(")
	for !p.is(")") {
		nt := p.ident("a parameter name")
		p.expect(":")
		d.Params = append(d.Params, Param{Name: nt.Text, Ty: p.typ(), Pos: nt.Pos})
		if !p.accept(",") {
			break
		}
	}
	p.expect(")")
	if p.accept("->") {
		saved := p.noClauses
		p.noClauses = true
		d.Ret = p.ret()
		p.noClauses = saved
	}
	for {
		switch {
		case p.accept("requires"):
			d.Requires = append(d.Requires, p.clause())
		case p.accept("ensures"):
			d.Ensures = append(d.Ensures, p.clause())
		case p.is("decreases"):
			kt := p.next()
			if d.Decreases != nil {
				p.fail(kt, "only one 'decreases' clause is allowed")
			}
			d.Decreases = p.measures()
		case p.peek().Kind == Ident && p.peek().Text == "writes": // a keyword only here
			kt := p.next()
			if !d.Extern {
				panic(bail{diag.Errorf(kt.Pos, "'writes' applies only to 'extern fn'").
					Note("the checker finds what a Tygin function writes from its body; remove the clause")})
			}
			for {
				n := p.ident("a parameter name after 'writes'")
				d.Writes = append(d.Writes, WriteName{n.Text, n.Pos})
				if !p.accept(",") {
					break
				}
			}
		case d.Extern && p.peek().Kind == Ident && p.peek().Text == "parallel": // a word only here
			kt := p.next()
			if d.Parallel {
				p.fail(kt, "'parallel' is given twice")
			}
			d.Parallel, d.ParallelPos = true, kt.Pos
		default:
			goto body
		}
	}
body:
	p.proof = false
	if p.inTrait {
		if len(d.TypeParams)+len(d.StaticParams) > 0 {
			p.fail(Token{Pos: d.Pos, Text: d.Name}, "a trait method cannot have type or static parameters; it is generic over 'Self' only")
		}
		if !p.is("{") && !p.is("=") {
			p.accept(";")
			return d
		}
		// A body: the default method, used by impls that do not give one.
	}
	if d.Extern {
		// The name as written: a qualified import later renames d.Name to
		// 'm.f', which must not change the C symbol.
		d.CSym = d.Name
		if p.is("{") || p.is("=") && p.peekN(1).Kind != StrLit {
			panic(bail{diag.Errorf(p.peek().Pos, "an extern fn has no body; it is implemented in C").
				Note("end the declaration after its clauses, optionally with '= \"c_symbol\"' to name the C function")})
		}
		if p.accept("=") {
			sym := p.plainStr(p.next())
			if !cIdent(sym.Text) {
				p.fail(sym, "the C symbol %q is not a C identifier", sym.Text)
			}
			d.CSym = sym.Text
		}
		p.accept(";")
		return d
	}
	if d.Kind == KAxiom {
		if p.is("{") || p.is("=") {
			p.fail(p.peek(), "an axiom has no body; it is trusted as stated")
		}
		p.accept(";")
		return d
	}
	if d.Kind == KSpec {
		if p.accept("=") {
			d.Body = p.expr() // no body: an uninterpreted function
			p.lay.EqBody[d] = true
		}
		p.accept(";")
		return d
	}
	if p.is("{") {
		d.BodyPos = p.peek().Pos
		d.Body = p.block()
		d.BodyEnd = p.toks[p.i-1].Pos
	} else if p.accept("=") {
		d.BodyPos = p.peek().Pos
		d.Body = p.expr()
		d.BodyEnd = p.toks[p.i-1].Pos
		p.lay.EqBody[d] = true
		p.accept(";")
	} else {
		p.fail(p.peek(), "expected a function body ('{' or '='), found %s", p.peek())
	}
	return d
}

// tuplePat parses a tuple pattern '(a, (b, c), d)' after 'let', at '('.
func (p *parser) tuplePat(pos diag.Pos) *LetTupS {
	p.expect("(")
	s := &LetTupS{Pos: pos}
	for !p.is(")") {
		if p.is("(") && p.peek().Kind == Punct {
			at := p.peek().Pos
			sub := p.tuplePat(at)
			name := TupName(at)
			sub.Val = &VarE{Node: Node{Pos: at}, Name: name}
			if s.Sub == nil {
				s.Sub = make([]*LetTupS, len(s.Names))
			}
			s.Names = append(s.Names, name)
			s.NamePos = append(s.NamePos, at)
			s.Sub = append(s.Sub, sub)
		} else {
			nt := p.ident("a variable name")
			s.Names = append(s.Names, nt.Text)
			s.NamePos = append(s.NamePos, nt.Pos)
			if s.Sub != nil {
				s.Sub = append(s.Sub, nil)
			}
		}
		if !p.accept(",") {
			break
		}
	}
	p.expect(")")
	if len(s.Names) < 2 {
		p.fail(p.peek(), "a tuple pattern needs at least two parts")
	}
	return s
}

// TupName is the generated name of a nested tuple pattern's value.
func TupName(at diag.Pos) string { return fmt.Sprintf("tuple?%d_%d", at.Line, at.Col) }

// ret parses a result after '->': one type, a tuple of types, or named
// results '(r: T, ...)'.
func (p *parser) ret() *Ret {
	r := &Ret{}
	if p.is("(") && p.peekN(1).Kind == Ident && p.peekN(2).Text == ":" {
		p.next()
		saved := p.noClauses
		p.noClauses = false
		for !p.is(")") {
			name := p.ident("a result name").Text
			p.expect(":")
			r.Names = append(r.Names, name)
			r.Tys = append(r.Tys, p.typ())
			if !p.accept(",") {
				break
			}
		}
		p.noClauses = saved
		p.expect(")")
		return r
	}
	t := p.typ()
	if tt, ok := t.(*TTuple); ok {
		r.Tys = tt.Elems
	} else {
		r.Tys = []TypeExpr{t}
	}
	r.Names = make([]string, len(r.Tys))
	return r
}

// fnType parses a function type after 'fn': (params) [-> result]
// [requires e]* [ensures e]*. Parameters are types, or 'name: type'.
func (p *parser) fnType(t Token) *TFn {
	ft := &TFn{Pos: t.Pos}
	saved := p.noClauses
	p.noClauses = false
	p.expect("(")
	for !p.is(")") {
		var prm Param
		if p.peek().Kind == Ident && p.peekN(1).Kind == Punct && p.peekN(1).Text == ":" {
			nt := p.next()
			p.next()
			prm.Name, prm.Pos = nt.Text, nt.Pos
		} else {
			prm.Pos = p.peek().Pos
		}
		prm.Ty = p.typ()
		ft.Params = append(ft.Params, prm)
		if !p.accept(",") {
			break
		}
	}
	p.expect(")")
	p.noClauses = saved
	if p.accept("->") {
		ft.Ret = p.ret()
	}
	if p.noClauses {
		return ft
	}
	for {
		switch {
		case p.accept("requires"):
			ft.Requires = append(ft.Requires, p.clause())
		case p.accept("ensures"):
			ft.Ensures = append(ft.Ensures, p.clause())
		case p.is("decreases"):
			p.fail(p.peek(), "a function type has no 'decreases'; termination is not part of a function's type")
		default:
			return ft
		}
	}
}

// bracketed parses what stands between an opening bracket and its
// closing one: there a '{' cannot be the body of the statement whose
// head the bracket is in, so a record literal is allowed again, as in
// 'match f(p { x: 1 }) { ... }'.
func (p *parser) bracketed(parse func()) {
	saved := p.noStruct
	p.noStruct = false
	parse()
	p.noStruct = saved
}

// clause parses a requires/ensures/decreases expression; a following
// '{' is the body, never a record literal.
func (p *parser) clause() Expr {
	saved := p.noStruct
	p.noStruct = true
	defer func() { p.noStruct = saved }()
	return p.expr()
}

// reduction parses one 's with op' of a 'reduce' clause.
func (p *parser) reduction() *Reduction {
	name := p.ident("the name of a 'var' to reduce into")
	if w := p.peek(); w.Kind != Ident || w.Text != "with" { // a word only here
		p.fail(w, "expected 'with' and an operator after 'reduce %s', found %s: write 'reduce %s with +'", name.Text, w, name.Text)
	}
	p.next()
	op := p.next()
	if !ReduceOps[op.Text] || op.Kind != Punct && op.Kind != Ident {
		p.fail(op, "expected the operator of the reduction, found %s: one of + * min max & | ^ && ||", op)
	}
	return &Reduction{Name: name.Text, NamePos: name.Pos, Op: op.Text, OpPos: op.Pos}
}

// owned parses one part of an 'owns' clause: a[i] or a[lo..hi].
func (p *parser) owned() Expr {
	e := p.clause()
	switch e.(type) {
	case *IndexE, *SliceE:
		return e
	}
	panic(bail{diag.Errorf(e.Info().Pos, "'owns' names an element or a range of an array").
		Note("write 'owns a[i]' or 'owns a[i * w..(i + 1) * w]'")})
}

// measures parses the expressions of a 'decreases' clause: one measure,
// or several separated by commas (compared lexicographically).
func (p *parser) measures() []Expr {
	es := []Expr{p.clause()}
	for p.accept(",") {
		es = append(es, p.clause())
	}
	return es
}

func (p *parser) typ() TypeExpr {
	t := p.next()
	switch t.Text {
	case "&":
		if t.Kind == Punct {
			return &TRef{Pos: t.Pos, Inner: p.typ()}
		}
	case "fn":
		if t.Kind == Keyword {
			return p.fnType(t)
		}
	case "int":
		ty := &TInt{Pos: t.Pos}
		if p.accept("(") {
			ty.Idx = p.expr()
			p.expect(")")
		}
		return ty
	case "bool":
		ty := &TBool{Pos: t.Pos}
		if p.accept("(") {
			ty.Idx = p.expr()
			p.expect(")")
		}
		return ty
	case "nat":
		return &TNat{Pos: t.Pos}
	case "unit":
		return &TUnit{Pos: t.Pos}
	case "str":
		return &TStr{Pos: t.Pos}
	case "float":
		return &TFloat{Pos: t.Pos}
	case "(":
		if t.Kind == Punct {
			var elems []TypeExpr
			saved := p.noClauses
			p.noClauses = false
			for !p.is(")") {
				elems = append(elems, p.typ())
				if len(elems) == 1 && p.peek().Kind == Ident && p.peek().Text == "as" {
					// '(T as Iter).Item': the associated type of one trait.
					p.next()
					tr := p.qident("a trait name after 'as'")
					p.noClauses = saved
					p.expect(")")
					p.expect(".")
					n := p.ident("the name of an associated type")
					return p.projs(&TProj{Pos: t.Pos, Base: elems[0], Trait: tr.Text, Name: n.Text, Explicit: true})
				}
				if !p.accept(",") {
					break
				}
			}
			p.noClauses = saved
			p.expect(")")
			if len(elems) == 1 {
				return elems[0]
			}
			if len(elems) == 0 {
				return &TUnit{Pos: t.Pos}
			}
			return &TTuple{Pos: t.Pos, Elems: elems}
		}
	case "arr":
		p.expect("(")
		elem := p.typ()
		var n Expr // nil: 'arr(int)', the contents of some array (spec fn parameters)
		if p.accept(",") {
			n = p.expr()
		}
		p.expect(")")
		return &TArr{Pos: t.Pos, Elem: elem, Len: n}
	}
	if t.Kind == Ident && t.Text == "seq" && p.is("(") {
		// seq(int): contents with their length, for spec fn and lemma
		// parameters (TNamed "seq" with one type argument).
		p.next()
		elem := p.typ()
		if p.is(",") {
			p.fail(p.peek(), "a 'seq' carries its own length: write seq(T), and len(s) for the length")
		}
		p.expect(")")
		return &TNamed{Pos: t.Pos, Name: "seq", TypeArgs: []TypeExpr{elem}}
	}
	if t.Kind == Ident && t.Text == "real" {
		if p.is("(") || p.is("[") {
			p.fail(t, "'real' takes no indices or type arguments")
		}
		if !p.proof {
			panic(bail{diag.Errorf(t.Pos, "'real' is a type of proofs only: a program cannot hold a real number").
				Note("use it for the parameters and results of 'spec fn's, lemmas and axioms; a value at run time is a float")})
		}
		return &TReal{Pos: t.Pos}
	}
	if t.Kind == Ident && t.Text == "u64" {
		if p.is("[") {
			p.fail(t, "'u64' takes no type arguments")
		}
		ty := &TU64{Pos: t.Pos}
		if p.accept("(") {
			ty.Idx = p.expr()
			p.expect(")")
		}
		return ty
	}
	if t.Kind == Ident && t.Text == "i128" {
		if p.is("[") {
			p.fail(t, "'i128' takes no type arguments")
		}
		ty := &TI128{Pos: t.Pos}
		if p.accept("(") {
			ty.Idx = p.expr()
			p.expect(")")
		}
		return ty
	}
	if t.Kind == Ident && t.Text == "f32" {
		if p.is("(") || p.is("[") {
			p.fail(t, "'f32' takes no indices or type arguments")
		}
		return &TFloat{Pos: t.Pos, W32: true}
	}
	if t.Kind == Ident && IsFixed(t.Text) {
		if p.is("(") || p.is("[") {
			p.fail(t, "'%s' takes no indices or type arguments: its values are ints in a fixed range; constrain one with 'requires' or a refined int(..)", t.Text)
		}
		return &TNat{Pos: t.Pos, Fixed: t.Text}
	}
	if t.Kind == Ident && (t.Text == "own" || t.Text == "once") && p.peek().Kind == Keyword && p.peek().Text == "fn" {
		// A linear function value: 'own fn(int) -> int', 'once fn() -> int'.
		ft := p.fnType(p.next())
		ft.Pos, ft.Kind = t.Pos, t.Text
		return ft
	}
	if t.Kind == Ident && t.Text == "dyn" && p.peek().Kind == Ident {
		// A trait object: 'dyn Shape' (dyn.go). It has no indices.
		tr := p.next()
		nt := &TNamed{Pos: t.Pos, Name: DynName(tr.Text)}
		if p.is("[") && p.peekN(1).Kind == Ident && p.peekN(2).Kind == Punct && p.peekN(2).Text == "=" {
			// 'dyn Iter[Item = int]' fixes the trait's associated types.
			for _, eq := range p.boundEqs(tr) {
				nt.TypeArgs = append(nt.TypeArgs, eq.Ty)
				nt.ArgNames = append(nt.ArgNames, eq.Name)
			}
		}
		if p.is("(") || p.is("[") {
			panic(bail{diag.Errorf(p.peek().Pos, "'dyn %s' takes no indices or type arguments: it holds a value of any type with an impl of '%s'", tr.Text, tr.Text).
				Note("associated types are fixed by name: 'dyn %s[Item = int]'", tr.Text)})
		}
		return nt
	}
	if t.Kind == Ident {
		nt := &TNamed{Pos: t.Pos, Name: t.Text}
		if p.accept("[") {
			for !p.is("]") {
				nt.TypeArgs = append(nt.TypeArgs, p.typ())
				if !p.accept(",") {
					break
				}
			}
			p.expect("]")
		}
		if p.accept("(") {
			for !p.is(")") {
				nt.Args = append(nt.Args, p.expr())
				if !p.accept(",") {
					break
				}
			}
			p.expect(")")
		}
		if len(nt.TypeArgs) == 0 && len(nt.Args) == 0 {
			return p.projs(nt) // T.Item: an associated type
		}
		return nt
	}
	p.fail(t, "expected a type, found %s", t)
	return nil
}

func (p *parser) block() *BlockE {
	open := p.expect("{")
	saved := p.noStruct
	p.noStruct = false
	defer func() { p.noStruct = saved }()
	b := &BlockE{Node: Node{Pos: open.Pos}}
	for !p.is("}") {
		t := p.peek()
		if n := len(b.Stmts); n > 0 {
			p.endStmt(b.Stmts[n-1])
		}
		switch {
		case p.is("let") && p.peekN(1).Text == "(" && p.peekN(1).Kind == Punct:
			p.next()
			s := p.tuplePat(t.Pos)
			p.expect("=")
			s.Val = p.expr()
			p.expect(";")
			b.Stmts = append(b.Stmts, s)
		case p.is("let") && p.peekN(1).Kind == Ident && p.peekN(2).Text == "{":
			p.next()
			tn := p.next()
			p.expect("{")
			s := &LetRecS{Pos: tn.Pos, Type: tn.Text}
			for !p.is("}") {
				fn := p.ident("a field name")
				name := fn.Text
				if p.accept(":") {
					name = p.ident("a variable name").Text
				}
				s.Fields = append(s.Fields, FieldPat{Field: fn.Text, Name: name, Pos: fn.Pos})
				if !p.accept(",") {
					break
				}
			}
			p.expect("}")
			p.expect("=")
			s.Val = p.expr()
			p.expect(";")
			b.Stmts = append(b.Stmts, s)
		case t.Kind == Ident && t.Text == "ghost" && p.peekN(1).Kind == Keyword && (p.peekN(1).Text == "let" || p.peekN(1).Text == "var"):
			// 'ghost' is not a keyword: only before 'let', 'var' and an
			// assignment.
			p.next()
			isVar := p.next().Text == "var"
			name := p.ident("a variable name")
			var ty TypeExpr
			if p.accept(":") {
				ty = p.typ()
			}
			p.expect("=")
			val := p.expr()
			p.expect(";")
			if isVar {
				b.Stmts = append(b.Stmts, &VarS{Pos: name.Pos, Name: name.Text, Ty: ty, Val: val, Ghost: true})
			} else {
				b.Stmts = append(b.Stmts, &LetS{Pos: name.Pos, Name: name.Text, Ty: ty, Val: val, Ghost: true})
			}
		case t.Kind == Ident && t.Text == "ghost" && p.peekN(1).Kind == Ident && (p.peekN(2).Text == "=" || p.peekN(2).Text == "["):
			// 'ghost x = e;' assigns a ghost var.
			p.next()
			name := p.next()
			if p.is("[") {
				p.fail(p.peek(), "a ghost's contents change as a whole: write 'ghost %s = %s[i := v];'", name.Text, name.Text)
			}
			p.expect("=")
			val := p.expr()
			p.expect(";")
			b.Stmts = append(b.Stmts, &AssignS{Pos: name.Pos, Name: name.Text, Val: val, Ghost: true})
		case p.accept("let"):
			name := p.ident("a variable name")
			s := &LetS{Pos: name.Pos, Name: name.Text}
			if p.accept(":") {
				s.Ty = p.typ()
			}
			p.expect("=")
			if amp := p.peek(); amp.Kind == Punct && amp.Text == "&" {
				if s.Ty != nil {
					p.fail(amp, "a borrowed local has the type of what it borrows: write 'let %s = &...;'", name.Text)
				}
				p.next()
				s.Borrow = true
			}
			s.Val = p.expr()
			p.expect(";")
			b.Stmts = append(b.Stmts, s)
		case p.is("var"):
			p.next()
			name := p.ident("a variable name")
			s := &VarS{Pos: name.Pos, Name: name.Text}
			if p.accept(":") {
				s.Ty = p.typ()
			}
			p.expect("=")
			s.Val = p.expr()
			p.expect(";")
			b.Stmts = append(b.Stmts, s)
		case p.is("spawn"):
			p.next()
			call, ok := p.expr().(*CallE)
			if !ok || call.Bare {
				p.fail(t, "'spawn' takes a function call: spawn f(x, y);")
			}
			if p.is("}") { // a block's value: the task handle of 'spawn f(x)'
				call.Spawn = true
				b.Result = call
				continue
			}
			p.expect(";")
			b.Stmts = append(b.Stmts, &SpawnS{Pos: t.Pos, Call: call})
		case p.is("while"):
			p.next()
			s := &WhileS{Pos: t.Pos}
			saved := p.noStruct
			p.noStruct = true
			s.Cond = p.expr()
			p.noStruct = saved
			for {
				if p.accept("invariant") {
					s.Invs = append(s.Invs, p.clause())
				} else if p.is("decreases") {
					kt := p.next()
					if s.Decreases != nil {
						p.fail(kt, "only one 'decreases' clause is allowed")
					}
					s.Decreases = p.measures()
				} else {
					break
				}
			}
			s.Body = p.block()
			p.accept(";")
			b.Stmts = append(b.Stmts, s)
		case p.is("for") || t.Kind == Ident && t.Text == "parallel" && p.peekN(1).Kind == Keyword && p.peekN(1).Text == "for":
			p.next()
			s := &ForS{Pos: t.Pos}
			if t.Text == "parallel" { // a contextual word
				s.Par = &ParS{Pos: t.Pos}
				p.next()
			}
			name := p.ident("a loop variable name")
			s.Var, s.VarPos = name.Text, name.Pos
			pair := p.accept(",")
			if pair {
				el := p.ident("the element's name")
				s.Elem, s.ElemPos = el.Text, el.Pos
			}
			if in := p.peek(); in.Kind != Ident || in.Text != "in" {
				p.fail(in, "expected 'in' after the loop variable, found %s: write 'for %s in lo..hi { ... }' or 'for %s in a { ... }'", in, name.Text, name.Text)
			}
			p.next()
			saved := p.noStruct
			p.noStruct = true
			first := p.expr()
			if p.accept("..") {
				if pair {
					p.fail(t, "'for %s, %s in ...' walks an array, so it takes an array, not a range: write 'for %s in lo..hi' for a range", name.Text, s.Elem, name.Text)
				}
				s.Lo = first
				s.Hi = p.expr()
			} else {
				s.Iter = first
				if !pair {
					// 'for x in a': x is the element, the index is hidden.
					s.Var, s.Elem, s.ElemPos = "", name.Text, name.Pos
				}
			}
			if r := p.peek(); s.Par != nil && r.Kind == Ident && (r.Text == "rev" || r.Text == "step") {
				panic(bail{diag.Errorf(r.Pos, "a parallel loop takes no '%s': its iterations run in any order", r.Text).
					Note("compute the index in the body and in 'owns', as in 'parallel for i in 0..n owns a[2 * i]'")})
			}
			if r := p.peek(); r.Kind == Ident && r.Text == "rev" {
				p.next()
				s.Rev = true
			}
			if st := p.peek(); st.Kind == Ident && st.Text == "step" {
				p.next()
				s.Step = p.expr()
			}
			if r := p.peek(); r.Kind == Ident && r.Text == "rev" {
				p.fail(r, "write 'rev' before 'step': 'for i in lo..hi rev step k' runs from hi - 1 down by k")
			}
			p.noStruct = saved
			for {
				if w := p.peek(); s.Par != nil && w.Kind == Ident && w.Text == "owns" {
					p.next()
					s.Par.Owns = append(s.Par.Owns, p.owned())
					for p.accept(",") {
						s.Par.Owns = append(s.Par.Owns, p.owned())
					}
				} else if w.Kind == Ident && w.Text == "reduce" && s.Par != nil {
					p.next()
					s.Par.Reduce = append(s.Par.Reduce, p.reduction())
					for p.accept(",") {
						s.Par.Reduce = append(s.Par.Reduce, p.reduction())
					}
				} else if s.Par != nil && p.accept("ensures") {
					s.Par.Ensures = append(s.Par.Ensures, p.clause())
				} else if s.Par != nil && p.is("invariant") {
					panic(bail{diag.Errorf(w.Pos, "a parallel loop has no invariant: its iterations run in any order").
						Note("say with 'ensures' what one iteration does, as in 'ensures a[%s] == 0'; after the loop it holds for every iteration", name.Text)})
				} else if p.accept("invariant") {
					s.Invs = append(s.Invs, p.clause())
				} else if p.is("decreases") {
					p.fail(p.peek(), "a 'for' loop needs no 'decreases': it always ends (its measure is the distance of '%s' to the end of the range)", name.Text)
				} else {
					break
				}
			}
			s.Body = p.block()
			p.accept(";")
			b.Stmts = append(b.Stmts, s)
		case p.accept("break"):
			p.expect(";")
			b.Stmts = append(b.Stmts, &BreakS{Pos: t.Pos})
		case p.accept("continue"):
			p.expect(";")
			b.Stmts = append(b.Stmts, &ContinueS{Pos: t.Pos})
		case p.is("assert") || p.is("assume"):
			s := &AssertS{Pos: t.Pos, Assume: p.next().Text == "assume", Cond: p.expr()}
			if by := p.peek(); by.Kind == Ident && by.Text == "by" && p.peekN(1).Text == "{" {
				// 'assert e by { proof steps }' ('by' is contextual)
				if s.Assume {
					p.fail(by, "'assume' takes no proof: only 'assert e by { ... }' does")
				}
				p.next()
				s.By = p.block()
				p.accept(";")
			} else {
				p.expect(";")
			}
			b.Stmts = append(b.Stmts, s)
		case t.Kind == Ident && (t.Text == "defer" || t.Text == "errdefer") && StartsDeferred(p.peekN(1)):
			// 'defer e;' and 'errdefer e;' (contextual words)
			p.next()
			s := &DeferS{Pos: t.Pos, Err: t.Text == "errdefer", X: p.expr()}
			if isBlockLike(s.X) {
				p.accept(";")
			} else {
				p.expect(";")
			}
			b.Stmts = append(b.Stmts, s)
		case t.Kind == Ident && t.Text == "reveal" && p.peekN(1).Kind == Ident && p.peekN(2).Text == ";":
			// 'reveal f;' ('reveal' is contextual)
			p.next()
			n := p.next()
			p.expect(";")
			b.Stmts = append(b.Stmts, &RevealS{Pos: t.Pos, Fn: &VarE{Node: Node{Pos: n.Pos}, Name: n.Text}})
		default:
			if t.Kind == Ident && t.Text == "return" && p.peekN(1).Text != "=" {
				p.fail(t, "Tygin has no 'return': a function's result is the last expression of its body, written without ';' (choose it with if/else or match, end a loop with 'break', or pass an Err on early with '?')")
			}
			if t.Kind == Ident && t.Text == "const" && p.peekN(1).Kind == Ident {
				panic(bail{diag.Errorf(t.Pos, "'const' declares a constant at the top level, not inside a function").
					Note("write 'let %s = ...;' for a local value, or move the 'const' out of the function", p.peekN(1).Text)})
			}
			if p.isOperator() && Operators[p.peekN(1).Text] && p.peekN(2).Text == "=" && p.peekN(3).Kind == Ident {
				panic(bail{diag.Errorf(t.Pos, "'operator' declares an operator at the top level, not inside a function").
					Note("move the line out of the function, into the file that declares the struct")})
			}
			e := p.expr()
			if op := p.peek(); op.Kind == Punct && compoundOps[op.Text] && p.peekN(1).Text == "=" {
				b.Stmts = append(b.Stmts, p.compoundAssign(e))
				continue
			}
			if p.is("=") {
				eq := p.next()
				if v, ok := e.(*VarE); ok {
					val := p.expr()
					p.expect(";")
					b.Stmts = append(b.Stmts, &AssignS{Pos: v.Pos, Name: v.Name, Val: val})
					continue
				}
				if fe, ok := e.(*FieldE); ok {
					v := p.expr()
					p.expect(";")
					b.Stmts = append(b.Stmts, &AssignFieldS{Pos: eq.Pos, Place: fe, Val: v})
					continue
				}
				ix, ok := e.(*IndexE)
				if !ok {
					p.fail(eq, "only 'var' locals, array elements and fields can be assigned")
				}
				v := p.expr()
				p.expect(";")
				b.Stmts = append(b.Stmts, &AssignIdxS{Pos: eq.Pos, Arr: ix.Arr, Idx: ix.Idx, Val: v})
				continue
			}
			if p.accept(";") {
				b.Stmts = append(b.Stmts, &ExprS{Pos: t.Pos, X: e})
				continue
			}
			if p.is("}") {
				b.Result = e
				continue
			}
			if isBlockLike(e) {
				b.Stmts = append(b.Stmts, &ExprS{Pos: t.Pos, X: e})
				continue
			}
			p.fail(p.peek(), "expected ';' or '}' after expression, found %s", p.peek())
		}
	}
	if n := len(b.Stmts); n > 0 {
		p.endStmt(b.Stmts[n-1])
	}
	p.expect("}")
	p.end(b)
	return b
}

// endStmt records the end of s once, right after it was parsed.
func (p *parser) endStmt(s Stmt) {
	if _, ok := p.lay.Ends[s]; !ok {
		p.end(s)
	}
}

func isBlockLike(e Expr) bool {
	switch e.(type) {
	case *IfE, *BlockE, *MatchE, *SelectE:
		return true
	}
	return false
}

// Precedence gives the binding strength of each binary operator, from
// '<==>' (loosest) to '*' (tightest). The bitwise operators sit between
// comparisons and '+', as in Rust, so 'x & 1 == 0' is '(x & 1) == 0'
// and 'a + b << 2' is '(a + b) << 2'. Comparisons (PrecCmp) and '<==>' do
// not chain. The formatter reads the same table.
var Precedence = map[string]int{
	"<==>": 0, "==>": 1, "||": 2, "&&": 3,
	"==": PrecCmp, "!=": PrecCmp, "<": PrecCmp, "<=": PrecCmp, ">": PrecCmp, ">=": PrecCmp,
	"|": 5, "^": 6, "&": 7, "<<": 8, ">>": 8, ">>>": 8,
	"+": 9, "-": 9,
	"*": 10, "/": 10, "%": 10,
}

// PrecCmp is the binding strength of the comparisons.
const PrecCmp = 4

// Sym is the operator as it is written.
func (e *BinE) Sym() string {
	if e.Iff {
		return "<==>"
	}
	return e.Op
}

// compoundOps are the operators that a '=' right after them turns into
// a compound assignment (see compoundAssign).
var compoundOps = map[string]bool{"+": true, "-": true, "*": true, "/": true, "%": true,
	"&": true, "|": true, "^": true, "<<": true, ">>": true, ">>>": true}

func (p *parser) expr() Expr { return p.binary(0) }

func (p *parser) binary(minPrec int) Expr {
	left := p.unary()
	for {
		t := p.peek()
		prec, ok := Precedence[t.Text]
		if t.Kind != Punct || !ok || prec < minPrec {
			return left
		}
		if compoundOps[t.Text] && p.peekN(1).Text == "=" {
			// 'x op= e': the statement parser takes it (compoundAssign)
			return left
		}
		p.next()
		next := prec + 1
		if t.Text == "==>" {
			next = prec // right-associative: a ==> b ==> c is a ==> (b ==> c)
		}
		right := p.binary(next)
		bin := &BinE{Node: Node{Pos: left.Info().Pos}, Op: t.Text, OpPos: t.Pos, L: left, R: right}
		left = bin
		nt := p.peek()
		switch {
		case prec == PrecCmp && nt.Kind == Punct && Precedence[nt.Text] == PrecCmp:
			panic(bail{diag.Errorf(nt.Pos, "comparisons do not chain; write 'a < b && b < c'").
				Note("that two conditions are both true or both false is 'P <==> Q': 'x == 0 <==> y < z'")})
		case t.Text == "<==>":
			if nt.Kind == Punct && nt.Text == "<==>" {
				p.fail(nt, "'<==>' does not chain; write '(P <==> Q) && (Q <==> R)'")
			}
			bin.Op, bin.Iff = "==", true
		}
	}
}

func (p *parser) unary() Expr {
	t := p.peek()
	if t.Kind == Punct && (t.Text == "-" || t.Text == "!" || t.Text == "~") {
		p.next()
		return &UnE{Node: Node{Pos: t.Pos}, Op: t.Text, X: p.unary()}
	}
	if p.is("spawn") {
		// spawn f(args) as a value: a task[T] handle (the statement
		// 'spawn f(args);' is parsed by block).
		p.next()
		call, ok := p.postfix(p.primary()).(*CallE)
		if !ok || call.Bare {
			p.fail(t, "'spawn' takes a function call: let t = spawn f(x, y);")
		}
		call.Spawn = true
		return call
	}
	return p.postfix(p.primary())
}

func (p *parser) postfix(e Expr) Expr {
	for {
		switch {
		case p.is("["):
			t := p.next()
			arr := e
			p.bracketed(func() {
				idx := p.expr()
				switch {
				case p.accept(":="):
					e = &UpdE{Node: Node{Pos: t.Pos}, Arr: arr, Idx: idx, Val: p.expr()}
				case p.accept(".."):
					e = &SliceE{Node: Node{Pos: t.Pos}, Arr: arr, Lo: idx, Hi: p.expr()}
				default:
					e = &IndexE{Node: Node{Pos: t.Pos}, Arr: arr, Idx: idx}
				}
			})
			p.expect("]")
		case p.is("."):
			p.next()
			if n := p.peek(); n.Kind == IntLit && n.Raw == "" && tuplePart(n.Text) {
				// t.0: a part of a tuple (in proofs; check/tuples.go)
				p.next()
				e = &FieldE{Node: Node{Pos: e.Info().Pos}, X: e, Field: n.Text}
				continue
			}
			if n := p.peek(); n.Kind == FloatLit {
				// t.0.1 lexes as t . 0.1: two parts
				if a, b, ok := strings.Cut(n.Text, "."); ok && tuplePart(a) && tuplePart(b) {
					p.next()
					e = &FieldE{Node: Node{Pos: e.Info().Pos}, X: e, Field: a}
					e = &FieldE{Node: Node{Pos: e.Info().Pos}, X: e, Field: b}
					continue
				}
			}
			f := p.ident("a field name")
			fe := &FieldE{Node: Node{Pos: e.Info().Pos}, X: e, Field: f.Text}
			e = fe
			if p.is("(") {
				// x.f(args): a call through a function value in a
				// field, or the method call f(x, args) (check/method.go).
				c := p.call(f)
				c.Name, c.Field, c.Method = "", fe, f.Text
				c.Pos = fe.Pos
				e = c
			}
		case p.is("?"):
			t := p.next()
			e = &TryE{Node: Node{Pos: t.Pos}, X: e}
		default:
			return e
		}
	}
}

// startsRecLit tells whether the '{' of a record literal of type name
// follows. In a head it does not (the '{' opens the body), and there
// 'p { x:' gets an error of its own: no body starts that way, except
// the fields of a type after its requires.
func (p *parser) startsRecLit(name Token) bool {
	if !p.is("{") {
		return false
	}
	if !p.noStruct {
		return true
	}
	if c := p.peekN(2); !p.fieldsNext && p.peekN(1).Kind == Ident && c.Kind == Punct && c.Text == ":" {
		panic(bail{diag.Errorf(name.Pos, "the record literal '%s { ... }' needs parentheses here", name.Text).
			Note("a '{' after a condition, a matched value, a range or a clause starts the body: write (%s { %s: ... })", name.Text, p.peekN(1).Text)})
	}
	return false
}

func (p *parser) recLit(name Token, sargs []StaticArg) *RecE {
	p.expect("{")
	r := &RecE{Node: Node{Pos: name.Pos}, Type: name.Text, StaticArgs: sargs}
	p.bracketed(func() {
		for !p.is("}") {
			fn := p.ident("a field name")
			if t := p.peek(); !p.is(":") {
				val := fn.Text // 'p { x, y }' means x: x elsewhere
				if t.Text == "=" {
					val = "..."
					if v := p.peekN(1); (v.Kind == Ident || v.Kind == IntLit) && (p.peekN(2).Text == "," || p.peekN(2).Text == "}") {
						val = v.Text
					}
				}
				panic(bail{diag.Errorf(t.Pos, "expected ':' after the field name '%s', found %s", fn.Text, t).
					Note("the fields of a record literal are written 'name: value': %s { %s: %s }", name.Text, fn.Text, val)})
			}
			p.next()
			r.Fields = append(r.Fields, FieldInit{Name: fn.Text, Val: p.expr(), Pos: fn.Pos})
			if !p.accept(",") {
				break
			}
		}
	})
	p.expect("}")
	return r
}

func (p *parser) primary() Expr {
	t := p.peek()
	switch {
	case t.Kind == IntLit:
		p.next()
		v, err := strconv.ParseInt(t.Text, 10, 64)
		wide := false
		if err != nil {
			// 2^63 .. 2^64 - 1: a u64 literal (its bits in Val).
			u, uerr := strconv.ParseUint(t.Text, 10, 64)
			if uerr != nil {
				p.fail(t, "integer literal out of range (the largest u64 is 18446744073709551615); write a larger i128 as a product")
			}
			v, wide = int64(u), true
		}
		ie := &IntE{Node: Node{Pos: t.Pos}, Val: v, Wide: wide}
		if t.Raw != "" {
			p.lay.IntText[ie] = t.Raw
		}
		return ie
	case t.Kind == FloatLit:
		p.next()
		num, f32 := strings.CutSuffix(t.Text, "f32")
		bits := 64
		if f32 {
			bits = 32 // read as binary32 directly: one rounding, as C's 1.5f
		}
		v, err := strconv.ParseFloat(num, bits)
		if err != nil {
			if f32 {
				p.fail(t, "f32 literal out of range (the largest f32 is about 3.4028235e38)")
			}
			p.fail(t, "float literal out of range")
		}
		spelling := t.Text
		if t.Raw != "" {
			spelling = t.Raw
		}
		return &FloatE{Node: Node{Pos: t.Pos}, Val: v, Text: spelling, F32: f32}
	case t.Kind == FmtLit:
		p.next()
		e := p.fmtLit(t)
		if t.Raw != "" {
			p.lay.StrText[e] = t.Raw
		}
		return e
	case t.Kind == StrLit:
		p.next()
		se := &StrE{Node: Node{Pos: t.Pos}, Val: t.Text}
		if t.Raw != "" {
			p.lay.StrText[se] = t.Raw
		}
		return se
	case t.Kind == Keyword && (t.Text == "true" || t.Text == "false"):
		p.next()
		return &BoolE{Node: Node{Pos: t.Pos}, Val: t.Text == "true"}
	case t.Kind == Ident && t.Text == "dyn" && p.peekN(1).Kind == Ident && p.peekN(2).Kind == Punct && (p.peekN(2).Text == "(" || p.peekN(2).Text == "["):
		// 'dyn Shape(x)' packs x into a trait object (dyn.go);
		// 'dyn Iter[Item = int](x)' names the associated types too.
		p.next()
		tr := p.next()
		name := Token{Kind: Ident, Text: DynName(tr.Text), Pos: t.Pos}
		var sargs []StaticArg
		if p.is("[") {
			sargs = p.staticArgList()
		}
		c := p.call(name)
		c.StaticArgs = sargs
		return c
	case t.Kind == Ident:
		p.next()
		// static arguments: f[n = e, ...](...)
		if p.is("[") && p.peekN(1).Kind == Ident && p.peekN(2).Kind == Punct && p.peekN(2).Text == "=" {
			sargs := p.staticArgList()
			if p.startsRecLit(t) {
				return p.recLit(t, sargs)
			}
			if !p.is("(") {
				return &CallE{Node: Node{Pos: t.Pos}, Name: t.Text, StaticArgs: sargs, Bare: true}
			}
			c := p.call(t)
			c.StaticArgs = sargs
			return c
		}
		if p.is("(") {
			return p.call(t)
		}
		if p.startsRecLit(t) {
			return p.recLit(t, nil)
		}
		return &VarE{Node: Node{Pos: t.Pos}, Name: t.Text}
	case p.is("("):
		p.next()
		if p.accept(")") {
			return &UnitE{Node: Node{Pos: t.Pos}}
		}
		var e Expr
		p.bracketed(func() {
			e = p.expr()
			if p.is(",") {
				tup := &TupleE{Node: Node{Pos: t.Pos}, Elems: []Expr{e}}
				for p.accept(",") {
					if p.is(")") {
						break
					}
					tup.Elems = append(tup.Elems, p.expr())
				}
				e = tup
			}
		})
		p.expect(")")
		p.lay.Parens[e] = true
		return e
	case t.Kind == Punct && (t.Text == "|" || t.Text == "||"):
		return p.closure()
	case p.is("{"):
		return p.block()
	case p.is("if"):
		return p.ifExpr()
	case p.is("match"):
		return p.matchExpr()
	case p.is("select"):
		return p.selectExpr()
	case p.is("forall") || p.is("exists"):
		p.next()
		q := &QuantE{Node: Node{Pos: t.Pos}, All: t.Text == "forall"}
		for {
			v := p.ident("a bound variable")
			var ty TypeExpr = &TInt{Pos: v.Pos}
			if p.accept(":") {
				ty = p.typ()
			}
			q.Vars = append(q.Vars, v.Text)
			q.Tys = append(q.Tys, ty)
			q.Param = append(q.Param, false)
			q.VarPos = append(q.VarPos, v.Pos)
			if !p.accept(",") {
				break
			}
		}
		for p.is("{") {
			// a trigger: '{a[i], f(j)}' is one (multi-)pattern
			p.next()
			var g []Expr
			p.bracketed(func() {
				for {
					g = append(g, p.expr())
					if !p.accept(",") {
						break
					}
				}
			})
			p.expect("}")
			q.Triggers = append(q.Triggers, g)
		}
		p.expect("::")
		q.Body = p.expr()
		return q
	}
	if conv := conversions[t.Text]; conv != "" && t.Kind == Keyword && p.peekN(1).Kind == Punct && (p.peekN(1).Text == "(" || p.peekN(1).Text == ".") {
		panic(bail{diag.Errorf(t.Pos, "expected an expression, found %s", t).
			Note("'%s' is a type, not a function: %s", t.Text, conv)})
	}
	p.fail(t, "expected an expression, found %s", t)
	return nil
}

// conversions says how to make a value of the type that other languages
// call like a function: int(x).
var conversions = map[string]string{
	"int":   "parse_int(t) reads an int from a text, to_int(x) converts a float",
	"float": "parse_float(t) reads a float from a text, to_float(x) converts an int",
	"str":   "a str is a literal only; int_to_text(x) makes a text from an int, text_of(s) from a str, f\"{x}\" from anything that print shows",
	"f32":   "to_f32(x) converts a float or an int",
	"u64":   "to_u64(x) converts an int",
	"i128":  "to_i128(x) converts an int",
	"bool":  "compare instead: x != 0",
}

// isTypeStart reports whether the next token can only begin a type.
func (p *parser) isTypeStart() bool {
	t := p.peek()
	switch {
	case t.Kind == Keyword:
		switch t.Text {
		case "int", "bool", "str", "float", "nat", "arr", "fn":
			return true
		}
	case t.Kind == Ident && t.Text == "unit": // not a keyword: also a fine name
		return true
	case t.Kind == Ident && t.Text == "dyn" && p.peekN(1).Kind == Ident: // dyn Shape
		return true
	case t.Kind == Ident && (t.Text == "own" || t.Text == "once") && p.peekN(1).Kind == Keyword && p.peekN(1).Text == "fn":
		return true
	case t.Kind == Punct && t.Text == "&":
		return true
	case t.Kind == Punct && t.Text == "(" && p.peekN(1).Kind == Ident && p.peekN(2).Kind == Ident && p.peekN(2).Text == "as":
		return true // (T as Iter).Item
	}
	return false
}

// isTupleTypeArg reports whether a tuple type starts here, in a static
// argument: '(' with a comma at its own level before its ')'. A static
// value is an int or a bool, never a tuple.
func (p *parser) isTupleTypeArg() bool {
	if t := p.peek(); t.Kind != Punct || t.Text != "(" {
		return false
	}
	depth := 0
	for i := 0; ; i++ {
		t := p.peekN(i)
		if t.Kind == EOF {
			return false
		}
		if t.Kind != Punct {
			continue
		}
		switch t.Text {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			depth--
			if depth == 0 {
				return false
			}
		case ",":
			if depth == 1 {
				return true
			}
		}
	}
}

// isGenericTypeStart reports whether a generic type with a built-in
// first argument, or with several, starts here, like pair[int, bool] in
// channel[T = pair[int, bool]]: 'a[int' cannot start an expression.
func (p *parser) isGenericTypeStart() bool {
	if p.peek().Kind != Ident || !(p.peekN(1).Kind == Punct && p.peekN(1).Text == "[") {
		return false
	}
	t := p.peekN(2)
	if t.Kind == Ident && t.Text == "unit" {
		return true
	}
	if t.Kind == Keyword {
		switch t.Text {
		case "int", "bool", "str", "float", "unit", "nat", "arr":
			return true
		}
	}
	return p.hasTypeComma()
}

// hasTypeComma reports whether a comma between the brackets that start here
// shows that they hold types, as in map[text, V] or option[(u8, text)]: an
// index is one expression and no tuple. A comma in the arguments of a call,
// or in static arguments ('f[A = int, B = int]'), shows nothing.
func (p *parser) hasTypeComma() bool {
	var types []bool // of the open brackets: may they be a type's?
	for i := 1; ; i++ {
		t, prev := p.peekN(i), p.peekN(i-1)
		if t.Kind == EOF {
			return false
		}
		if t.Kind != Punct {
			continue
		}
		n := len(types)
		switch t.Text {
		case "[":
			types = append(types, (n == 0 || types[n-1]) && prev.Kind == Ident && p.peekN(i+2).Text != "=")
		case "(":
			types = append(types, n > 0 && types[n-1] && prev.Kind == Punct && (prev.Text == "[" || prev.Text == "," || prev.Text == "("))
		case "{":
			types = append(types, false)
		case ")", "]", "}":
			if n <= 1 {
				return false
			}
			types = types[:n-1]
		case ",":
			if n > 0 && types[n-1] {
				return true
			}
		}
	}
}

// closure parses |params| body, |params| -> result clauses { body } or
// || body. A parameter is 'name' or 'name: type'. The body extends as
// far as an expression can, so a closure inside a larger expression is
// put in parentheses.
func (p *parser) closure() *ClosureE {
	t := p.next()
	c := &ClosureE{Node: Node{Pos: t.Pos}}
	if t.Text == "|" {
		for !p.is("|") {
			nt := p.ident("a parameter name")
			prm := Param{Name: nt.Text, Pos: nt.Pos}
			if p.accept(":") {
				prm.Ty = p.typ()
			}
			c.Params = append(c.Params, prm)
			if !p.accept(",") {
				break
			}
		}
		p.expect("|")
	}
	if p.accept("->") {
		saved := p.noClauses
		p.noClauses = true
		c.Ret = p.ret()
		p.noClauses = saved
	}
	for {
		if p.accept("requires") {
			c.Requires = append(c.Requires, p.clause())
		} else if p.accept("ensures") {
			c.Ensures = append(c.Ensures, p.clause())
		} else {
			break
		}
	}
	if c.Ret != nil || len(c.Requires)+len(c.Ensures) > 0 {
		if !p.is("{") {
			panic(bail{diag.Errorf(p.peek().Pos, "expected the closure's body '{ ... }', found %s", p.peek()).
				Note("a closure with a result type or a contract has a block body: |x: int| -> int { x + 1 }")})
		}
		c.Body = p.block()
	} else {
		saved := p.noStruct
		p.noStruct = false
		c.Body = p.expr()
		p.noStruct = saved
	}
	p.end(c)
	return c
}

// staticArgList parses '[n = e, T = int, ...]' before a call.
func (p *parser) staticArgList() []StaticArg {
	p.expect("[")
	var sargs []StaticArg
	p.bracketed(func() {
		for !p.is("]") {
			nt := p.ident("a static parameter name")
			p.expect("=")
			sa := StaticArg{Name: nt.Text, Pos: nt.Pos}
			if p.isTypeStart() || p.isGenericTypeStart() || p.isTupleTypeArg() {
				sa.Ty = p.typ()
			} else {
				sa.Val = p.expr()
			}
			sargs = append(sargs, sa)
			if !p.accept(",") {
				break
			}
		}
	})
	p.expect("]")
	return sargs
}

func (p *parser) call(name Token) *CallE {
	p.expect("(")
	c := &CallE{Node: Node{Pos: name.Pos}, Name: name.Text}
	p.bracketed(func() {
		for !p.is(")") {
			c.Args = append(c.Args, p.expr())
			if !p.accept(",") {
				break
			}
		}
	})
	p.expect(")")
	return c
}

func (p *parser) matchExpr() Expr {
	t := p.expect("match")
	saved := p.noStruct
	p.noStruct = true
	m := &MatchE{Node: Node{Pos: t.Pos}, Scrut: p.expr()}
	p.expect("{")
	p.noStruct = false
	defer func() { p.noStruct = saved }()
	for !p.is("}") {
		vt := p.qident("a variant name or '_'")
		arm := &MatchArm{Pos: vt.Pos, Variant: vt.Text}
		if p.accept("(") {
			for !p.is(")") {
				bt := p.ident("a name for the field (or '_')")
				arm.Binds = append(arm.Binds, bt.Text)
				arm.BindPos = append(arm.BindPos, bt.Pos)
				if !p.accept(",") {
					break
				}
			}
			p.expect(")")
		}
		p.expect("=>")
		arm.Body = p.expr()
		p.end(arm)
		m.Arms = append(m.Arms, arm)
		if !p.accept(",") && !p.is("}") && !isBlockLike(arm.Body) {
			p.fail(p.peek(), "expected ',' or '}' after a match arm, found %s", p.peek())
		}
	}
	p.expect("}")
	p.end(m)
	return m
}

// selectExpr parses select { x = recv(rx) => e, send(tx, v) => e, closed(ep) => e, after(ms) => e }.
func (p *parser) selectExpr() Expr {
	t := p.expect("select")
	m := &SelectE{Node: Node{Pos: t.Pos}}
	p.expect("{")
	saved := p.noStruct
	p.noStruct = false
	defer func() { p.noStruct = saved }()
	for !p.is("}") {
		at := p.peek()
		arm := &SelectArm{Pos: at.Pos}
		if at.Kind == Ident && p.peekN(1).Kind == Punct && p.peekN(1).Text == "=" {
			p.next()
			p.next()
			arm.Bind, arm.BindPos = at.Text, at.Pos
		}
		op := p.ident("recv(...), send(...), closed(...) or after(...)")
		if !p.is("(") {
			p.fail(p.peek(), "a 'select' arm starts with recv(rx), send(tx, v), closed(ep) or after(ms), found %s", p.peek())
		}
		arm.Op = p.call(op)
		p.expect("=>")
		arm.Body = p.expr()
		p.end(arm)
		m.Arms = append(m.Arms, arm)
		if !p.accept(",") && !p.is("}") && !isBlockLike(arm.Body) {
			p.fail(p.peek(), "expected ',' or '}' after a select arm, found %s", p.peek())
		}
	}
	p.expect("}")
	p.end(m)
	return m
}

func (p *parser) ifExpr() Expr {
	t := p.expect("if")
	saved := p.noStruct
	p.noStruct = true
	cond := p.expr()
	p.noStruct = saved
	e := &IfE{Node: Node{Pos: t.Pos}, Cond: cond}
	e.Then = p.block()
	if p.accept("else") {
		if p.is("if") {
			e.Else = p.ifExpr()
		} else {
			e.Else = p.block()
		}
	}
	return e
}

// StartsDeferred reports whether t, the token after 'defer' or
// 'errdefer', starts the deferred expression: a call or a block, so
// 'defer = 1;' and 'defer + 1' still use a variable named defer.
func StartsDeferred(t Token) bool {
	return t.Text == "{" || t.Kind == Ident || t.Kind == Keyword && t.Text != "in"
}

// compoundAssign parses the rest of 'place op= e;' (place already read,
// the parser at 'op') as sugar for 'place = place op e;': the three
// assignment nodes get Op set (so 'tygin fmt' prints the spelling back)
// and Val is the BinE 'place op e'. The place is read twice, so it may
// not contain a call, '?' or block: those could run twice or differ.
func (p *parser) compoundAssign(place Expr) Stmt {
	op := p.next()
	eq := p.next()
	switch pl := place.(type) {
	case *VarE:
	case *FieldE, *IndexE:
		var bad Expr
		walk(pl, func(x Expr) {
			switch x.(type) {
			case *CallE, *TryE, *BlockE:
				if bad == nil {
					bad = x
				}
			}
		})
		if bad != nil {
			panic(bail{diag.Errorf(bad.Info().Pos, "this place is evaluated twice by '%s=', so it cannot contain a call, '?' or block", op.Text).
				Note("bind the part to a name first: 'let k = ...;', then write the place with 'k'")})
		}
	default:
		p.fail(eq, "only 'var' locals, array elements and fields can be assigned")
	}
	rhs := p.expr()
	p.expect(";")
	bin := &BinE{Node: Node{Pos: place.Info().Pos}, Op: op.Text, OpPos: op.Pos, L: CloneExpr(place), R: rhs}
	switch pl := place.(type) {
	case *VarE:
		return &AssignS{Pos: pl.Pos, Name: pl.Name, Val: bin, Op: op.Text}
	case *FieldE:
		return &AssignFieldS{Pos: eq.Pos, Place: pl, Val: bin, Op: op.Text}
	}
	ix := place.(*IndexE)
	return &AssignIdxS{Pos: eq.Pos, Arr: ix.Arr, Idx: ix.Idx, Val: bin, Op: op.Text}
}
