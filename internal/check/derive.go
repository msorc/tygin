package check

import (
	"encoding/json"
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/syntax"
)

// 'derive Json for order { max_qty as "maxQty", strict }' stands for an
// 'impl Json for order', which is written here as source (gentext.go) from
// the type's declaration, before anything is checked. From then on it is an
// impl like any other: what this file gets wrong is an error of the checker,
// not a hole. So a decoder tests the type's rules (exectest.go) and the
// checker proves from the tests that the value it builds keeps them.
//
// std/json has the functions for the parts of a value. One whose type has
// the trait is decoded with 'json_field[T = ..]' and the like; a type that
// cannot have an impl (a tuple, a u8, an arr of these) gets a function of its
// own, which is passed to 'json_field_with'. Recursive types: every function
// written here says 'decreases s, k' for the size s of the JSON value. The k
// is for functions that hand the same value on.

const jsonFile = "std/json.tgn"

// genProgram is what generated code needs to know of the merged program. The
// types in it are not elaborated yet.
type genProgram struct {
	prog     *syntax.Program
	enums    map[string]*syntax.EnumDecl
	variants map[string]*syntax.EnumDecl // by variant
	types    map[string]*syntax.TypeDecl
	specs    map[string]*syntax.FnDecl
	externs  map[string]bool
	copies   map[string]bool // copied, by name of a type without arguments
	taken    map[string]bool // every top-level name, with and without its prefix
}

func newGenProgram(prog *syntax.Program) *genProgram {
	p := &genProgram{prog: prog, enums: map[string]*syntax.EnumDecl{}, variants: map[string]*syntax.EnumDecl{},
		types: map[string]*syntax.TypeDecl{}, specs: map[string]*syntax.FnDecl{}, externs: map[string]bool{},
		copies: map[string]bool{}, taken: map[string]bool{}}
	for _, ed := range prog.Enums {
		p.enums[ed.Name] = ed
		for _, v := range ed.Variants {
			p.variants[v.Name] = ed
		}
	}
	for _, td := range prog.Types {
		p.types[td.Name] = td
	}
	holes := func(fs []syntax.FieldDecl) { // a field called T__1 is no hole
		for _, f := range fs {
			if holeName.MatchString(f.Name) {
				p.taken[f.Name] = true
			}
		}
	}
	for _, ed := range prog.Enums {
		for _, v := range ed.Variants {
			holes(v.Fields)
		}
	}
	for _, td := range prog.Types {
		holes(td.Fields)
	}
	for _, xd := range prog.Externs {
		p.externs[xd.Name] = true
	}
	for _, d := range prog.Decls {
		if d.Kind == syntax.KSpec {
			p.specs[d.Name] = d
		}
	}
	for n := range topLevelNames(prog) {
		p.taken[n], p.taken[lastName(n)] = true, true
	}
	for _, cd := range prog.Consts {
		p.taken[lastName(cd.Name)] = true
	}
	for _, n := range BuiltinNames() {
		p.taken[n] = true
	}
	for _, n := range strings.Fields("to_int to_i128 to_u64 is_nan is_finite fabs floor ceil sqrt text_eq") {
		p.taken[n] = true
	}
	return p
}

// lastName is a spelling without the prefix of a qualified import.
func lastName(n string) string { return n[strings.LastIndexByte(n, '.')+1:] }

// bareType is t without its indices: 'arr(int)' for 'arr(int, n)'.
func bareType(t syntax.TypeExpr) syntax.TypeExpr {
	return syntax.MapTypes(syntax.CloneType(t), func(x syntax.TypeExpr) syntax.TypeExpr {
		switch x := x.(type) {
		case *syntax.TInt:
			x.Idx = nil
		case *syntax.TBool:
			x.Idx = nil
		case *syntax.TU64:
			x.Idx = nil
		case *syntax.TI128:
			x.Idx = nil
		case *syntax.TArr:
			x.Len = nil
		case *syntax.TNamed:
			x.Args = nil
		}
		return x
	})
}

// copied tells whether values of type t are copied, as an int is: then a
// parameter takes it without '&'.
func (p *genProgram) copied(t syntax.TypeExpr) bool { return p.copiedIn(t, map[string]bool{}) }

func (p *genProgram) copiedIn(t syntax.TypeExpr, open map[string]bool) bool {
	switch t := t.(type) {
	case *syntax.TArr, *syntax.TProj, *syntax.TTuple: // a tuple may be lent whatever is in it
		return false
	case *syntax.TFn:
		return t.Kind == ""
	case *syntax.TNamed:
		if td := p.types[t.Name]; td != nil {
			return td.CStruct
		}
		ed := p.enums[t.Name]
		if ed == nil {
			return false
		}
		key := syntax.TypeString(t)
		if open[key] {
			return false // recursive
		}
		open[key] = true
		defer delete(open, key)
		for _, v := range ed.Variants {
			for _, f := range v.Fields {
				ft := syntax.SubstType(f.Ty, typeArgs(ed.TypeParams, t), nil)
				if tt, ok := ft.(*syntax.TTuple); ok {
					for _, e := range tt.Elems {
						if !p.copiedIn(bareType(e), open) {
							return false
						}
					}
				} else if !p.copiedIn(bareType(ft), open) {
					return false
				}
			}
		}
	}
	return true
}

// lengthField is the field of td whose length is the index i, or "".
func (p *genProgram) lengthField(td *syntax.TypeDecl, i int) string {
	for _, f := range td.Fields {
		var n syntax.Expr
		switch ty := f.Ty.(type) {
		case *syntax.TArr:
			n = ty.Len
		case *syntax.TNamed:
			if ty.Name == "text" && len(ty.Args) == 1 {
				n = ty.Args[0]
			}
		}
		if v, ok := n.(*syntax.VarE); ok && v.Name == td.Params[i].Name {
			return f.Name
		}
	}
	return ""
}

// index is an index argument in the type of a value: the expression written
// there, and how to read the index from the value (nil: it cannot be).
type index struct {
	arg  syntax.Expr
	read syntax.Expr
	ty   syntax.TypeExpr
	of   string // what is compared, for messages: "length" or "value"
}

// indices lists the index arguments of t, the type of the value read. file is
// where the reading code is: it must see the fields it reads.
func (p *genProgram) indices(t syntax.TypeExpr, read syntax.Expr, file string) []index {
	n := at(read)
	length := func(x syntax.Expr) syntax.Expr { return mkCall(n, "len", x) }
	one := func(arg syntax.Expr) []index {
		if arg == nil {
			return nil
		}
		return []index{{arg, read, bareType(t), "value"}}
	}
	var out []index
	switch t := t.(type) {
	case *syntax.TInt:
		return one(t.Idx)
	case *syntax.TBool:
		return one(t.Idx)
	case *syntax.TU64:
		return one(t.Idx)
	case *syntax.TArr:
		if t.Len != nil {
			out = append(out, index{t.Len, length(read), &syntax.TNat{}, "length"})
		}
		return append(out, unreadable(t.Elem)...)
	case *syntax.TTuple:
		for i, e := range t.Elems {
			out = append(out, p.indices(e, &syntax.FieldE{Node: n, X: read, Field: fmt.Sprint(i)}, file)...)
		}
	case *syntax.TNamed:
		for _, a := range t.TypeArgs {
			out = append(out, unreadable(a)...)
		}
		if t.Name == "text" && len(t.Args) == 1 {
			return append(out, index{t.Args[0], length(read), &syntax.TNat{}, "length"})
		}
		ed, td := p.enums[t.Name], p.types[t.Name]
		if ed != nil && len(ed.Params) == 0 && simpleEnum(ed) && len(t.Args) == 1 {
			return append(out, one(t.Args[0])...)
		}
		for i, a := range t.Args {
			ix := index{arg: a}
			if td != nil && i < len(td.Params) {
				for _, f := range td.Fields {
					if !f.Pub && td.Pos.File != file {
						continue
					}
					field := &syntax.FieldE{Node: n, X: read, Field: f.Name}
					for _, fx := range p.indices(f.Ty, field, file) {
						if v, ok := fx.arg.(*syntax.VarE); ok && ix.read == nil && v.Name == td.Params[i].Name {
							ix.read, ix.ty, ix.of = fx.read, fx.ty, fx.of
						}
					}
				}
			}
			out = append(out, ix)
		}
	}
	return out
}

// unreadable lists the index arguments inside t, the type of the elements of
// something.
func unreadable(t syntax.TypeExpr) []index {
	var out []index
	add := func(es ...syntax.Expr) {
		for _, e := range es {
			if e != nil {
				out = append(out, index{arg: e})
			}
		}
	}
	syntax.MapTypes(t, func(x syntax.TypeExpr) syntax.TypeExpr {
		switch x := x.(type) {
		case *syntax.TInt:
			add(x.Idx)
		case *syntax.TBool:
			add(x.Idx)
		case *syntax.TU64:
			add(x.Idx)
		case *syntax.TArr:
			add(x.Len)
		case *syntax.TNamed:
			add(x.Args...)
		}
		return x
	})
	return out
}

// ---- the derives of a program ----

// expandDerives adds the functions that each 'derive' stands for.
func expandDerives(prog *syntax.Program, guard func(func())) {
	if len(prog.Derives) == 0 {
		return
	}
	for _, g := range deriveAll(prog, guard) {
		decls := g.gen.decls()
		for _, d := range decls {
			d.Derived = g.dd
		}
		prog.Decls = append(prog.Decls, decls...)
	}
	prog.Derives = nil
}

// Derived is the source of what one 'derive' stands for.
type Derived struct {
	Decl *syntax.DeriveDecl
	Src  string
}

// DeriveSource gives the source of the impls that the derives in file stand
// for. show tells how that file writes a name of the merged program.
func DeriveSource(prog *syntax.Program, file string, show func(string) string) ([]Derived, []*diag.Error) {
	var errs []*diag.Error
	guard := func(f func()) {
		defer func() {
			if r := recover(); r != nil {
				fl, ok := r.(fail)
				if !ok {
					panic(r)
				}
				errs = append(errs, fl.err)
			}
		}()
		f()
	}
	if _, errs := desugarMethods(prog); len(errs) > 0 {
		return nil, errs
	}
	if err := addTextPrelude(prog); err != nil {
		return nil, []*diag.Error{err}
	}
	if expandConsts(prog, guard); len(errs) > 0 {
		return nil, errs
	}
	var out []Derived
	for _, g := range deriveAll(prog, guard) {
		if g.dd.Pos.File == file {
			out = append(out, Derived{g.dd, g.gen.source(show)})
		}
	}
	return out, errs
}

func deriveAll(prog *syntax.Program, guard func(func())) []*deriver {
	p := newGenProgram(prog)
	lib := map[string]string{} // std/json's names, as the program spells them
	trait := ""
	for _, td := range prog.Traits {
		if td.Pos.File == jsonFile && lastName(td.Name) == "Json" {
			trait = td.Name
			lib["Json"] = td.Name
			for _, m := range td.Methods {
				lib[lastName(m.Name)] = m.Name
			}
		}
	}
	for n, pos := range topLevelNames(prog) {
		if pos.File == jsonFile {
			lib[lastName(n)] = n
		}
	}
	hasImpl := map[string]bool{} // by name of a type
	for _, d := range prog.Decls {
		if d.For != nil && d.Trait == trait {
			if n, ok := d.For.(*syntax.TNamed); ok {
				hasImpl[n.Name] = true
			}
		}
	}
	for _, dd := range prog.Derives {
		if n, ok := dd.For.(*syntax.TNamed); ok && dd.Trait == trait {
			hasImpl[n.Name] = true
		}
	}
	var out []*deriver
	for _, dd := range prog.Derives {
		guard(func() {
			if trait == "" || dd.Trait != trait {
				derivedTrait(prog, dd, trait)
			}
			g := &deriver{p: p, dd: dd, hasImpl: hasImpl, helpers: map[string]string{}}
			g.gen = newGenText(p.taken, dd.TypeParams)
			for n, s := range lib {
				g.gen.names[n] = s
			}
			if g.write() {
				out = append(out, g)
			}
		})
	}
	return out
}

func newGenText(taken map[string]bool, tps []syntax.StaticParam) *genText {
	g := &genText{types: map[string]syntax.TypeExpr{}, exprs: map[string]syntax.Expr{}, names: map[string]string{},
		taken: taken, locals: map[string]bool{}, own: map[string]string{}}
	for _, tp := range tps {
		g.keep = append(g.keep, tp.Name)
	}
	g.reset()
	for _, n := range []string{"v", "fs", "s", "j"} { // in scope with the locals for the fields
		g.keep = append(g.keep, g.loc(n))
	}
	g.reset()
	return g
}

// derivedTrait reports a derive of something else than std/json's Json.
func derivedTrait(prog *syntax.Program, dd *syntax.DeriveDecl, trait string) {
	if dd.Trait == "Json" && trait == "" {
		throw(diag.Errorf(dd.TraitPos, "unknown trait 'Json'").
			Note("it is in the standard library: import \"std/json\""))
	}
	for _, td := range prog.Traits {
		if td.Name == dd.Trait {
			throw(diag.Errorf(dd.TraitPos, "cannot derive '%s': only the Json of std/json can be derived", dd.Trait).
				Note("write 'impl %s for %s { .. }'", dd.Trait, format.TypeString(dd.For)))
		}
	}
	err := diag.Errorf(dd.TraitPos, "unknown trait '%s'", dd.Trait)
	if trait != "" {
		err.Note("only the Json of std/json can be derived: 'derive %s for %s;'", trait, format.TypeString(dd.For))
	}
	throw(err)
}

// deriver writes one impl.
type deriver struct {
	p       *genProgram
	dd      *syntax.DeriveDecl
	gen     *genText
	hasImpl map[string]bool
	name    string            // of the type, without a prefix
	helpers map[string]string // functions for types without the trait: "to" or "from", and the type
	body    map[string]*genFn
}

func (g *deriver) fail(pos diag.Pos, form string, args ...any) *diag.Error {
	return diag.Errorf(pos, "cannot derive Json for '%s': %s", g.name, fmt.Sprintf(form, args...))
}

// part is a field of a record or of a variant's payload.
type part struct {
	name  string
	key   string // in JSON
	ty    syntax.TypeExpr
	pos   diag.Pos
	local string
}

// write makes the source. It gives false if the type names something unknown,
// which is an error of the type.
func (g *deriver) write() bool {
	dd := g.dd
	n, ok := dd.For.(*syntax.TNamed)
	if !ok || g.p.types[n.Name] == nil && g.p.enums[n.Name] == nil {
		shown := format.TypeString(dd.For)
		if ok && !isTypeName(n.Name) && !g.p.externs[n.Name] {
			errf(dd.For.TPos(), "unknown type '%s'", shown)
		}
		throw(diag.Errorf(dd.For.TPos(), "'%s' is no record or enum: only these can be derived", shown))
	}
	td, ed := g.p.types[n.Name], g.p.enums[n.Name]
	g.name = lastName(n.Name)
	var declared diag.Pos
	var tps []syntax.StaticParam
	if td != nil {
		declared, tps = td.Pos, td.TypeParams
	} else {
		declared, tps = ed.Pos, ed.TypeParams
	}
	if declared.File != dd.Pos.File || declared.Line == 0 {
		err := diag.Errorf(dd.For.TPos(), "'derive' is written in the file that declares the type")
		if declared.Line > 0 {
			err.Note("'%s' is declared at %s: a derive reads and builds its private fields too", g.name, lineRef(dd.For.TPos(), declared))
		}
		throw(err)
	}
	if len(n.Args) > 0 {
		throw(diag.Errorf(dd.For.TPos(), "a 'derive' is for the type with any index").
			Note("write 'derive %s for %s'", dd.Trait, format.TypeString(bareType(dd.For))))
	}
	if len(n.TypeArgs) != len(tps) {
		if len(n.TypeArgs) > 0 || len(tps) == 0 {
			errf(dd.For.TPos(), "'%s' takes %s", g.name, plural(len(tps), "type argument"))
		}
		var ps, as []string
		for _, tp := range tps {
			ps, as = append(ps, tp.Name+": "+dd.Trait), append(as, tp.Name)
		}
		throw(diag.Errorf(dd.For.TPos(), "'%s' is generic: the derive says what its type parameters have", g.name).
			Note("write 'derive[%s] %s for %s[%s];'", strings.Join(ps, ", "), dd.Trait, g.name, strings.Join(as, ", ")))
	}
	for _, t := range n.TypeArgs {
		g.known(t, dd.For.TPos())
	}
	sub := typeArgs(tps, n)

	impl := g.gen.newFn()
	impl.line(dd.Pos, "impl%s Json for %s {", g.gen.tparams(dd.TypeParams), g.gen.ty(dd.For))
	if td != nil {
		parts := g.parts(td.Fields, sub, td)
		g.options(parts, nil)
		for _, p := range parts {
			g.known(p.ty, p.pos)
		}
		g.record(impl, td, parts)
	} else {
		var vs []variant
		for i := range ed.Variants {
			v := &ed.Variants[i]
			vs = append(vs, variant{v, lastName(v.Name), g.parts(v.Fields, sub, nil)})
		}
		g.options(nil, vs)
		for _, v := range vs {
			for _, p := range v.parts {
				g.known(p.ty, p.pos)
			}
		}
		g.enum(impl, ed, vs)
	}
	impl.line(dd.Pos, "}")
	return true
}

func plural(n int, what string) string {
	switch n {
	case 0:
		return "no " + what + "s"
	case 1:
		return "one " + what
	}
	return fmt.Sprintf("%d %ss", n, what)
}

// parts lists the fields with their types. An extern struct's types have the
// indices that the parser gave them: they say nothing.
func (g *deriver) parts(fs []syntax.FieldDecl, sub map[string]syntax.TypeExpr, td *syntax.TypeDecl) []part {
	var out []part
	for _, f := range fs {
		ty := syntax.SubstType(f.Ty, sub, nil)
		if td != nil && td.CStruct {
			ty = bareType(ty)
		}
		out = append(out, part{name: f.Name, key: f.Name, ty: ty, pos: f.Pos})
	}
	return out
}

// variant is a variant with its name in JSON.
type variant struct {
	decl  *syntax.VariantDecl
	key   string
	parts []part
}

// options applies the names between the braces to parts or variants, and
// reports two that share a name.
func (g *deriver) options(parts []part, vs []variant) {
	var names []string
	keys := map[string]*string{}
	at := map[string]diag.Pos{}
	what := "field"
	for i := range parts {
		names = append(names, parts[i].name)
		keys[parts[i].name], at[parts[i].name] = &parts[i].key, parts[i].pos
	}
	if vs != nil {
		what = "variant"
	}
	for i := range vs {
		n := lastName(vs[i].decl.Name)
		names = append(names, n)
		keys[n], at[n] = &vs[i].key, vs[i].decl.Pos
	}
	seen := map[string]diag.Pos{}
	for _, o := range g.dd.Opts {
		if o.As == nil {
			continue
		}
		if keys[o.Name] == nil {
			throw(diag.Errorf(o.Pos, "'%s' has no %s '%s'", g.name, what, o.Name).
				Note("its %ss are %s", what, strings.Join(names, ", ")))
		}
		if p, dup := seen[o.Name]; dup {
			throw(diag.Errorf(o.Pos, "'%s' gets a name twice", o.Name).Note("the first one is at %s", lineRef(o.Pos, p)))
		}
		seen[o.Name], at[o.Name] = o.Pos, o.AsPos
		*keys[o.Name] = *o.As
	}
	owner := map[string]string{}
	for _, n := range names {
		k := *keys[n]
		if prev, dup := owner[k]; dup {
			pos := at[n]
			if _, named := seen[n]; !named {
				pos = at[prev]
			}
			throw(diag.Errorf(pos, "the %ss '%s' and '%s' have the same name in JSON, %s", what, prev, n, jsonQuote(k)).
				Note("give one of them another: 'derive %s for %s { %s as \"..\" }'", g.dd.Trait, format.TypeString(g.dd.For), n))
		}
		owner[k] = n
	}
}

func jsonQuote(s string) string {
	var b strings.Builder
	enc := json.NewEncoder(&b)
	enc.SetEscapeHTML(false)
	_ = enc.Encode(s) // a string always encodes
	return strings.TrimSuffix(b.String(), "\n")
}

// ---- types ----

// known reports a type in t that has no JSON.
func (g *deriver) known(t syntax.TypeExpr, pos diag.Pos) {
	no := func(why, note string) {
		err := g.fail(pos, "%s", why)
		if note != "" {
			err.Note("%s", note)
		}
		throw(err)
	}
	shown := format.TypeString(t)
	switch t := t.(type) {
	case *syntax.TInt, *syntax.TBool, *syntax.TNat, *syntax.TU64, *syntax.TFloat:
	case *syntax.TStr:
		no("a 'str' lives for the whole run, and decoded bytes do not", "use a 'text'")
	case *syntax.TI128:
		no("an 'i128' has no JSON", "use a 'text' of its digits")
	case *syntax.TArr:
		g.known(t.Elem, pos)
	case *syntax.TTuple:
		for _, e := range t.Elems {
			g.known(e, pos)
		}
	case *syntax.TNamed:
		ed, td := g.p.enums[t.Name], g.p.types[t.Name]
		switch {
		case t.Name == "text":
		case g.isParam(t.Name):
			for _, tp := range g.dd.TypeParams {
				if tp.Name != t.Name {
					continue
				}
				has := false
				for _, b := range tp.Bounds {
					has = has || b == g.dd.Trait
				}
				if !has {
					throw(g.fail(tp.Pos, "nothing says that '%s' has Json", tp.Name).
						Note("write 'derive[%s: %s] ..'", tp.Name, strings.Join(append([]string{g.dd.Trait}, tp.Bounds...), " + ")))
				}
			}
		case ed != nil && ed.Name == "option":
			if len(t.TypeArgs) == 1 {
				if in, ok := t.TypeArgs[0].(*syntax.TNamed); ok && in.Name == "option" {
					no(fmt.Sprintf("null would mean two values of '%s'", shown), "use an enum with a variant for each case")
				}
				g.known(t.TypeArgs[0], pos)
			}
		case ed == nil && td == nil:
			if g.p.externs[t.Name] || syntax.IsDyn(t.Name) || isTypeName(t.Name) {
				no(fmt.Sprintf("a '%s' exists only in the running program", shown), "")
			}
			errf(t.Pos, "unknown type '%s'", t.Name)
		case ed != nil && ed.Pos.Line == 0, !g.hasImpl[t.Name]:
			err := g.fail(pos, "'%s' has no Json", shown)
			if ed == nil || ed.Pos.Line > 0 {
				err.Note("add 'derive %s for %s;' next to the type, or an 'impl %s for %s'", g.dd.Trait, format.TypeString(bareType(t)), g.dd.Trait, format.TypeString(bareType(t)))
			}
			throw(err)
		default:
			if g.isLib(t, "std/map.tgn", "map") && len(t.TypeArgs) == 2 {
				if k, ok := t.TypeArgs[0].(*syntax.TNamed); !ok || k.Name != "text" {
					no(fmt.Sprintf("'%s' is no JSON object, whose members are named by texts", shown), "use a map[text, V], or a vec of pairs")
				}
			}
			for _, a := range t.TypeArgs {
				g.known(a, pos)
			}
			if !g.hasTrait(t, true) && !g.isLib(t, "std/vec.tgn", "vec") && !g.isLib(t, "std/map.tgn", "map") {
				no(fmt.Sprintf("'%s' is read by its impl for any type that has Json, and a type argument here has none", shown),
					"tuples, arrays and the integers of a fixed width have Json only as fields: use an 'int' or a record there")
			}
		}
	case *syntax.TFn:
		no("a function has no JSON", "")
	case *syntax.TUnit:
		no("a 'unit' has no JSON", "")
	default:
		no(fmt.Sprintf("'%s' has no JSON", shown), "")
	}
}

// isTypeName tells whether n is a built-in type of things that only exist in
// the running program.
func isTypeName(n string) bool {
	switch n {
	case "sender", "receiver", "task":
		return true
	}
	return isHandleName(n)
}

func (g *deriver) isParam(n string) bool {
	for _, tp := range g.dd.TypeParams {
		if tp.Name == n {
			return true
		}
	}
	return false
}

// isLib tells whether t is the type name of a standard library file.
func (g *deriver) isLib(t syntax.TypeExpr, file, name string) bool {
	n, ok := t.(*syntax.TNamed)
	if !ok {
		return false
	}
	td := g.p.types[n.Name]
	return td != nil && td.Pos.File == file && lastName(n.Name) == name
}

// hasTrait tells whether t itself has Json. Writing, a u8 does: it is an int.
func (g *deriver) hasTrait(t syntax.TypeExpr, read bool) bool {
	switch t := t.(type) {
	case *syntax.TInt, *syntax.TBool, *syntax.TFloat, *syntax.TU64:
		return true
	case *syntax.TNat:
		return !read
	case *syntax.TNamed:
		for _, a := range t.TypeArgs {
			if !g.hasTrait(a, read) {
				return false
			}
		}
		return true
	}
	return false
}

// tyArgs is '[T = T]' for a helper's type parameters, or "".
func tyArgs(ps []syntax.StaticParam) string {
	var out []string
	for _, p := range ps {
		out = append(out, p.Name+" = "+p.Name)
	}
	if len(out) == 0 {
		return ""
	}
	return "[" + strings.Join(out, ", ") + "]"
}

// paramsIn are the derive's type parameters that t mentions.
func (g *deriver) paramsIn(t syntax.TypeExpr) []syntax.StaticParam {
	used := map[string]bool{}
	syntax.MapTypes(t, func(x syntax.TypeExpr) syntax.TypeExpr {
		if n, ok := x.(*syntax.TNamed); ok {
			used[n.Name] = true
		}
		return x
	})
	var out []syntax.StaticParam
	for _, tp := range g.dd.TypeParams {
		if used[tp.Name] {
			out = append(out, tp)
		}
	}
	return out
}

// helper gives the function that reads ("from") or writes ("to") a t, made by
// write the first time.
func (g *deriver) helper(dir string, t syntax.TypeExpr, write func(f *genFn, name, tps string)) string {
	ps := g.paramsIn(t)
	key := dir + " " + syntax.TypeString(t)
	name := g.helpers[key]
	if name == "" {
		name = g.gen.global(g.name + map[string]string{"from": "_read", "to": "_write"}[dir])
		g.helpers[key] = name
		write(g.gen.newFn(), name, g.gen.tparams(ps))
	}
	return name + tyArgs(ps)
}

func elemOf(t syntax.TypeExpr, i int) syntax.TypeExpr { return t.(*syntax.TNamed).TypeArgs[i] }

// ---- decoding ----

// reader is the function that decodes a t from a borrowed JSON value.
func (g *deriver) reader(t syntax.TypeExpr, pos diag.Pos) string {
	switch t := t.(type) {
	case *syntax.TNat:
		if t.Fixed == "" {
			return "json_nat"
		}
		return "json_" + t.Fixed
	}
	return g.helper("from", t, func(f *genFn, name, tps string) {
		ty := g.gen.ty(t)
		head := func(k int) {
			f.line(pos, "fn %s%s($v: &json($s)) -> result[%s, decode_error] decreases $s, %d =", name, tps, ty, k)
		}
		tt, isTuple := t.(*syntax.TTuple)
		at, isArr := t.(*syntax.TArr)
		switch {
		case g.hasTrait(t, true):
			head(1)
			f.line(pos, "  from_json[Self = %s]($v)", ty)
		case isArr:
			head(1)
			f.line(pos, "  %s", g.readArr(at.Elem, pos))
		case isTuple:
			what := g.gen.str("an array of " + plural(len(tt.Elems), "element"))
			head(0)
			f.line(pos, "  match $v {")
			f.line(pos, "    JArr($items) => {")
			f.line(pos, "      json_count($items, %d, %s)?;", len(tt.Elems), what)
			var got []string
			for i, e := range tt.Elems {
				x := fmt.Sprintf("$x%d", i)
				if g.hasTrait(e, true) {
					f.line(pos, "      let %s = json_item[T = %s]($items, %d)?;", x, g.gen.ty(e), i)
				} else {
					f.line(pos, "      let %s = json_item_with[T = %s]($items, %d, %s)?;", x, g.gen.ty(e), i, g.reader(e, pos))
				}
				if i < len(tt.Elems)-1 && !g.p.copied(e) {
					f.line(pos, "      errdefer free(%s);", x)
				}
				got = append(got, x)
			}
			f.line(pos, "      Ok[T = %s]((%s))", ty, strings.Join(got, ", "))
			f.line(pos, "    }")
			f.line(pos, "    _ => json_wrong(%s),", what)
			f.line(pos, "  }")
		case t.(*syntax.TNamed).Name == "option":
			head(2)
			in := elemOf(t, 0)
			one := g.readSame(in, pos)
			f.line(pos, "  match $v { JNull => Ok(None), _ => Ok[T = %s](Some(%s?)) }", ty, one)
		case g.isLib(t, "std/map.tgn", "map"):
			head(1)
			f.line(pos, "  json_map_with($v, %s)", g.reader(elemOf(t, 1), pos))
		default:
			head(1)
			f.line(pos, "  json_vec_with($v, %s)", g.reader(elemOf(t, 0), pos))
		}
	})
}

// readArr decodes v as an array of e.
func (g *deriver) readArr(e syntax.TypeExpr, pos diag.Pos) string {
	if g.hasTrait(e, true) {
		return fmt.Sprintf("json_arr[T = %s]($v)", g.gen.ty(e))
	}
	return fmt.Sprintf("json_arr_with[T = %s]($v, %s)", g.gen.ty(e), g.reader(e, pos))
}

// readSame decodes v itself as a t.
func (g *deriver) readSame(t syntax.TypeExpr, pos diag.Pos) string {
	if a, ok := t.(*syntax.TArr); ok {
		return g.readArr(a.Elem, pos)
	}
	return g.reader(t, pos) + "($v)"
}

// member decodes the member of fs for p.
func (g *deriver) member(p part) string {
	t := bareType(p.ty)
	key := g.gen.str(p.key)
	var get string
	a, isArr := t.(*syntax.TArr)
	switch {
	case g.hasTrait(t, true):
		get = fmt.Sprintf("json_field[T = %s]($fs, %s)?", g.gen.ty(t), key)
	case isArr && g.hasTrait(a.Elem, true):
		get = fmt.Sprintf("json_field_arr[T = %s]($fs, %s)?", g.gen.ty(a.Elem), key)
	default:
		get = fmt.Sprintf("json_field_with[T = %s]($fs, %s, %s)?", g.gen.ty(t), key, g.reader(t, p.pos))
	}
	if n, ok := t.(*syntax.TNamed); ok && n.Name == "option" {
		return fmt.Sprintf("if json_named($fs, %s) { %s } else { None[T = %s] }", key, get, g.gen.ty(n.TypeArgs[0]))
	}
	return get
}

// members writes the body that decodes the fields parts from the object fs,
// tests the rules and gives Ok(build). params are the indices of the type;
// in a record each must come from a field.
func (g *deriver) members(f *genFn, ind string, parts []part, params []syntax.StaticParam, rules []syntax.Expr, isEnum bool, build func() string) {
	dd := g.dd
	if dd.Strict() != nil {
		f.line(dd.Pos, "%s%s($fs)?;", ind, g.onlyKeys(parts))
	}
	names := map[string]testName{}
	for i := range parts {
		p := &parts[i]
		p.local = g.gen.local(p.name)
		f.line(p.pos, "%slet %s = %s;", ind, p.local, g.member(*p))
		if t := bareType(p.ty); !g.p.copied(t) {
			f.line(p.pos, "%serrdefer free(%s);", ind, p.local)
		}
		names[p.name] = testName{read: mkVar(syntax.Node{Pos: p.pos}, p.local), ty: bareType(p.ty)}
	}

	// Indices: the first field that has one gives it, the others are tested.
	isParam := map[string]bool{}
	for _, sp := range params {
		isParam[sp.Name] = true
	}
	given := map[string]string{} // the field that gives an index
	shown := map[string]syntax.Expr{}
	type equal struct {
		field part
		ix    index
	}
	var tests []equal
	for _, p := range parts {
		for _, ix := range g.p.indices(p.ty, mkVar(syntax.Node{Pos: p.pos}, p.local), dd.Pos.File) {
			if v, ok := ix.arg.(*syntax.VarE); ok && isParam[v.Name] && given[v.Name] == "" && ix.read != nil {
				given[v.Name] = p.name
				names[v.Name] = testName{read: ix.read, ty: ix.ty}
				shown[v.Name] = g.gen.unlocal(ix.read, parts)
				continue
			}
			tests = append(tests, equal{p, ix})
		}
	}
	for _, sp := range params {
		if given[sp.Name] != "" {
			continue
		}
		if !isEnum {
			throw(g.fail(sp.Pos, "no field gives its index '%s'", sp.Name).
				Note("the JSON holds only the fields: an index must be the length of an array or the value of a field, such as '%s: int(%s)'", sp.Name, sp.Name))
		}
		names[sp.Name] = testName{why: "no field of the variant gives the index '" + sp.Name + "'"}
	}
	et := &execTest{prog: g.p, gen: g.gen, names: names, name: g.name + "_rule", tparams: dd.TypeParams}
	for _, q := range tests {
		pos := q.field.pos
		if q.ix.read == nil {
			throw(g.fail(pos, "the index '%s' in the type of '%s' cannot be tested when it is decoded", format.ExprString(q.ix.arg), q.field.name).
				Note("leave it out, or write the impl by hand"))
		}
		msg := ""
		v, isVar := q.ix.arg.(*syntax.VarE)
		switch {
		case isVar && given[v.Name] != "" && q.ix.of == "length" && strings.HasPrefix(format.ExprString(shown[v.Name]), "len("):
			msg = fmt.Sprintf("%s and %s must have the same length", given[v.Name], q.field.name)
		default:
			msg = fmt.Sprintf("must satisfy %s == %s", format.ExprString(g.gen.unlocal(q.ix.read, parts)), g.show(q.ix.arg, shown))
		}
		// The index as a value of its own, which the test compares.
		names["="] = testName{read: q.ix.read, ty: q.ix.ty}
		n := syntax.Node{Pos: pos}
		g.rule(f, ind, et, &syntax.BinE{Node: n, Op: "==", L: mkVar(n, "="), R: q.ix.arg}, msg)
		delete(names, "=")
	}
	for _, r := range rules {
		if isEnum && mentionsUngiven(r, names) {
			continue // which index the variant has is not in the JSON: the checker finds one
		}
		g.rule(f, ind, et, r, "must satisfy "+g.show(r, shown))
	}
	f.line(dd.Pos, "%sOk(%s)", ind, build())
}

func mentionsUngiven(e syntax.Expr, names map[string]testName) bool {
	found := false
	syntax.Walk(e, func(x syntax.Expr) {
		if v, ok := x.(*syntax.VarE); ok {
			if n, ok := names[v.Name]; ok && n.read == nil {
				found = true
			}
		}
	})
	return found
}

// rule writes the test of a clause.
func (g *deriver) rule(f *genFn, ind string, et *execTest, clause syntax.Expr, msg string) {
	cond, none := et.test(clause)
	if none != nil {
		pos := clause.Info().Pos
		throw(g.fail(pos, "a decoder cannot test the rule '%s'", strings.TrimPrefix(msg, "must satisfy ")).
			Note("%s", none.why).
			Note("write 'impl %s for %s' by hand, or change the rule", g.dd.Trait, format.TypeString(g.dd.For)))
	}
	f.line(clause.Info().Pos, "%sjson_rule(%s, %s)?;", ind, g.gen.ex(cond), g.gen.str(msg))
}

// show prints a clause with what gives each index in its place, and names as
// their file writes them.
func (g *deriver) show(e syntax.Expr, given map[string]syntax.Expr) string {
	e = syntax.SubstNames(e, func(v *syntax.VarE) syntax.Expr {
		if x := given[v.Name]; x != nil {
			return syntax.CloneExpr(x)
		}
		return nil
	})
	return format.ExprString(renameExpr(e, lastName))
}

// onlyKeys is a function that gives an error for a member of an object that
// none of parts is for.
func (g *deriver) onlyKeys(parts []part) string {
	name := g.gen.global(g.name + "_members")
	f := g.gen.newFn()
	pos := g.dd.Strict().Pos
	tests := []string{"false"}
	if len(parts) > 0 {
		tests = nil
	}
	for _, p := range parts {
		tests = append(tests, fmt.Sprintf("text_eq($key, %s)", g.gen.str(p.key)))
	}
	f.line(pos, "fn %s($fs: &jfields) -> result[unit, decode_error] {", name)
	f.line(pos, "  var $rest = $fs;")
	f.line(pos, "  while $rest != JFNil decreases $rest.n {")
	f.line(pos, "    match $rest {")
	f.line(pos, "      JFCons($key, _, $tail) => {")
	f.line(pos, "        if !(%s) { json_unknown($key)?; }", strings.Join(tests, " || "))
	f.line(pos, "        $rest = $tail;")
	f.line(pos, "      }")
	f.line(pos, "    }")
	f.line(pos, "  }")
	f.line(pos, "  Ok(())")
	f.line(pos, "}")
	return name
}

// ---- encoding ----

// put is the JSON of the borrowed value x of type t.
func (g *deriver) put(t syntax.TypeExpr, x string, pos diag.Pos) string {
	if g.hasTrait(t, false) {
		return "to_json(" + x + ")"
	}
	if a, ok := t.(*syntax.TArr); ok && g.hasTrait(a.Elem, false) {
		return "json_of_arr(" + x + ")"
	}
	if g.isLib(t, "std/vec.tgn", "vec") { // written like its array
		t, x = &syntax.TArr{Elem: elemOf(t, 0)}, x+".data"
	}
	return g.writer(t, pos) + "(" + x + ")"
}

// writer is the function that encodes a t. It has its own loop and takes no
// function for the elements: what a function value may write is unknown, and
// with it what json_encode may write.
func (g *deriver) writer(t syntax.TypeExpr, pos diag.Pos) string {
	return g.helper("to", t, func(f *genFn, name, tps string) {
		ty := t
		if a, ok := t.(*syntax.TArr); ok {
			ty = &syntax.TArr{Elem: a.Elem, Len: mkVar(syntax.Node{}, g.gen.loc("n"))}
		}
		if !g.p.copied(t) {
			ty = &syntax.TRef{Inner: ty}
		}
		head := func(eq string) { f.line(pos, "fn %s%s($x: %s) -> json %s", name, tps, g.gen.ty(ty), eq) }
		switch t := t.(type) {
		case *syntax.TTuple:
			head("=")
			out := "JNil"
			for i := len(t.Elems) - 1; i >= 0; i-- {
				out = fmt.Sprintf("JCons(%s, %s)", g.put(t.Elems[i], fmt.Sprintf("$x.%d", i), pos), out)
			}
			f.line(pos, "  JArr(%s)", out)
		case *syntax.TArr:
			head("{")
			f.line(pos, "  var $out: jlist = JNil;")
			f.line(pos, "  for $i in 0..$n rev { $out = JCons(%s, $out); }", g.put(t.Elem, "$x[$i]", pos))
			f.line(pos, "  JArr($out)")
			f.line(pos, "}")
		case *syntax.TNamed:
			if t.Name == "option" {
				head("=")
				f.line(pos, "  match $x { None => JNull, Some($y) => %s }", g.put(t.TypeArgs[0], "$y", pos))
				return
			}
			head("{") // a map
			f.line(pos, "  var $out: jfields = JFNil;")
			f.line(pos, "  for $i in 0..len($x.keys) rev {")
			f.line(pos, "    $out = JFCons(slice($x.keys[$i], 0, len($x.keys[$i])), %s, $out);", g.put(t.TypeArgs[1], "$x.vals[$i]", pos))
			f.line(pos, "  }")
			f.line(pos, "  JObj($out)")
			f.line(pos, "}")
		}
	})
}

// object writes the members of an object into the local j, last one first.
func (g *deriver) object(f *genFn, ind string, parts []part, read func(part) string) {
	f.line(g.dd.Pos, "%slet $j = JFNil;", ind)
	for i := len(parts) - 1; i >= 0; i-- {
		p := parts[i]
		f.line(p.pos, "%slet $j = json_member(%s, %s, $j);", ind, g.gen.str(p.key), g.put(bareType(p.ty), read(p), p.pos))
	}
}

// ---- records and enums ----

func (g *deriver) record(f *genFn, td *syntax.TypeDecl, parts []part) {
	pos := g.dd.Pos
	ty := g.gen.ty(g.dd.For)
	f.line(pos, "  fn to_json($x: &%s) -> json {", ty)
	g.object(f, "    ", parts, func(p part) string { return "$x." + p.name })
	f.line(pos, "    JObj($j)")
	f.line(pos, "  }")
	f.line(pos, "  fn from_json($v: &json($s)) -> result[%s, decode_error] decreases $s, 0 =", ty)
	f.line(pos, "    match $v {")
	g.gen.reset()
	f.line(pos, "      JObj($fs) => {")
	params := td.Params
	if td.CStruct {
		params = nil
	}
	g.members(f, "        ", parts, params, td.Requires, false, func() string {
		var fields []string
		for _, p := range parts {
			fields = append(fields, p.name+": "+p.local)
		}
		return g.gen.name(td.Name) + " { " + strings.Join(fields, ", ") + " }"
	})
	f.line(pos, "      }")
	f.line(pos, "      _ => json_wrong(\"an object\"),")
	f.line(pos, "    }")
}

func (g *deriver) enum(f *genFn, ed *syntax.EnumDecl, vs []variant) {
	pos := g.dd.Pos
	ty := g.gen.ty(g.dd.For)
	// The strings and the objects, in the order of the declaration.
	var plain, loaded []variant
	var forms []string
	for _, v := range vs {
		if len(v.parts) == 0 {
			plain = append(plain, v)
			forms = append(forms, jsonQuote(v.key))
		} else {
			loaded = append(loaded, v)
			forms = append(forms, "{"+jsonQuote(v.key)+": {..}}")
		}
	}
	what := strings.Join(forms, ", ")
	if len(forms) > 1 {
		what = "one of " + what
	}
	wrong := "json_wrong(" + g.gen.str(what) + ")"

	f.line(pos, "  fn to_json($x: &%s) -> json =", ty)
	f.line(pos, "    match $x {")
	for _, v := range vs {
		n := g.gen.name(v.decl.Name)
		if len(v.parts) == 0 {
			f.line(v.decl.Pos, "      %s => JStr(text_of(%s)),", n, g.gen.str(v.key))
			continue
		}
		g.gen.reset()
		var binds []string
		for i := range v.parts {
			v.parts[i].local = g.gen.local(v.parts[i].name)
			binds = append(binds, v.parts[i].local)
		}
		f.line(v.decl.Pos, "      %s(%s) => {", n, strings.Join(binds, ", "))
		g.object(f, "        ", v.parts, func(p part) string { return p.local })
		f.line(v.decl.Pos, "        JObj(json_member(%s, JObj($j), JFNil))", g.gen.str(v.key))
		f.line(v.decl.Pos, "      }")
	}
	f.line(pos, "    }")

	f.line(pos, "  fn from_json($v: &json($s)) -> result[%s, decode_error] decreases $s, 0 =", ty)
	f.line(pos, "    match $v {")
	if len(plain) > 0 {
		f.line(pos, "      JStr($t) =>")
		for _, v := range plain {
			f.line(v.decl.Pos, "        if text_eq($t, %s) { Ok(%s) } else", g.gen.str(v.key), g.gen.name(v.decl.Name))
		}
		f.line(pos, "        { %s },", wrong)
	}
	if len(loaded) > 0 {
		f.line(pos, "      JObj($fs) => match $fs {")
		f.line(pos, "        JFCons($key, $x, $rest) =>")
		f.line(pos, "          if $rest != JFNil { %s } else", wrong)
		for _, v := range loaded {
			f.line(v.decl.Pos, "          if text_eq($key, %s) { json_within($key, %s($x)) } else", g.gen.str(v.key), g.payload(ed, v))
		}
		f.line(pos, "          { %s },", wrong)
		f.line(pos, "        JFNil => %s,", wrong)
		f.line(pos, "      }")
	}
	f.line(pos, "      _ => %s,", wrong)
	f.line(pos, "    }")
}

// payload is the function that decodes the payload of v.
func (g *deriver) payload(ed *syntax.EnumDecl, v variant) string {
	pos := v.decl.Pos
	ps := g.paramsIn(g.dd.For)
	name := g.gen.global(g.name + "_" + lastName(v.decl.Name))
	f := g.gen.newFn()
	f.line(pos, "fn %s%s($v: &json($s)) -> result[%s, decode_error] decreases $s, 0 =", name, g.gen.tparams(ps), g.gen.ty(g.dd.For))
	f.line(pos, "  match $v {")
	f.line(pos, "    JObj($fs) => {")
	g.gen.reset()
	var rules []syntax.Expr
	if v.decl.Where != nil {
		rules = conjuncts(v.decl.Where)
	}
	g.members(f, "      ", v.parts, ed.Params, rules, true, func() string {
		var args []string
		for _, p := range v.parts {
			args = append(args, p.local)
		}
		return g.gen.name(v.decl.Name) + "(" + strings.Join(args, ", ") + ")"
	})
	f.line(pos, "    }")
	f.line(pos, "    _ => json_wrong(\"an object\"),")
	f.line(pos, "  }")
	return name + tyArgs(ps)
}

// ---- errors ----

// derivedErr says of an error in generated code where the code comes from.
func derivedErr(d *syntax.FnDecl, e *diag.Error) *diag.Error {
	dd := d.Derived
	if dd == nil || e.Warning || strings.HasPrefix(e.Msg, "derive ") {
		return e
	}
	e.Msg = fmt.Sprintf("derive Json for %s: the code it stands for does not check: %s", format.TypeString(renameType(dd.For, lastName)), e.Msg)
	return e.Note("'tygin emit-derive FILE' prints the code; an 'impl' written by hand can take its place")
}

// hideDerived drops the functions a 'derive' stands for from a list for a
// message, if others remain.
func hideDerived(ds []*syntax.FnDecl) []*syntax.FnDecl {
	var out []*syntax.FnDecl
	for _, d := range ds {
		if d.Derived == nil {
			out = append(out, d)
		}
	}
	if len(out) == 0 {
		return ds
	}
	return out
}
