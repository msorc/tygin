package check

import (
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// Methods that share a name (DESIGN.md, "Methods that share a name").
//
// Functions of different 'impl T { }' blocks and methods of different
// traits may have the same name. The loader spells each "Owner.name"
// and gives a call of the bare name, f(x, ...) or x.f(...), the
// spellings of those the file sees (CallE.Overloads). The call runs the
// one whose receiver fits the first argument's type: a function of
// 'impl T' when the argument is a T, a trait's method when the
// argument's type implements the trait. The type is read off the
// argument without checking it (receiverType), since how the argument
// is passed (moved, borrowed, copied) depends on the callee.
//
// Passes that run before types are known (the call graph, write sets)
// take every candidate: a call counts as reaching each of them.

// pickOverload sets e.Name to the one of e.Overloads that fits its first
// argument, or reports why none or several do.
func (fs *fstate) pickOverload(e *syntax.CallE) {
	bare := bareMethod(e.Overloads[0])
	if len(e.Args) == 0 {
		throw(diag.Errorf(e.Pos, "cannot tell which '%s' to call: it takes no argument to choose by", bare).
			Note("'%s' is a method of several types or traits (%s); name one: %s(...)", bare, overloadOwners(e.Overloads), e.Overloads[0]))
	}
	t := fs.receiverType(e.Args[0], 0)
	if t == nil {
		throw(diag.Errorf(e.Pos, "cannot tell which '%s' to call from the type of '%s'", bare, describe(e.Args[0])).
			Note("'%s' is a method of several types or traits (%s), picked by the type of the first argument", bare, overloadOwners(e.Overloads)).
			Note("bind the argument with a type first ('let x: T = ...;'), or name the method: %s(...)", e.Overloads[0]))
	}
	var fits []string
	for _, n := range e.Overloads {
		if fs.c.overloadFits(n, t) {
			fits = append(fits, n)
		}
	}
	shown := archDisplay(syntax.TypeString(t))
	switch len(fits) {
	case 1:
		e.Name = fits[0]
		if fs.c.info != nil {
			if d := fs.c.overloadDecl(fits[0]); d != nil {
				fs.c.info.addPick(Pick{Call: e.Pos, Name: bare, Decl: d.Pos, Spelling: fits[0]})
			}
		}
	case 0:
		throw(diag.Errorf(e.Pos, "no '%s' for type '%s'", bare, shown).
			Note("'%s' is a method of %s; '%s' is none of them, and implements none of those traits", bare, overloadOwners(e.Overloads), shown))
	default:
		throw(diag.Errorf(e.Pos, "'%s' is a method of both '%s' and '%s' for type '%s'", bare, overloadOwner(fits[0]), overloadOwner(fits[1]), shown).
			Note("name the one to call: %s(...) or %s(...)", fits[0], fits[1]))
	}
}

// overloadDecl is the declaration of the method n.
func (c *checker) overloadDecl(n string) *syntax.FnDecl {
	if tr := c.methodOf[n]; tr != "" {
		return c.traits[tr].methods[n]
	}
	if sig, ok := c.sig(n); ok {
		return sig.Decl
	}
	if g := c.generics[n]; g != nil {
		return g.decl
	}
	return nil
}

// overloadOwner is the type or trait of a shared method's spelling.
func overloadOwner(n string) string {
	return n[:len(n)-len(bareMethod(n))-1]
}

func overloadOwners(names []string) string {
	var out []string
	for _, n := range names {
		out = append(out, "'"+overloadOwner(n)+"'")
	}
	sort.Strings(out)
	return strings.Join(out, ", ")
}

// overloadFits tells whether the method n takes a first argument of type
// t: a trait's method when t implements the trait, a function of
// 'impl T' when t is a T.
func (c *checker) overloadFits(n string, t syntax.TypeExpr) bool {
	if tr := c.methodOf[n]; tr != "" {
		ok, _ := c.satisfies(t, tr)
		return ok
	}
	var d *syntax.FnDecl
	if sig, ok := c.sig(n); ok {
		d = sig.Decl
	} else if g := c.generics[n]; g != nil {
		d = g.decl
	}
	if d == nil || len(d.Params) == 0 {
		return false
	}
	p := d.Params[0].Ty
	if r, ok := p.(*syntax.TRef); ok {
		p = r.Inner
	}
	return typeHead(p) == typeHead(t)
}

// typeHead is a type without its indices and type arguments: the name
// of a record or enum ('box' for box[int]), else the kind of type.
func typeHead(t syntax.TypeExpr) string {
	switch t := t.(type) {
	case *syntax.TNamed:
		n, _, _ := strings.Cut(t.Name, "[")
		if isTextType(t) {
			return "text"
		}
		return n
	case *syntax.TNat:
		return "int"
	case *syntax.TArr:
		return "arr"
	case nil:
		return ""
	}
	s := syntax.TypeString(t)
	if i := strings.IndexAny(s, "(["); i >= 0 {
		s = s[:i]
	}
	return s
}

// receiverType is the type of the expression x as far as it can be read
// without checking x (nil: not known): a local, a field or element of
// one, a literal, a record, a variant, or a call of a function whose
// result type is written out.
func (fs *fstate) receiverType(x syntax.Expr, depth int) syntax.TypeExpr {
	if depth > 8 {
		return nil
	}
	switch x := x.(type) {
	case *syntax.IntE:
		return &syntax.TInt{}
	case *syntax.BoolE:
		return &syntax.TBool{}
	case *syntax.StrE:
		return &syntax.TStr{}
	case *syntax.FloatE:
		return &syntax.TFloat{}
	case *syntax.UnitE:
		return &syntax.TUnit{}
	case *syntax.RecE:
		return &syntax.TNamed{Name: x.Type}
	case *syntax.VarE:
		if b := fs.lookupBinding(x.Name); b != nil {
			if t, ok := typeArg(b.ty); ok {
				return t
			}
			return nil
		}
		if v := fs.c.variants[x.Name]; v != nil {
			return &syntax.TNamed{Name: v.Enum.Name}
		}
	case *syntax.FieldE:
		n, ok := fs.receiverType(x.X, depth+1).(*syntax.TNamed)
		if !ok {
			return nil
		}
		if def, ok := fs.c.recs.get(n.Name); ok {
			for _, f := range def.Fields {
				if f.Name == x.Field {
					if t, ok := typeArg(f.Ty); ok {
						return t
					}
				}
			}
		}
	case *syntax.IndexE:
		if a, ok := fs.receiverType(x.Arr, depth+1).(*syntax.TArr); ok {
			return a.Elem
		}
	case *syntax.BinE:
		switch x.Op {
		case "==", "!=", "<", "<=", ">", ">=", "&&", "||", "==>":
			return &syntax.TBool{}
		}
		return fs.receiverType(x.L, depth+1)
	case *syntax.UnE:
		if x.Op == "!" {
			return &syntax.TBool{}
		}
		return fs.receiverType(x.X, depth+1)
	case *syntax.CallE:
		return fs.callResultType(x, depth)
	}
	return nil
}

// callResultType is the result type of a call, as receiverType reads it.
func (fs *fstate) callResultType(x *syntax.CallE, depth int) syntax.TypeExpr {
	if x.Field != nil {
		return nil
	}
	if v := fs.c.variants[x.Name]; v != nil {
		return &syntax.TNamed{Name: v.Enum.Name}
	}
	if fs.lookupBinding(x.Name) != nil {
		return nil // a local function value
	}
	if len(x.Overloads) > 0 {
		fs.pickOverload(x)
	}
	var d *syntax.FnDecl
	if sig, ok := fs.c.sig(x.Name); ok {
		d = sig.Decl
	} else if g := fs.c.generics[x.Name]; g != nil {
		d = g.decl
	}
	if d == nil || d.Ret == nil || len(d.Ret.Tys) != 1 {
		return nil
	}
	t := d.Ret.Tys[0]
	if n, ok := t.(*syntax.TNamed); ok {
		for _, tp := range d.TypeParams {
			if tp.Name == n.Name {
				return nil
			}
		}
		if n.Name == selfParam {
			return nil
		}
		if _, ok := fs.c.recs.get(n.Name); !ok && fs.c.enums.at(n.Name) == nil && fs.c.genRecs[n.Name] == nil && !isTextType(n) {
			return nil
		}
	}
	return t
}

// calleeNames are the functions a call may run, as passes that come
// before types read it: its name, or every candidate of a shared method
// name not yet picked.
func calleeNames(x *syntax.CallE) []string {
	if len(x.Overloads) == 0 {
		return []string{x.Name}
	}
	for _, n := range x.Overloads {
		if n == x.Name {
			return []string{n}
		}
	}
	return x.Overloads
}

// callWrites is the write set (computeWrites) of what x may call: for
// several candidates, a parameter any of them writes.
func callWrites(ws map[string][]bool, x *syntax.CallE, key func(string) string) []bool {
	ns := calleeNames(x)
	if len(ns) == 1 {
		return ws[key(ns[0])]
	}
	var out []bool
	for _, n := range ns {
		for i, w := range ws[key(n)] {
			for len(out) <= i {
				out = append(out, false)
			}
			out[i] = out[i] || w
		}
	}
	return out
}

func sameName(n string) string { return n }
