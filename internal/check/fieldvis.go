package check

import (
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// Private fields (DESIGN.md, "Visibility").
//
// A record field without 'pub' is read and written only in the file
// that declares the record and in its impl blocks; a 'pub' field
// everywhere the record's type is visible. The check is by the
// position of the access: the instance of a generic, cloned from its
// template, keeps the template's positions, so a library's generic code
// reaches its own private fields in an instance made anywhere.

// recDecl is the declaration of the record type rec (an instance's
// template's for an instance), or nil.
func (c *checker) recDecl(rec string) (*syntax.TypeDecl, string) {
	if def, ok := c.recs.get(rec); ok && def.Decl != nil {
		return def.Decl, def.Generic
	}
	if td := c.genRecs[rec]; td != nil {
		return td, ""
	}
	return nil, ""
}

// privateField reports the field of the record rec accessed at pos by a
// function of owner (its 'impl', or "") when it may not be.
func (c *checker) privateField(rec, field string, pos diag.Pos, owner string) *diag.Error {
	td, generic := c.recDecl(rec)
	if td == nil || td.Pos.File == pos.File || owner != "" && (owner == td.Name || owner == generic) {
		return nil
	}
	for _, f := range td.Fields {
		if f.Name != field {
			continue
		}
		if f.Pub {
			return nil
		}
		shown := td.Name
		if generic != "" {
			shown = generic
		}
		shown, _, _ = strings.Cut(shown[strings.LastIndexByte(shown, '.')+1:], "[")
		e := diag.Errorf(pos, "'%s' is a private field of '%s'", field, shown).
			Note("a field without 'pub' is used only in the file that declares '%s' (%s) and in its impl blocks", shown, lineRef(pos, td.Pos))
		if strings.HasPrefix(td.Pos.File, "std/") {
			return e.Note("use the functions of '%s' instead", shown)
		}
		return e.Note("mark it 'pub' at %s to use it here, or use the functions of '%s'", posRef(pos, f.Pos), shown)
	}
	return nil
}

// fieldVisible throws when the function being checked may not use the
// field of rec at pos.
func (fs *fstate) fieldVisible(rec, field string, pos diag.Pos) {
	if err := fs.c.privateField(rec, field, pos, fs.sig.Decl.Owner); err != nil {
		throw(err)
	}
}

// fieldsVisibleIn checks the field paths of a static expression of the
// body (an invariant, a measure, a ghost value): a path whose receiver's
// type can be read off (receiverType) names only fields this function
// may use.
func (fs *fstate) fieldsVisibleIn(e syntax.Expr) {
	if e == nil {
		return
	}
	walkExpr(e, func(x syntax.Expr) {
		f, ok := x.(*syntax.FieldE)
		if !ok {
			return
		}
		recv := f.X
		if c, ok := recv.(*syntax.CallE); ok && c.Name == "old" && len(c.Args) == 1 {
			recv = c.Args[0]
		}
		if n, ok := fs.receiverType(recv, 0).(*syntax.TNamed); ok {
			fs.fieldVisible(n.Name, f.Field, f.Pos)
		}
	})
}

// contractFields checks the field paths in d's contract (and a spec fn's
// body) by the declared types of its parameters and results.
func (c *checker) contractFields(d *syntax.FnDecl) {
	env := map[string]syntax.TypeExpr{}
	for _, p := range d.Params {
		env[p.Name] = p.Ty
	}
	if d.Ret != nil {
		if len(d.Ret.Tys) == 1 {
			env["result"] = d.Ret.Tys[0]
		}
		for i, n := range d.Ret.Names {
			if n != "" && i < len(d.Ret.Tys) {
				env[n] = d.Ret.Tys[i]
			}
		}
	}
	var typeOf func(e syntax.Expr) syntax.TypeExpr
	typeOf = func(e syntax.Expr) syntax.TypeExpr {
		var t syntax.TypeExpr
		switch e := e.(type) {
		case *syntax.VarE:
			t = env[e.Name]
		case *syntax.CallE:
			if e.Name == "old" && len(e.Args) == 1 {
				t = typeOf(e.Args[0])
			}
		case *syntax.IndexE:
			if a, ok := typeOf(e.Arr).(*syntax.TArr); ok {
				t = a.Elem
			}
		case *syntax.FieldE:
			if n, ok := typeOf(e.X).(*syntax.TNamed); ok {
				if td, _ := c.recDecl(n.Name); td != nil {
					for _, f := range td.Fields {
						if f.Name == e.Field {
							t = f.Ty
						}
					}
				}
			}
		}
		if r, ok := t.(*syntax.TRef); ok {
			t = r.Inner
		}
		return t
	}
	check := func(e syntax.Expr) {
		if e == nil {
			return
		}
		walkExpr(e, func(x syntax.Expr) {
			if f, ok := x.(*syntax.FieldE); ok {
				if n, ok := typeOf(f.X).(*syntax.TNamed); ok {
					if err := c.privateField(n.Name, f.Field, f.Pos, d.Owner); err != nil {
						throw(err)
					}
				}
			}
		})
	}
	for _, es := range [][]syntax.Expr{d.Requires, d.Ensures, d.Decreases} {
		for _, e := range es {
			check(e)
		}
	}
	if d.Kind == syntax.KSpec {
		check(d.Body)
	}
}
