package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Structural equality, order and printing: '==' and 'print' work on
// records and on enums with payloads when every field has the operation,
// '<' (and '<=', '>', '>=') on records whose fields all have an order
// (compared field by field, in declaration order), and '==' and '<' on
// texts (bytes; a proper prefix comes first). Both sides
// of '==' and the argument of print are borrowed, never moved (linear
// values are looked at in place), and a value that is not a name or a
// place would be leaked, so it is rejected. The satisfaction rules also
// give such types the bounds Eq and Show (bounds.go).

// structural tells whether the record or enum type t has the bound b
// ("Eq", "Ord" or "Show") because all its fields do, and if not, why. A type
// that refers to itself is assumed to have it while it is examined.
func (c *checker) structural(t *syntax.TNamed, b string, seen map[string]bool) (bool, string) {
	if seen[t.Name] {
		return true, ""
	}
	seen[t.Name] = true
	name := archDisplay(t.Name)
	if def, ok := c.enums.get(t.Name); ok {
		if def.Dyn != "" { // dyn.go: any type with an impl may be inside
			return false, fmt.Sprintf("'%s' has no %s: it may hold any type with an impl of '%s'", name, opName(b), def.Dyn)
		}
		if b == "Ord" {
			if def.Simple {
				return true, ""
			}
			return false, fmt.Sprintf("'%s' has payloads or indices; only records and enums like 'enum Color { Red, Green }' have '<'", name)
		}
		for _, v := range def.Decl.Variants {
			for _, f := range v.Fields {
				if ok, why := c.fieldSat(f.Ty, b, seen); !ok {
					return false, fmt.Sprintf("payload '%s' of '%s' in '%s': %s", f.Name, v.Name, name, why)
				}
			}
		}
		return true, ""
	}
	if def, ok := c.recs.get(t.Name); ok {
		for _, f := range def.Decl.Fields {
			if ok, why := c.fieldSat(f.Ty, b, seen); !ok {
				return false, fmt.Sprintf("field '%s' of '%s': %s", f.Name, name, why)
			}
		}
		return true, ""
	}
	return false, ""
}

// fieldSat is structural for the type of one field.
func (c *checker) fieldSat(t syntax.TypeExpr, b string, seen map[string]bool) (bool, string) {
	what := func(s string) string { return fmt.Sprintf("%s has no %s", s, opName(b)) }
	switch t := t.(type) {
	case *syntax.TInt, *syntax.TNat, *syntax.TFloat, *syntax.TU64, *syntax.TI128:
		return true, ""
	case *syntax.TBool:
		if b == "Ord" {
			return false, "bools have '==' but no order ('<')"
		}
		return true, ""
	case *syntax.TStr:
		if b == "Eq" || b == "Ord" {
			return false, "str values cannot be compared; use a text and text_eq"
		}
		return true, ""
	case *syntax.TUnit: // all units are equal, and shown as ()
		if b == "Ord" {
			return false, what("unit")
		}
		return true, ""
	case *syntax.TArr:
		if b == "Ord" {
			return false, what("an array")
		}
		return c.fieldSat(t.Elem, b, seen)
	case *syntax.TFn:
		return false, what("a function value")
	case *syntax.TTuple: // part by part
		for i, e := range t.Elems {
			if ok, why := c.fieldSat(e, b, seen); !ok {
				return false, fmt.Sprintf("part %d of %s: %s", i, syntax.TypeString(t), why)
			}
		}
		return true, ""
	case *syntax.TNamed:
		switch t.Name {
		case "text":
			return true, ""
		case "file", "conn", "listener", "udp", "process":
			return false, what("'" + t.Name + "'")
		case "sender", "receiver":
			return false, what("a channel endpoint")
		case "task":
			return false, what("a task handle")
		}
		if def, ok := c.enums.get(t.Name); ok {
			if def.Arch != nil {
				if def.Arch.caps.has(b) {
					return true, ""
				}
				return false, "'" + def.Arch.fn + "' declares [" + boundsText(def.Arch.param, def.Arch.bounds) + "]; add '" + b + "' there"
			}
			return c.structural(t, b, seen)
		}
		if _, ok := c.recs.get(t.Name); ok {
			return c.structural(t, b, seen)
		}
		return false, what("'" + archDisplay(t.Name) + "'")
	}
	return false, what("this type")
}

func opName(b string) string {
	switch b {
	case "Eq":
		return "'=='"
	case "Ord":
		return "'<'"
	}
	return "print"
}

// needStruct rejects, at pos, an operation ("==", print, ...) on a record
// or an enum with payloads that lacks the bound b.
func (fs *fstate) needStruct(t Ty, b string, pos diag.Pos, what string) {
	var te syntax.TypeExpr
	switch t := t.(type) {
	case TyRec:
		te = &syntax.TNamed{Name: t.Name}
	case TyEnum:
		te = &syntax.TNamed{Name: t.Name}
	case TyTup: // part by part
		var ok bool
		if te, ok = typeArg(t); !ok {
			throw(diag.Errorf(pos, "%s cannot be used on %s", what, shape(t)).
				Note("compare or print the parts you need"))
		}
	default:
		return
	}
	ok, why := fs.c.satisfies(te, b)
	if ok {
		return
	}
	if tr, ok := dynOf(t); ok {
		throw(diag.Errorf(pos, "%s cannot be used on 'dyn %s': it may hold any type that implements '%s'", what, tr, tr).
			Note("call its methods instead; to show or compare it, give trait '%s' a method that does", tr))
	}
	err := diag.Errorf(pos, "%s cannot be used on %s: not every part of it has %s", what, shape(t), opName(b))
	if why != "" {
		err = err.Note("%s", why)
	}
	throw(err.Note("compare or print the parts you need, or use 'match' to look inside"))
}

// placeArg infers an operand that is only looked at: a linear value
// named by a variable, a field or an element is borrowed in place.
// Anything else linear would be leaked.
func (fs *fstate) placeArg(e syntax.Expr) Ty { return fs.placeOrText(e, false) }

// placeOrText is placeArg; with temp set, a call that gives a new text
// is fine too, since the built-in it is passed to frees it (outArg).
func (fs *fstate) placeOrText(e syntax.Expr, temp bool) Ty {
	// A comparison inside the index (a[s - 1] == k) runs placeArg again:
	// the outer place stays allowed after it.
	prev := fs.placeOK
	switch x := e.(type) {
	case *syntax.VarE:
		if b := fs.lookupBinding(x.Name); b != nil && isLinear(b.ty) {
			return fs.borrowAny(x)
		}
	case *syntax.SliceE: // a part of a text is written out in place (view.go)
		if se, ok := fs.viewPlace(x); ok {
			return fs.view(se)
		}
	case *syntax.FieldE, *syntax.IndexE:
		if !fs.ghost && fs.erased == 0 {
			fs.placeOK = e
		}
	}
	t := fs.infer(e)
	fs.placeOK = prev
	if _, isCall := e.(*syntax.CallE); temp && isCall && isText(t) {
		return t
	}
	if isLinear(t) {
		_, isPlace := e.(*syntax.FieldE)
		_, isElem := e.(*syntax.IndexE)
		_, isVar := e.(*syntax.VarE) // a variant without a payload is a static node
		if _, isEnum := t.(TyEnum); !(isPlace || isElem || isVar && isEnum) {
			throw(fs.tempLeak(e, t)) // howto.go
		}
	}
	return t
}

// structEq checks '==' and '!=' on two records or enums with payloads.
// The result is the known part K of the structural equality (valueeq.go),
// with a fresh bool for the parts no term holds ('K && u'); in erased
// code such a part is an error.
func (fs *fstate) structEq(e *syntax.BinE, lt, rt Ty) Ty {
	if hasErr(lt) || hasErr(rt) {
		return TyBool{fs.fresh("", static.SBool)}
	}
	same := false
	switch a := lt.(type) {
	case TyRec:
		b, ok := rt.(TyRec)
		same = ok && a.Name == b.Name
	case TyEnum:
		b, ok := rt.(TyEnum)
		same = ok && a.Name == b.Name
	case TyTup:
		same = sameTupShape(a, rt)
	}
	if !same {
		errf(e.R.Info().Pos, "cannot compare %s with %s", shape(lt), shape(rt))
	}
	fs.needStruct(lt, "Eq", e.Pos, "'"+e.Op+"'")
	e.StructEq = true
	return fs.valueEqTy(e, lt, rt)
}

// valueEqTy is the bool of '==' or '!=' (e) on two values of one type.
func (fs *fstate) valueEqTy(e *syntax.BinE, lt, rt Ty) Ty {
	w := fs.codeWalk()
	res := w.eq(lt, rt, nil, srcText(e.L))
	if w.drops(e.Known) { // Known: an assert in an instance (opaque.go)
		if fs.erasedCmp() {
			throwIf(true, w.err(e))
		}
		res = static.And(res, fs.fresh("("+srcText(e)+")", static.SBool))
	}
	if e.Op == "!=" {
		return TyBool{static.Not(res)}
	}
	return TyBool{res}
}

// textCompare checks '==', '!=', '<', '<=', '>' and '>=' on two texts:
// both are borrowed in place (placeArg). '==' is the lengths and the
// bytes, where they are tracked (valueeq.go); of the order only whether
// it is 0 is known.
func (fs *fstate) textCompare(e *syntax.BinE, lt, rt Ty) Ty {
	if hasErr(lt) || hasErr(rt) {
		return TyBool{fs.fresh("", static.SBool)}
	}
	if !isText(rt) {
		err := diag.Errorf(e.R.Info().Pos, "cannot compare %s with %s", shape(lt), shape(rt))
		if _, isStr := rt.(TyStr); isStr {
			err.Note("a str is lent to a '&text' parameter: write %s", strEq(e))
		}
		throw(err)
	}
	switch e.Op {
	case "==", "!=":
		e.StructEq = true
		w := fs.codeWalk()
		res := w.eq(lt, rt, nil, srcText(e.L))
		if w.miss != "" {
			res = static.And(res, fs.fresh("("+srcText(e)+")", static.SBool))
		}
		if e.Op == "!=" {
			return TyBool{static.Not(res)}
		}
		return TyBool{res}
	}
	e.StructOrd = true
	return TyBool{cmpOp(e.Op, fs.codeWalk().order(lt, rt, nil, srcText(e.L)))}
}

// structOrder checks '<', '<=', '>' and '>=' on two records of one type
// whose fields all have an order: compared field by field, as
// tl_cmp_rec_* does (valueeq.go).
func (fs *fstate) structOrder(e *syntax.BinE, lt, rt Ty) Ty {
	if hasErr(lt) || hasErr(rt) {
		return TyBool{fs.fresh("", static.SBool)}
	}
	same := false
	switch a := lt.(type) {
	case TyRec:
		b, ok := rt.(TyRec)
		same = ok && b.Name == a.Name
	case TyTup:
		same = sameTupShape(a, rt)
	}
	if !same {
		errf(e.R.Info().Pos, "cannot compare %s with %s", shape(lt), shape(rt))
	}
	fs.needStruct(lt, "Ord", e.Pos, "'"+e.Op+"'")
	e.StructOrd = true
	w := fs.codeWalk()
	o := w.order(lt, rt, nil, srcText(e.L))
	if w.miss != "" && fs.erasedCmp() {
		throwIf(true, w.err(e))
	}
	return TyBool{cmpOp(e.Op, o)}
}

// sameTupShape reports whether rt is a tuple of the same type as a, so
// that '==' or '<' may compare them part by part.
func sameTupShape(a TyTup, rt Ty) bool {
	b, ok := rt.(TyTup)
	if !ok {
		return false
	}
	x, okA := typeArg(a)
	y, okB := typeArg(b)
	return okA && okB && syntax.TypeString(x) == syntax.TypeString(y)
}
