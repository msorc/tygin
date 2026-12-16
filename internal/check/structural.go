package check

import (
	"fmt"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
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
	case *syntax.TUnit:
		return false, what("unit")
	case *syntax.TArr:
		if b == "Ord" {
			return false, what("an array")
		}
		return c.fieldSat(t.Elem, b, seen)
	case *syntax.TFn:
		return false, what("a function value")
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
	var name string
	switch t := t.(type) {
	case TyRec:
		name = t.Name
	case TyEnum:
		name = t.Name
	default:
		return
	}
	ok, why := fs.c.satisfies(&syntax.TNamed{Name: name}, b)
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
			throw(fs.c.archLinear(diag.Errorf(e.Info().Pos, "this temporary %s would be leaked; bind it with 'let' first", shape(t)), t))
		}
	}
	return t
}

// structEq checks '==' and '!=' on two records or enums with payloads.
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
	}
	if !same {
		errf(e.R.Info().Pos, "cannot compare %s with %s", shape(lt), shape(rt))
	}
	fs.needStruct(lt, "Eq", e.Pos, "'"+e.Op+"'")
	e.StructEq = true
	if a, ok := lt.(TyRec); ok && fs.c.isCStruct(a.Name) {
		res := fs.fieldsEq(a, rt.(TyRec), srcText(e.L), srcText(e.R))
		if e.Op == "!=" {
			return TyBool{static.Not(res)}
		}
		return TyBool{res}
	}
	res := fs.fresh("("+srcText(e)+")", static.SBool)
	if a, ok := lt.(TyEnum); ok {
		if def := fs.c.enums.at(a.Name); def.Tagged {
			// equal values have equal tags
			fs.assume(static.Implies(res, static.Eq(a.Idx[0], rt.(TyEnum).Idx[0])))
		}
	}
	if e.Op == "!=" {
		return TyBool{static.Not(res)}
	}
	return TyBool{res}
}

// fieldsEq is the value of 'a == b' on two extern structs: every pair of
// fields is equal, floats as IEEE compares them (0.0 == -0.0, and a NaN
// equals nothing), which is what the generated C does.
func (fs *fstate) fieldsEq(a, b TyRec, an, bn string) static.Term {
	def := fs.c.recs.at(a.Name)
	var conj []static.Term
	for _, fd := range def.Fields {
		fa, fb := an+"."+fd.Name, bn+"."+fd.Name
		x := fs.fieldTy(def.Params, a.Idx, fd, fa)
		y := fs.fieldTy(def.Params, b.Idx, fd, fb)
		switch x := x.(type) {
		case TyInt:
			conj = append(conj, static.Eq(x.Idx, y.(TyInt).Idx))
		case TyU64:
			conj = append(conj, static.Eq(x.Idx, y.(TyU64).Idx))
		case TyI128:
			conj = append(conj, static.Eq(x.Idx, y.(TyI128).Idx))
		case TyBool:
			conj = append(conj, static.Eq(x.Idx, y.(TyBool).Idx))
		case TyFloat:
			conj = append(conj, static.FBin("==", fs.fval(x, fa), fs.fval(y, fb), nil))
		case TyRec:
			conj = append(conj, fs.fieldsEq(x, y.(TyRec), fa, fb))
		default:
			conj = append(conj, fs.fresh("("+fa+" == "+fb+")", static.SBool))
		}
	}
	return static.And(conj...)
}

// textCompare checks '==', '!=', '<', '<=', '>' and '>=' on two texts:
// both are borrowed in place (placeArg), and the result is a bool the
// checker knows little about (equal texts have equal lengths).
func (fs *fstate) textCompare(e *syntax.BinE, lt, rt Ty) Ty {
	if hasErr(lt) || hasErr(rt) {
		return TyBool{fs.fresh("", static.SBool)}
	}
	if !isText(rt) {
		errf(e.R.Info().Pos, "cannot compare %s with %s", shape(lt), shape(rt))
	}
	res := fs.fresh("("+srcText(e)+")", static.SBool)
	a, b := lt.(TyArr), rt.(TyArr)
	switch e.Op {
	case "==", "!=":
		e.StructEq = true
		fs.assume(static.Implies(res, static.Eq(a.Len, b.Len)))
		if e.Op == "!=" {
			return TyBool{static.Not(res)}
		}
		return TyBool{res}
	}
	e.StructOrd = true
	return TyBool{res}
}

// structOrder checks '<', '<=', '>' and '>=' on two records of one type
// whose fields all have an order: compared field by field.
func (fs *fstate) structOrder(e *syntax.BinE, lt, rt Ty) Ty {
	if hasErr(lt) || hasErr(rt) {
		return TyBool{fs.fresh("", static.SBool)}
	}
	a := lt.(TyRec)
	if b, ok := rt.(TyRec); !ok || b.Name != a.Name {
		errf(e.R.Info().Pos, "cannot compare %s with %s", shape(lt), shape(rt))
	}
	fs.needStruct(lt, "Ord", e.Pos, "'"+e.Op+"'")
	e.StructOrd = true
	return TyBool{fs.fresh("("+srcText(e)+")", static.SBool)}
}
