// Package check implements Tygin's type checker: integer-indexed
// dependent types discharged by SMT, linear arrays, lemmas, and
// termination metrics.
package check

import (
	"fmt"
	"strings"

	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Ty is an internal (elaborated) type.
type Ty interface{ isTy() }

type TyInt struct{ Idx static.Term }  // an int equal to Idx
type TyBool struct{ Idx static.Term } // a bool equal to Idx
type TyUnit struct{}
type TyStr struct{}
type TyArr struct { // a heap array of Len elements; linear unless borrowed
	Elem syntax.RKind // RInt or RBool
	Len  static.Term
}

// TyRec is a value of a user record type; always linear unless borrowed.
type TyRec struct {
	Name string
	Idx  []static.Term
}

// TyTup is a tuple of results.
type TyTup struct{ Elems []Ty }

func (TyRec) isTy() {}
func (TyTup) isTy() {}

func isLinear(t Ty) bool {
	switch t := t.(type) {
	case TyArr, TyRec:
		return true
	case TyTup:
		for _, e := range t.Elems {
			if isLinear(e) {
				return true
			}
		}
	}
	return false
}

func (TyInt) isTy()  {}
func (TyBool) isTy() {}
func (TyUnit) isTy() {}
func (TyStr) isTy()  {}
func (TyArr) isTy()  {}

func elemName(k syntax.RKind) string {
	if k == syntax.RBool {
		return "bool"
	}
	return "int"
}

func tyString(t Ty) string {
	switch t := t.(type) {
	case TyInt:
		return fmt.Sprintf("int(%s)", t.Idx)
	case TyBool:
		return fmt.Sprintf("bool(%s)", t.Idx)
	case TyUnit:
		return "unit"
	case TyStr:
		return "str"
	case TyArr:
		return fmt.Sprintf("arr(%s, %s)", elemName(t.Elem), t.Len)
	case TyRec:
		if len(t.Idx) == 0 {
			return t.Name
		}
		parts := make([]string, len(t.Idx))
		for i, x := range t.Idx {
			parts[i] = x.String()
		}
		return t.Name + "(" + strings.Join(parts, ", ") + ")"
	case TyTup:
		parts := make([]string, len(t.Elems))
		for i, x := range t.Elems {
			parts[i] = tyString(x)
		}
		return "(" + strings.Join(parts, ", ") + ")"
	}
	return "?"
}

// shape names the type without indices, for mismatch messages.
func shape(t Ty) string {
	switch t := t.(type) {
	case TyInt:
		return "int"
	case TyBool:
		return "bool"
	case TyArr:
		return "arr(" + elemName(t.Elem) + ", _)"
	case TyRec:
		return t.Name
	case TyTup:
		parts := make([]string, len(t.Elems))
		for i, x := range t.Elems {
			parts[i] = shape(x)
		}
		return "(" + strings.Join(parts, ", ") + ")"
	}
	return tyString(t)
}

func rtOf(t Ty) *syntax.RType {
	switch t := t.(type) {
	case TyInt:
		return &syntax.RType{Kind: syntax.RInt}
	case TyBool:
		return &syntax.RType{Kind: syntax.RBool}
	case TyUnit:
		return &syntax.RType{Kind: syntax.RUnit}
	case TyStr:
		return &syntax.RType{Kind: syntax.RStr}
	case TyArr:
		return &syntax.RType{Kind: syntax.RArr, Elem: &syntax.RType{Kind: t.Elem}}
	case TyRec:
		return &syntax.RType{Kind: syntax.RRec, Name: t.Name}
	case TyTup:
		r := &syntax.RType{Kind: syntax.RTup}
		for _, e := range t.Elems {
			r.Elems = append(r.Elems, rtOf(e))
		}
		return r
	}
	return &syntax.RType{}
}

func substTy(t Ty, m map[string]static.Term) Ty {
	switch t := t.(type) {
	case TyInt:
		return TyInt{static.Subst(t.Idx, m)}
	case TyBool:
		return TyBool{static.Subst(t.Idx, m)}
	case TyArr:
		return TyArr{t.Elem, static.Subst(t.Len, m)}
	case TyRec:
		idx := make([]static.Term, len(t.Idx))
		for i, x := range t.Idx {
			idx[i] = static.Subst(x, m)
		}
		return TyRec{t.Name, idx}
	case TyTup:
		es := make([]Ty, len(t.Elems))
		for i, x := range t.Elems {
			es[i] = substTy(x, m)
		}
		return TyTup{es}
	}
	return t
}

// RecDef is an elaborated record type. Field indices and invariants
// are terms over Params.
type RecDef struct {
	Decl   *syntax.TypeDecl
	Params []*static.Var
	Inv    []static.Term
	Fields []FieldDef
}

type FieldDef struct {
	Name string
	Kind syntax.RKind // RInt, RBool or RStr
	Idx  static.Term  // nil: unconstrained
	Nat  bool
}

func (r *RecDef) inst(idx []static.Term) map[string]static.Term {
	m := map[string]static.Term{}
	for i, v := range r.Params {
		m[v.ID] = idx[i]
	}
	return m
}

func (r *RecDef) field(name string) (FieldDef, bool) {
	for _, f := range r.Fields {
		if f.Name == name {
			return f, true
		}
	}
	return FieldDef{}, false
}

// TruncDiv models C's truncating division in SMT (whose div is Euclidean).
func TruncDiv(a, b static.Term) static.Term {
	return static.Ite(static.Bin(">=", a, static.Int(0)),
		static.Bin("div", a, b),
		static.Neg(static.Bin("div", static.Neg(a), b)))
}

// TruncMod is C's % : a - b*trunc(a/b).
func TruncMod(a, b static.Term) static.Term {
	return static.Bin("-", a, static.Bin("*", b, TruncDiv(a, b)))
}

// ParamSig is an elaborated parameter.
type ParamSig struct {
	Name   string
	Ty     Ty
	Borrow bool
}

// Sig is an elaborated function signature. All static terms are over
// Statics (universal) and, for RetTy/Ens, RetVars (existential).
type Sig struct {
	Decl    *syntax.FnDecl
	Index   int
	Statics []*static.Var
	Names   map[string]*static.Var // user-visible static names (for f[n = e] and assertions)
	Hyps    []static.Term
	Params  []ParamSig
	RetTy   Ty
	RetVars []*static.Var
	Ens     []static.Term
	Dec     static.Term
}
