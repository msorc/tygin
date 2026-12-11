package check

import (
	"fmt"
	"strconv"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Tuples in 'var's. A 'var' may hold a tuple: it gets a new value only
// as a whole ('t = (a, b);', 't = step(t);'), and one with a linear part
// is linear like a var array (used up, by 'let (a, b) = t;' or a call,
// before it is reassigned; leak-checked). A loop that reassigns it gives
// every part a fresh value at its head (havocTuple), so invariants state
// what is kept through the parts: 't.0' is the first part's value and
// 'len(t.1)' the second part's length (also of tuple parameters, in
// 'requires'). At run time 't.0' copies a copyable part and leaves the
// tuple alive; a linear part is owned by taking the tuple apart with
// 'let (a, b) = t;'.
//
// Borrowed tuples ('&(int, arr(int, n))') are not supported: a tuple is
// not a place, so nothing could read a part without moving it (there is
// no borrowed 'let (..)'); pass the parts as parameters of their own.

// tupSym is what a tuple names in static expressions: its parts.
func (c *checker) tupSym(t TyTup) sym {
	parts := make([]sym, len(t.Elems))
	for i, e := range t.Elems {
		switch e := e.(type) {
		case TyInt:
			parts[i] = sym{term: e.Idx}
		case TyBool:
			parts[i] = sym{term: e.Idx}
		case TyArr:
			parts[i] = sym{arrLen: e.Len, arrData: e.Data, opaque: e.Data == nil, rows: isRow(e.Elem)}
		case TyTup:
			parts[i] = c.tupSym(e)
		default:
			parts[i] = sym{other: tyString(e)}
		}
	}
	return sym{other: "a tuple", tup: parts}
}

// tupPart resolves a part path t.0, t.1.0, ... of a tuple variable.
// It reports false when e is not such a path.
func tupPart(e *syntax.FieldE, look lookupFn) (sym, bool) {
	var path []int
	var x syntax.Expr = e
	for {
		fe, ok := x.(*syntax.FieldE)
		if !ok {
			break
		}
		k, err := strconv.Atoi(fe.Field)
		if err != nil {
			return sym{}, false
		}
		path = append([]int{k}, path...)
		x = fe.X
	}
	v, ok := x.(*syntax.VarE)
	if !ok {
		return sym{}, false
	}
	s, ok := look(v.Name)
	if !ok || s.tup == nil {
		return sym{}, false
	}
	name := v.Name
	for _, k := range path {
		if s.tup == nil {
			errf(e.Pos, "'%s' is not a tuple, so it has no part %d", name, k)
		}
		if k >= len(s.tup) {
			errf(e.Pos, "the tuple '%s' has %d parts (%s.0 to %s.%d)", name, len(s.tup), name, name, len(s.tup)-1)
		}
		s = s.tup[k]
		name = fmt.Sprintf("%s.%d", name, k)
	}
	return s, true
}

// tupPartStatic converts t.0 in a static expression: an int or bool
// part's value.
func tupPartStatic(e *syntax.FieldE, look lookupFn) (static.Term, bool) {
	s, ok := tupPart(e, look)
	if !ok {
		return nil, false
	}
	switch {
	case s.term != nil:
		return s.term, true
	case s.arrLen != nil:
		noRows(s.rows, e.Pos, describe(e))
		if s.arrData != nil {
			return s.arrData, true // its contents, like an array variable
		}
		errf(e.Pos, "'%s' is an array; in a static expression write len(%s) for its length", describe(e), describe(e))
	case s.tup != nil:
		errf(e.Pos, "'%s' is a tuple; name one of its parts (%s.0, ...)", describe(e), describe(e))
	}
	errf(e.Pos, "'%s' (%s) cannot appear in a static expression", describe(e), s.other)
	return nil, false
}

// tupleRead checks t.0 (t.1.0, ...) on a tuple variable: in erased
// code a static value; at run time a copy of a copyable part, which
// leaves the tuple alive. A linear part cannot be read out (that would
// move it): the tuple is taken apart with 'let (a, b) = t;'. It reports
// false when e is not a part path of a tuple variable.
func (fs *fstate) tupleRead(e *syntax.FieldE) (Ty, bool) {
	var path []*syntax.FieldE
	var x syntax.Expr = e
	for {
		fe, ok := x.(*syntax.FieldE)
		if !ok {
			break
		}
		if _, err := strconv.Atoi(fe.Field); err != nil {
			return nil, false
		}
		path = append([]*syntax.FieldE{fe}, path...)
		x = fe.X
	}
	v, ok := x.(*syntax.VarE)
	if !ok {
		return nil, false
	}
	b := fs.lookupBinding(v.Name)
	if b == nil {
		return nil, false
	}
	if _, isTup := b.ty.(TyTup); !isTup {
		return nil, false
	}
	if fs.ghost || fs.erased > 0 {
		return fs.staticOnly(e, "a tuple part"), true
	}
	fs.use(v) // alive; a copy of a part does not move the tuple
	v.RT = rtOf(b.ty)
	t := b.ty
	for _, fe := range path {
		tt, ok := t.(TyTup)
		if !ok {
			errf(fe.Pos, "'%s' is not a tuple, so it has no part %s", describe(fe.X), fe.Field)
		}
		k, _ := strconv.Atoi(fe.Field)
		if k >= len(tt.Elems) {
			errf(fe.Pos, "'%s' has %d parts (%s.0 to %s.%d)", describe(fe.X), len(tt.Elems), describe(fe.X), describe(fe.X), len(tt.Elems)-1)
		}
		t = tt.Elems[k]
		fe.RT = rtOf(t)
	}
	if isLinear(t) {
		throw(diag.Errorf(e.Pos, "cannot move '%s' out of the tuple '%s': reading a part only copies it, and %s is linear", describe(e), v.Name, shape(t)).
			Note("take the tuple apart to own its parts: let (a, b) = %s;", v.Name))
	}
	return t, true
}

// havocTuple gives every part of a tuple fresh indices (a loop head):
// ints and bools any value, arrays any length >= 0 and contents, enums
// and records any indices with their invariants.
func (fs *fstate) havocTuple(name string, t TyTup) TyTup {
	es := make([]Ty, len(t.Elems))
	for i, e := range t.Elems {
		part := &binding{name: fmt.Sprintf("%s.%d", name, i), ty: e}
		if inner, ok := e.(TyTup); ok {
			es[i] = fs.havocTuple(part.name, inner)
			continue
		}
		fs.havoc(part, true)
		es[i] = part.ty
	}
	return TyTup{es}
}
