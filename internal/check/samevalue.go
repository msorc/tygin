package check

import (
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// same_value(a, b), in proofs only: a and b are the same value. It is '=='
// except on floats, where '==' is IEEE's and false for NaN, so that 'r ==
// a[i]' does not say that r is what a[i] holds. Contracts of code that
// moves values (std/vec, std/map, std/hashmap) are about that. The model
// has one NaN and one zero, so any two NaNs are the same value, and 0.0
// and -0.0 are.

func init() {
	builtins["same_value"] = true
	pureBuiltins["same_value"] = true
}

// convSameValue converts same_value(a, b) in a static expression. In an
// instance of a generic whose values have no static meaning it is dropped
// like '==' (opaque.go): converting the arguments fails as opaque.
func convSameValue(e *syntax.CallE, look lookupFn, implicit implicitFn) static.Term {
	if len(e.Args) != 2 {
		errf(e.Pos, "'same_value' takes 2 arguments, got %d", len(e.Args))
	}
	if t, ok := convSameWhole(e, look); ok {
		return t // two whole records or enums (valueeq.go)
	}
	if t := sameRow(e, e.Args[0], e.Args[1], e.Known, look, implicit); t != nil {
		return t // two rows (rows.go)
	}
	x, y := convWhole(e.Args[0], look, implicit), convWhole(e.Args[1], look, implicit)
	x, y = coerceTo(x, y.Sort(), look), coerceTo(y, x.Sort(), look) // boolint.go
	if x.Sort() != y.Sort() {
		errf(e.Pos, "same_value compares two values of one type, not %s with %s", x.Sort(), y.Sort())
	}
	if t, ok := sameElems(e, x, y, look); ok {
		return t
	}
	return static.Eq(x, y)
}

// sameElems is same_value of two elements that are records with texts
// or arrays: the walk that compares two records (valueeq.go), so that a text
// or an array counts up to its length wherever the two values stand. The
// solver's equality would compare what lies past it too.
func sameElems(e *syntax.CallE, x, y static.Term, look lookupFn) (static.Term, bool) {
	k, _ := look(checkerKey)
	if k.c == nil || !x.Sort().IsStruct() || k.c.oneTerm(x.Sort()) {
		return nil, false
	}
	w := k.c.newWalk(true)
	t := w.eq(structValue(x), structValue(y), nil, describeOld(e.Args[0]))
	if w.drops(e.Known) {
		throwIf(true, w.err(e))
	}
	return t, true
}

// oneTerm reports whether two values of the struct sort s are the same just
// when their terms are: a tuple, an extern struct, a record of scalars. A
// term says nothing of a str, and too much of a text.
func (c *checker) oneTerm(s static.Sort) bool {
	def, ok := c.recs.get(s.StructName())
	return !ok || def == nil || def.Decl.CStruct || c.partsKnown(def.Decl)
}

// nanNote adds to a failed goal the advice for a '==' that fails because
// of a NaN: the counterexample m holds one, and the goal compares floats.
func nanNote(err *diag.Error, goal static.Term, m map[string]string) {
	if !static.ComparesFloats(goal) {
		return
	}
	for _, v := range m {
		if static.HasNaN(v) {
			err.Note("NaN is not == to itself: exclude it with !is_nan(x), or write same_value(a, b), which is true of two NaNs")
			return
		}
	}
}
