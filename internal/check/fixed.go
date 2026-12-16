package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Fixed-width integers (u8, u16, u32, i8, i16, i32) are ints with a
// range, like nat (syntax.TNat with Fixed set): a value's index is an
// ordinary int term, so arithmetic on them is mathematical and mixes
// freely with int. The type adds its range where a value is received
// (parameters, results, fields, array elements, messages) and proves
// it where a value is stored as one (arguments, results, fields,
// annotated lets and vars, array writes). Nothing wraps implicitly:
// wrap_u8(x) and the like reduce modulo 2^w on purpose, to_u8(x)
// proves that x fits.

// natRange is the range fact of a value x of type t: x >= 0 for nat.
func natRange(t *syntax.TNat, x static.Term) static.Term {
	return fixedRange(t.Fixed, x)
}

// fixedRange is the range fact of a value x of the fixed-width type
// name ("" is nat: x >= 0).
func fixedRange(name string, x static.Term) static.Term {
	lo, hi, _, ok := syntax.FixedRange(name)
	if !ok {
		return static.Bin(">=", x, static.Int(0))
	}
	return static.And(static.Bin(">=", x, static.Int(lo)), static.Bin("<=", x, static.Int(hi)))
}

// rangeText spells the range of a nat or fixed-width type for messages.
func rangeText(name string) string {
	switch name {
	case "u64":
		return u64RangeText
	case "i128":
		return i128RangeText
	}
	lo, hi, _, ok := syntax.FixedRange(name)
	if !ok {
		return ">= 0"
	}
	return fmt.Sprintf("%d..%d", lo, hi)
}

// rangePhrase is rangeText for a sentence: ">= 0" or "in 0..255".
func rangePhrase(name string) string {
	if name == "u64" || name == "i128" {
		return "in " + rangeText(name)
	}
	if _, _, _, ok := syntax.FixedRange(name); ok {
		return "in " + rangeText(name)
	}
	return rangeText(name)
}

// fixedElem reports the fixed-width type of an array element (or
// channel message) type, "" if it is not one.
func fixedElem(el Elem) string {
	if el.Kind == syntax.RInt {
		return el.Name
	}
	return ""
}

// fitsElem checks that a value of type vt can be stored as an element
// of type el (an array write, arr_new's value, a message): the same
// element type, or an int proved to be in a fixed-width element's
// range. It reports whether the shapes match.
func (fs *fstate) fitsElem(vt Ty, el Elem, val syntax.Expr, pos diag.Pos, what string) bool {
	if el == u64Elem { // u64.go: a u64, or a constant int >= 0
		_, ok := asU64(vt)
		return ok
	}
	if el == i128Elem { // an i128, or a constant int
		_, ok := asI128(vt)
		return ok
	}
	if w := fixedElem(el); w != "" {
		ti, ok := vt.(TyInt)
		if !ok {
			return false
		}
		fs.proveFit(fixedRange(w, ti.Idx), val, w, pos, fmt.Sprintf("%s may not fit in %s (%s)", what, w, rangeText(w)),
			fmt.Sprintf("convert it with to_%s(x) after a check, or reduce it on purpose with wrap_%s(x)", w, w))
		return true
	}
	if el.Kind == syntax.RTup {
		return fs.fitsTupElem(vt, el, pos, what) // tuparr.go
	}
	got, ok := elemOfTy(vt)
	return ok && got == el
}

// proveFit proves that the value val stored in the fixed-width type w
// fits (goal). In a checked or trusted fn a failed proof marks val
// (Node.RTFit) instead: the C code tests it. val is nil for a part of
// a tuple or a message, which is always proved.
func (fs *fstate) proveFit(goal static.Term, val syntax.Expr, w string, pos diag.Pos, msg string, notes ...string) {
	if val == nil {
		fs.prove(goal, pos, msg, notes...)
		return
	}
	var bad bool
	fs.proveCheck(goal, pos, msg, &bad, notes...)
	if bad {
		val.Info().RTFit = w
	}
}

var fixedBuiltins = map[string]bool{}

func init() {
	for _, n := range syntax.FixedTypes {
		fixedBuiltins["to_"+n] = true
		fixedBuiltins["wrap_"+n] = true
	}
	for n := range fixedBuiltins {
		builtins[n] = true
	}
}

// fixedBuiltin checks to_W(x) (x proved to fit; the value is x) and
// wrap_W(x) (x reduced modulo 2^bits into W's range). Both are pure, so
// erased code (asserts) and lemmas may use them too; there to_W(x) is
// just x, as in specs (conv), and nothing is proved.
func (fs *fstate) fixedBuiltin(e *syntax.CallE) Ty {
	fs.arity(e, 1)
	conv, w, _ := strings.Cut(e.Name, "_")
	arg := e.Args[0]
	x := fs.wantInt(arg, fs.infer(arg))
	if conv == "to" {
		if !fs.ghost && fs.erased == 0 {
			fs.proveCheck(fixedRange(w, x), arg.Info().Pos, fmt.Sprintf("%s may not fit in %s (%s)", srcText(arg), w, rangeText(w)), &e.RTConv,
				fmt.Sprintf("test the range first, or use wrap_%s(x) to reduce it modulo 2^%d", w, fixedBits(w)))
		}
		return TyInt{Idx: x, Fixed: w}
	}
	// wrap: x mod 2^bits, shifted into the range (static/bits.go): an
	// exact term, linear for the solver, and the same term a spec gets.
	return TyInt{Idx: static.Wrap(e.Name, x), Fixed: w}
}

// fixedStatic converts to_W(x) and wrap_W(x) in a static expression
// (conv): to_W(x) is x (a spec states facts, it does not check them),
// wrap_W(x) the exact reduction. ok is false for other names.
func fixedStatic(e *syntax.CallE, look lookupFn, implicit implicitFn) (static.Term, bool) {
	if !fixedBuiltins[e.Name] || len(e.Args) != 1 {
		return nil, false
	}
	if _, user := look(e.Name); user {
		return nil, false
	}
	x := conv(e.Args[0], look, implicit)
	wantSort(e.Args[0], x, static.SInt)
	if strings.HasPrefix(e.Name, "to_") {
		return x, true
	}
	return static.Wrap(e.Name, x), true
}

// fixedBits is the width of a fixed-width type in bits.
func fixedBits(w string) int {
	switch w {
	case "u8", "i8":
		return 8
	case "u16", "i16":
		return 16
	}
	return 32
}

// arrNewWidth is the fixed-width element type of an arr_new call: from
// 'arr_new[T = u8](n, v)', else from the expected type (a let or var
// annotated arr(u8, n), a parameter or a result). "" means the element
// type comes from the value, as usual.
func (fs *fstate) arrNewWidth(e *syntax.CallE) string {
	if len(e.StaticArgs) == 0 {
		w, _ := strings.CutPrefix(fs.want, "arr(")
		w, _ = strings.CutSuffix(w, ")")
		if syntax.IsFixed(w) || w == "u64" || w == "i128" {
			return w
		}
		return ""
	}
	sa := e.StaticArgs[0]
	if len(e.StaticArgs) > 1 || sa.Name != "T" {
		errf(e.Pos, "arr_new takes one type argument, T: arr_new[T = u8](n, 0)")
	}
	switch t := fs.c.explicitTypeArg(sa).(type) {
	case *syntax.TNat:
		if t.Fixed != "" {
			return t.Fixed
		}
	case *syntax.TInt:
		return ""
	case *syntax.TU64:
		return "u64"
	case *syntax.TI128:
		return "i128"
	}
	throw(diag.Errorf(sa.Pos, "arr_new[T = ...] names a fixed-width int type (u8, u16, u32, i8, i16, i32), u64, i128 or int").
		Note("other element types come from the value: arr_new(n, false), arr_new(n, Empty)"))
	return ""
}

// arrWant is the expected-type hint (fstate.want) for an array of a
// fixed-width element type, read by arr_new; "" for other arrays.
func arrWant(el Elem) string {
	if el == i128Elem {
		return "arr(i128)"
	}
	if el == u64Elem {
		return "arr(u64)"
	}
	if w := fixedElem(el); w != "" {
		return "arr(" + w + ")"
	}
	return ""
}
