package check

import (
	"fmt"
	"math"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Floats (C doubles) have static values of sort SFloat (static/float.go
// has the model: IEEE comparisons, NaN and infinities, and rounding as an
// uninterpreted function with true facts only). A float value's TyFloat
// carries its term; Idx nil means "some float" (an array element read,
// fresh at each use; fields and payloads are slots, floatslot.go), and
// fs.fval gives it a variable when it is needed.
// Nothing about floats needs proving: IEEE arithmetic has no undefined
// behaviour (x / 0.0 is an infinity or NaN), and to_int is a total C
// helper. Ints and floats never mix implicitly.

var floatBuiltins = map[string]bool{
	"to_float": true, "to_int": true, "sqrt": true, "floor": true, "ceil": true, "fabs": true,
	"pow": true, "exp": true, "log": true, "sin": true, "cos": true, "tan": true, "atan2": true,
	"round": true, "pi": true, "parse_float": true, "float_to_text": true,
	"is_nan": true, "is_finite": true,
	"inf": true, "nan": true, "inf_f32": true, "nan_f32": true,
	"to_f32": true, "parse_f32": true, "f32_to_text": true,
	"float_bits": true, "float_from_bits": true, "f32_bits": true, "f32_from_bits": true,
}

// mathArity is the argument count of the float -> float math built-ins
// (every argument a double or an f32, all of the same width).
var mathArity = map[string]int{
	"sqrt": 1, "floor": 1, "ceil": 1, "fabs": 1, "exp": 1, "log": 1, "sin": 1, "cos": 1,
	"tan": 1, "round": 1, "pow": 2, "atan2": 2,
}

// floatConst is the value of a built-in that names one float: pi() (the
// double nearest pi, as C reads the literal), inf() and nan() and their
// f32 forms. They are constants in code and in contracts alike; the
// model has one NaN and both infinities (static/float.go), so inf() is
// exactly +infinity and nan() is the NaN.
func floatConst(name string) (static.Term, bool) {
	switch name {
	case "pi":
		return static.Float(math.Pi, "pi()"), true
	case "inf":
		return static.Float(math.Inf(1), "inf()"), true
	case "nan":
		return static.Float(math.NaN(), "nan()"), true
	case "inf_f32":
		return static.F32(float32(math.Inf(1)), "inf_f32()"), true
	case "nan_f32":
		return static.F32(float32(math.NaN()), "nan_f32()"), true
	}
	return nil, false
}

func init() {
	for n := range floatBuiltins {
		builtins[n] = true
	}
}

// floatName is the type name of a float of the width.
func floatName(w32 bool) string {
	if w32 {
		return "f32"
	}
	return "float"
}

// floatSort is the static sort of a float of the width.
func floatSort(w32 bool) static.Sort {
	if w32 {
		return static.SF32
	}
	return static.SFloat
}

// floatElem is the array element of a float of the width.
func floatElem(w32 bool) Elem {
	if w32 {
		return Elem{Kind: syntax.RF32}
	}
	return Elem{Kind: syntax.RFloat}
}

// floatRT is the runtime type of a float of the width.
func floatRT(w32 bool) *syntax.RType {
	if w32 {
		return &syntax.RType{Kind: syntax.RF32}
	}
	return &syntax.RType{Kind: syntax.RFloat}
}

// floatStatic is the error for a float where a static int or bool is needed.
func floatStatic(pos diag.Pos, what string) *diag.Error {
	return diag.Errorf(pos, "%s: a float cannot be an index, a length or a measure", what).
		Note("floats appear in requires, ensures, invariants and asserts as values: compare them (x >= 0.0), or convert with to_int(x)")
}

// fval is the static value of a float (a fresh variable when it has none).
func (fs *fstate) fval(t Ty, display string) static.Term {
	f, _ := t.(TyFloat)
	if f.Idx != nil {
		return f.Idx
	}
	return fs.fresh(display, floatSort(f.W32))
}

// someFloat is a float of the width about which nothing is known.
func (fs *fstate) someFloat(display string, w32 bool) TyFloat {
	return TyFloat{fs.fresh(display, floatSort(w32)), w32}
}

// anyFloat checks that t (the type of e) is a float of either width and
// gives its value and width.
func (fs *fstate) anyFloat(e syntax.Expr, t Ty) (static.Term, bool) {
	if f, ok := t.(TyFloat); ok {
		return fs.fval(t, srcText(e)), f.W32
	}
	return fs.wantFloat(e, t, false), false
}

// wantFloat checks that t (the type of e) is a float of the width and
// gives its value.
func (fs *fstate) wantFloat(e syntax.Expr, t Ty, w32 bool) static.Term {
	switch t := t.(type) {
	case TyFloat:
		if t.W32 != w32 {
			throw(mixWidths(e.Info().Pos, "expected "+floatName(w32)+", found "+floatName(t.W32), e, w32))
		}
		return fs.fval(t, srcText(e))
	case TyErr:
		return fs.poisonVar(floatSort(w32))
	case TyInt:
		conv := "to_float"
		if w32 {
			conv = "to_f32"
		}
		throw(diag.Errorf(e.Info().Pos, "expected %s, found int", floatName(w32)).
			Note("ints and floats do not mix implicitly: convert with %s(%s)", conv, srcText(e)))
	}
	errf(e.Info().Pos, "expected %s, found %s", floatName(w32), shape(t))
	return nil
}

// mixWidths is the error for a float of one width where the other is
// expected: e is the operand to convert to width w32.
func mixWidths(pos diag.Pos, msg string, e syntax.Expr, w32 bool) *diag.Error {
	ex := diag.Errorf(pos, "%s: f32 and float do not mix implicitly", msg)
	if lit, ok := e.(*syntax.FloatE); ok && w32 && !lit.F32 && lit.Const == "" {
		return ex.Note("write the literal as an f32: %sf32", lit.Text)
	}
	if w32 {
		return ex.Note("convert with to_f32(%s) (rounds to the nearest f32)", srcText(e))
	}
	return ex.Note("convert with to_float(%s) (exact)", srcText(e))
}

// floatBuiltin checks to_float, to_f32, to_int, the math built-ins,
// is_nan and is_finite. Those with a static meaning (static.FloatCalls)
// give terms, and are allowed in erased code; the others give fresh
// values.
func (fs *fstate) floatBuiltin(e *syntax.CallE) Ty {
	if c, ok := floatConst(e.Name); ok {
		fs.arity(e, 0)
		return TyFloat{c, c.Sort() == static.SF32}
	}
	if !static.FloatCalls[e.Name] {
		fs.noGhost(e)
	}
	if n, ok := mathArity[e.Name]; ok {
		fs.arity(e, n)
		// The first argument gives the width; the others must have it.
		x, w32 := fs.anyFloat(e.Args[0], fs.infer(e.Args[0]))
		args := []static.Term{x}
		for _, a := range e.Args[1:] {
			args = append(args, fs.wantFloat(a, fs.infer(a), w32))
		}
		switch e.Name {
		case "sqrt", "floor", "ceil", "fabs", "round":
			return TyFloat{static.FCall(e.Name, x), w32}
		}
		// libm's pow, exp, log, sin, ... are not correctly rounded: some
		// float, in a known range for sin, cos and atan2.
		r := fs.someFloat(srcText(e), w32)
		if p := static.LibmRange(e.Name, r.Idx, args); p != nil {
			fs.assume(p)
		}
		return r
	}
	fs.arity(e, 1)
	switch e.Name {
	case "parse_float":
		// Borrows the text. Strict: the whole text must be a number.
		fs.textRef(e.Args[0], e.Name)
		return fs.someValue("maybe_float")
	case "parse_f32":
		fs.textRef(e.Args[0], e.Name)
		return fs.someValue("maybe_f32")
	}
	arg := e.Args[0]
	t := fs.infer(arg)
	switch e.Name {
	case "float_bits", "f32_bits", "float_from_bits", "f32_from_bits":
		return fs.floatBits(e, arg, t)
	case "to_float":
		if f, ok := t.(TyFloat); ok {
			if !f.W32 {
				errf(arg.Info().Pos, "to_float takes an int or an f32, and this is already a float")
			}
			return TyFloat{Idx: static.FCall("to_float", fs.fval(t, srcText(arg)))} // exact
		}
		if u, ok := t.(TyU64); ok { // a u64 (u64.go): rounded to the nearest double, exact up to 2^53
			return TyFloat{Idx: static.FCall("to_float", u.Idx)}
		}
		if w, ok := t.(TyI128); ok { // likewise
			return TyFloat{Idx: static.FCall("to_float", w.Idx)}
		}
		return TyFloat{Idx: static.FCall("to_float", fs.wantInt(arg, t))}
	case "to_f32":
		if f, ok := t.(TyFloat); ok {
			if f.W32 {
				errf(arg.Info().Pos, "to_f32 takes an int or a float, and this is already an f32")
			}
			return TyFloat{static.FCall("to_f32", fs.fval(t, srcText(arg))), true}
		}
		if u, ok := t.(TyU64); ok { // rounded to the nearest f32, exact up to 2^24
			return TyFloat{static.FCall("to_f32", u.Idx), true}
		}
		if w, ok := t.(TyI128); ok {
			return TyFloat{static.FCall("to_f32", w.Idx), true}
		}
		return TyFloat{static.FCall("to_f32", fs.wantInt(arg, t)), true}
	case "float_to_text", "f32_to_text":
		fs.wantFloat(arg, t, e.Name == "f32_to_text")
		r := fs.newText(nil, nil)
		fs.assume(static.Bin(">=", r.Len, static.Int(1)))
		return r
	case "to_int":
		if u, ok := t.(TyU64); ok {
			return fs.u64ToInt(arg, u) // u64.go
		}
		if w, ok := t.(TyI128); ok {
			return TyInt{Idx: fs.i128Narrow(arg, w, false)} // i128.go
		}
		// Truncates toward zero and saturates (NaN gives 0): exact.
		x, _ := fs.anyFloat(arg, t)
		return TyInt{Idx: static.FCall("to_int", x)}
	case "is_nan", "is_finite":
		x, _ := fs.anyFloat(arg, t)
		return TyBool{static.FCall(e.Name, x)}
	}
	fs.wantFloat(arg, t, false)
	return fs.someFloat(srcText(e), false)
}

// floatBits checks the conversions between a float and the bits that
// store it. The model has one zero and one NaN, which have several bit
// patterns, so a static term for float_bits would make equal floats have
// equal bits: its result is a fresh value v of which its range is known,
// and that float_from_bits(v) is the float again. That way round is a
// function in the model too (static.FloatFromBits), so contracts may
// name it: a float read from the bytes another one was written to is
// equal to it, or both are NaN.
func (fs *fstate) floatBits(e *syntax.CallE, arg syntax.Expr, t Ty) Ty {
	w32 := strings.HasPrefix(e.Name, "f32")
	switch e.Name {
	case "float_bits", "f32_bits":
		fs.noGhost(e)
		x := fs.wantFloat(arg, t, w32)
		v := fs.fresh(e.Name+"(...)", static.SInt)
		fs.assume(static.Eq(static.FloatFromBits(v, w32), x))
		if !w32 {
			fs.assume(u64Range(v))
			return TyU64{v}
		}
		fs.assume(fixedRange("u32", v))
		return TyInt{Idx: v, Fixed: "u32"}
	}
	var b static.Term
	if w32 {
		b = fs.wantInt(arg, t)
		fs.prove(fixedRange("u32", b), arg.Info().Pos, fmt.Sprintf("%s may not fit in u32 (%s)", srcText(arg), rangeText("u32")),
			"f32_from_bits takes the 32 bits of an f32: test the range first, or use wrap_u32(x)")
	} else {
		b = fs.wantU64(arg, t)
	}
	x := static.FloatFromBits(b, w32)
	if fs.erased > 0 || fs.ghost {
		return TyFloat{x, w32}
	}
	r := fs.someFloat(srcText(e), w32) // a variable: the solver knows it is a float of the width
	fs.assume(static.Eq(r.Idx, x))
	return r
}

// floatBinary checks a binary operator with a float operand.
func (fs *fstate) floatBinary(e *syntax.BinE, lt, rt Ty) Ty {
	lf, lok := lt.(TyFloat)
	rf, rok := rt.(TyFloat)
	w32 := lf.W32 && lok || rf.W32 && rok
	if hasErr(lt) || hasErr(rt) {
		switch e.Op {
		case "<", "<=", ">", ">=", "==", "!=":
			return TyBool{fs.fresh("", static.SBool)}
		}
		return fs.someFloat("", w32)
	}
	if !lok || !rok {
		other, intSide, f := rt, e.R, lf
		if !lok {
			other, intSide, f = lt, e.L, rf
		}
		if _, ok := other.(TyInt); !ok {
			errf(e.Pos, "'%s' on %s and %s: both sides must be floats", e.Op, floatName(f.W32), shape(other))
		}
		conv := "to_float"
		if f.W32 {
			conv = "to_f32"
		}
		throw(diag.Errorf(e.Pos, "'%s' on %s and int: ints and floats do not mix implicitly", e.Op, floatName(f.W32)).
			Note("convert the int with %s(%s), or the float with to_int(x) (truncates toward zero)", conv, srcText(intSide)))
	}
	if lf.W32 != rf.W32 {
		// Convert the double side to f32 when it is a literal, else the
		// f32 side to float (exact).
		side, to32 := e.L, false
		if lf.W32 {
			side = e.R
		}
		if lit, ok := side.(*syntax.FloatE); ok && !lit.F32 && lit.Const == "" {
			to32 = true
		} else if lf.W32 {
			side = e.L
		} else {
			side = e.R
		}
		throw(mixWidths(e.Pos, "'"+e.Op+"' on "+floatName(lf.W32)+" and "+floatName(rf.W32), side, to32))
	}
	switch e.Op {
	case "&", "|", "^", "<<", ">>":
		throw(diag.Errorf(e.Pos, "'%s' works on ints only, not floats", e.Op).
			Note("convert first with to_int(x)"))
	case "%":
		throw(diag.Errorf(e.Pos, "'%%' works on ints only, not floats").
			Note("for a float remainder write x - y * floor(x / y)"))
	}
	l, r := fs.fval(lt, srcText(e.L)), fs.fval(rt, srcText(e.R))
	switch e.Op {
	case "+", "-", "*":
		return TyFloat{static.FBin(e.Op, l, r, nil), w32}
	case "/":
		// A quotient by a zero is an infinity whose sign depends on the
		// sign of the zero, which the model does not keep: a fresh bool,
		// unless the zero is written here.
		if neg, ok := zeroLit(e.R); ok {
			return TyFloat{static.FBin("/", l, r, static.LitZeroDiv(l, neg)), w32}
		}
		return TyFloat{static.FBin("/", l, r, fs.fresh("", static.SBool)), w32}
	case "<", "<=", ">", ">=", "==", "!=":
		return TyBool{static.FBin(e.Op, l, r, nil)}
	}
	errf(e.Pos, "'%s' does not take floats", e.Op)
	return nil
}

// zeroLit reports whether e is written as a zero, 0.0 or -0.0, and
// whether it is the negative one.
func zeroLit(e syntax.Expr) (neg, ok bool) {
	switch e := e.(type) {
	case *syntax.FloatE:
		return math.Signbit(e.Val), e.Val == 0 // a constant may be -0.0
	case *syntax.UnE:
		if e.Op == "-" {
			neg, ok = zeroLit(e.X)
			return !neg, ok
		}
	}
	return false, false
}

// convFloat converts a binary operator over floats in a static
// expression (l, r already converted, at least one of a float sort).
func convFloat(e *syntax.BinE, l, r static.Term) static.Term {
	lf, rf := static.IsFloatSort(l.Sort()), static.IsFloatSort(r.Sort())
	if !lf || !rf {
		other, side, f := r, e.R, l
		if !lf {
			other, side, f = l, e.L, r
		}
		ex := diag.Errorf(e.Pos, "'%s' on %s and %s: ints and floats do not mix implicitly", e.Op, f.Sort(), other.Sort())
		if lit, ok := side.(*syntax.IntE); ok && lit.Const == "" {
			if f.Sort() == static.SF32 {
				ex.Note("write the literal as an f32: %df32", lit.Val)
			} else {
				ex.Note("write the literal as a float: %d.0", lit.Val)
			}
		} else {
			ex.Note("convert the int with to_float(%s) or to_f32(%s), or the float with to_int(x)", srcText(side), srcText(side))
		}
		throw(ex)
	}
	if l.Sort() != r.Sort() {
		side, to32 := e.L, false
		if l.Sort() == static.SF32 {
			side = e.R
		}
		if lit, ok := side.(*syntax.FloatE); ok && !lit.F32 && lit.Const == "" {
			to32 = true
		} else if l.Sort() == static.SF32 {
			side = e.L
		} else {
			side = e.R
		}
		throw(mixWidths(e.Pos, "'"+e.Op+"' on "+l.Sort().String()+" and "+r.Sort().String(), side, to32))
	}
	switch e.Op {
	case "+", "-", "*", "<", "<=", ">", ">=", "==", "!=":
		return static.FBin(e.Op, l, r, nil)
	case "/":
		if neg, ok := zeroLit(e.R); ok {
			return static.FBin("/", l, r, static.LitZeroDiv(l, neg))
		}
		return static.FBin("/", l, r, static.FloatDivZero(l, r))
	case "%":
		throw(diag.Errorf(e.Pos, "'%%' works on ints only, not floats").
			Note("for a float remainder write x - y * floor(x / y)"))
	}
	errf(e.Pos, "'%s' works on ints only, not floats", e.Op)
	return nil
}

// convFloatCall converts a float function with a static meaning.
func convFloatCall(e *syntax.CallE, look lookupFn, implicit implicitFn) static.Term {
	if c, ok := floatConst(e.Name); ok {
		if len(e.Args) != 0 {
			errf(e.Pos, "'%s' takes no arguments, got %d", e.Name, len(e.Args))
		}
		return c
	}
	if len(e.Args) != 1 {
		errf(e.Pos, "'%s' takes 1 argument, got %d", e.Name, len(e.Args))
	}
	x := conv(e.Args[0], look, implicit)
	if e.Name == "to_int" && x.Sort() == static.SInt {
		return x // to_int of a u64 or an i128: the same number
	}
	switch e.Name {
	case "float_from_bits", "f32_from_bits":
		wantSort(e.Args[0], x, static.SInt)
		return static.FloatFromBits(x, e.Name == "f32_from_bits")
	case "to_float":
		if x.Sort() != static.SF32 {
			wantSort(e.Args[0], x, static.SInt)
		}
	case "to_f32":
		if x.Sort() != static.SFloat {
			wantSort(e.Args[0], x, static.SInt)
		}
	default:
		if !static.IsFloatSort(x.Sort()) {
			wantSort(e.Args[0], x, static.SFloat)
		}
	}
	return static.FCall(e.Name, x)
}

// isFloatConst reports whether name is a built-in float constant (pi, inf, nan, ...).
func isFloatConst(name string) bool {
	_, ok := floatConst(name)
	return ok
}
