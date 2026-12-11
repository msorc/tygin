package check

import (
	"math"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Floats (C doubles) have static values of sort SFloat (static/float.go
// has the model: IEEE comparisons, NaN and infinities, and rounding as an
// uninterpreted function with true facts only). A float value's TyFloat
// carries its term; Idx nil means "some float" (a field or payload read,
// fresh at each use), and fs.fval gives it a variable when it is needed.
// Nothing about floats needs proving: IEEE arithmetic has no undefined
// behaviour (x / 0.0 is an infinity or NaN), and to_int is a total C
// helper. Ints and floats never mix implicitly.

var floatBuiltins = map[string]bool{
	"to_float": true, "to_int": true, "sqrt": true, "floor": true, "ceil": true, "fabs": true,
	"pow": true, "exp": true, "log": true, "sin": true, "cos": true, "tan": true, "atan2": true,
	"round": true, "pi": true, "parse_float": true, "float_to_text": true,
	"is_nan": true, "is_finite": true,
}

// mathArity is the argument count of the float -> float math built-ins.
var mathArity = map[string]int{
	"sqrt": 1, "floor": 1, "ceil": 1, "fabs": 1, "exp": 1, "log": 1, "sin": 1, "cos": 1,
	"tan": 1, "round": 1, "pow": 2, "atan2": 2, "pi": 0,
}

func init() {
	for n := range floatBuiltins {
		builtins[n] = true
	}
}

// floatStatic is the error for a float where a static int or bool is needed.
func floatStatic(pos diag.Pos, what string) *diag.Error {
	return diag.Errorf(pos, "%s: a float cannot be an index, a length or a measure", what).
		Note("floats appear in requires, ensures, invariants and asserts as values: compare them (x >= 0.0), or convert with to_int(x)")
}

// fval is the static value of a float (a fresh variable when it has none).
func (fs *fstate) fval(t Ty, display string) static.Term {
	if f, ok := t.(TyFloat); ok && f.Idx != nil {
		return f.Idx
	}
	return fs.fresh(display, static.SFloat)
}

// someFloat is a float about which nothing is known.
func (fs *fstate) someFloat(display string) TyFloat {
	return TyFloat{fs.fresh(display, static.SFloat)}
}

// wantFloat checks that t (the type of e) is a float and gives its value.
func (fs *fstate) wantFloat(e syntax.Expr, t Ty) static.Term {
	switch t.(type) {
	case TyFloat:
		return fs.fval(t, srcText(e))
	case TyErr:
		return fs.poisonVar(static.SFloat)
	case TyInt:
		throw(diag.Errorf(e.Info().Pos, "expected float, found int").
			Note("ints and floats do not mix implicitly: convert with to_float(%s)", srcText(e)))
	}
	errf(e.Info().Pos, "expected float, found %s", shape(t))
	return nil
}

// floatBuiltin checks to_float, to_int, the math built-ins, is_nan and
// is_finite. Those with a static meaning (static.FloatCalls) give terms,
// and are allowed in erased code; the others give fresh values.
func (fs *fstate) floatBuiltin(e *syntax.CallE) Ty {
	if !static.FloatCalls[e.Name] {
		fs.noGhost(e)
	}
	if n, ok := mathArity[e.Name]; ok {
		fs.arity(e, n)
		var x static.Term
		for _, a := range e.Args {
			x = fs.wantFloat(a, fs.infer(a))
		}
		switch e.Name {
		case "pi":
			return TyFloat{static.Float(math.Pi, "pi()")} // the double C's literal reads as
		case "sqrt", "floor", "ceil", "fabs", "round":
			return TyFloat{static.FCall(e.Name, x)}
		}
		// libm's pow, exp, log, sin, ... are not correctly rounded: some float.
		return fs.someFloat(srcText(e))
	}
	fs.arity(e, 1)
	if e.Name == "parse_float" {
		// Borrows the text. Strict: the whole text must be a number.
		fs.textRef(e.Args[0], e.Name)
		return fs.someValue("maybe_float")
	}
	arg := e.Args[0]
	t := fs.infer(arg)
	switch e.Name {
	case "to_float":
		if _, ok := t.(TyFloat); ok {
			errf(arg.Info().Pos, "to_float takes an int, and this is already a float")
		}
		if u, ok := t.(TyU64); ok { // a u64 (u64.go): rounded to the nearest double, exact up to 2^53
			return TyFloat{static.FCall("to_float", u.Idx)}
		}
		return TyFloat{static.FCall("to_float", fs.wantInt(arg, t))}
	case "float_to_text":
		fs.wantFloat(arg, t)
		r := fs.newText(nil, nil)
		fs.assume(static.Bin(">=", r.Len, static.Int(1)))
		return r
	case "to_int":
		if u, ok := t.(TyU64); ok {
			return fs.u64ToInt(arg, u) // u64.go
		}
		// Truncates toward zero and saturates (NaN gives 0): exact.
		return TyInt{Idx: static.FCall("to_int", fs.wantFloat(arg, t))}
	case "is_nan", "is_finite":
		return TyBool{static.FCall(e.Name, fs.wantFloat(arg, t))}
	}
	fs.wantFloat(arg, t)
	return fs.someFloat(srcText(e))
}

// floatBinary checks a binary operator with a float operand.
func (fs *fstate) floatBinary(e *syntax.BinE, lt, rt Ty) Ty {
	_, lf := lt.(TyFloat)
	_, rf := rt.(TyFloat)
	if hasErr(lt) || hasErr(rt) {
		switch e.Op {
		case "<", "<=", ">", ">=", "==", "!=":
			return TyBool{fs.fresh("", static.SBool)}
		}
		return fs.someFloat("")
	}
	if !lf || !rf {
		other, intSide := rt, e.R
		if !lf {
			other, intSide = lt, e.L
		}
		if _, ok := other.(TyInt); !ok {
			errf(e.Pos, "'%s' on float and %s: both sides must be floats", e.Op, shape(other))
		}
		throw(diag.Errorf(e.Pos, "'%s' on float and int: ints and floats do not mix implicitly", e.Op).
			Note("convert the int with to_float(%s), or the float with to_int(x) (truncates toward zero)", srcText(intSide)))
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
		return TyFloat{static.FBin(e.Op, l, r, nil)}
	case "/":
		// A quotient by a zero is an infinity whose sign depends on the
		// sign of the zero, which the model does not keep: a fresh bool.
		return TyFloat{static.FBin("/", l, r, fs.fresh("", static.SBool))}
	case "<", "<=", ">", ">=", "==", "!=":
		return TyBool{static.FBin(e.Op, l, r, nil)}
	}
	errf(e.Pos, "'%s' does not take floats", e.Op)
	return nil
}

// convFloat converts a binary operator over floats in a static
// expression (l, r already converted, at least one of sort float).
func convFloat(e *syntax.BinE, l, r static.Term) static.Term {
	if l.Sort() != static.SFloat || r.Sort() != static.SFloat {
		other, side := r, e.R
		if l.Sort() != static.SFloat {
			other, side = l, e.L
		}
		ex := diag.Errorf(e.Pos, "'%s' on float and %s: ints and floats do not mix implicitly", e.Op, other.Sort())
		if lit, ok := side.(*syntax.IntE); ok {
			ex.Note("write the literal as a float: %d.0", lit.Val)
		} else {
			ex.Note("convert the int with to_float(%s), or the float with to_int(x)", srcText(side))
		}
		throw(ex)
	}
	switch e.Op {
	case "+", "-", "*", "<", "<=", ">", ">=", "==", "!=":
		return static.FBin(e.Op, l, r, nil)
	case "/":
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
	if len(e.Args) != 1 {
		errf(e.Pos, "'%s' takes 1 argument, got %d", e.Name, len(e.Args))
	}
	x := conv(e.Args[0], look, implicit)
	if e.Name == "to_int" && x.Sort() == static.SInt {
		return x // to_int of a u64 (u64.go): the same number
	}
	if e.Name == "to_float" {
		wantSort(e.Args[0], x, static.SInt)
	} else {
		wantSort(e.Args[0], x, static.SFloat)
	}
	return static.FCall(e.Name, x)
}
