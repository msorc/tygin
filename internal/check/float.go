package check

import (
	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Floats (C doubles) are opaque to the solver: a float value carries no
// index, arithmetic on floats builds nothing, and a comparison of floats
// gives a fresh bool with no facts. So no proof ever depends on a float,
// and nothing about floats needs proving: IEEE arithmetic has no
// undefined behaviour (x / 0.0 is an infinity or NaN), and to_int is a
// total C helper. Ints and floats never mix implicitly.

var floatBuiltins = map[string]bool{
	"to_float": true, "to_int": true, "sqrt": true, "floor": true, "ceil": true, "fabs": true,
	"pow": true, "exp": true, "log": true, "sin": true, "cos": true, "tan": true, "atan2": true,
	"round": true, "pi": true, "parse_float": true, "float_to_text": true,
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

// floatStatic is the error for a float in a static expression.
func floatStatic(pos diag.Pos, what string) *diag.Error {
	return diag.Errorf(pos, "%s: floats are opaque to the solver, so they cannot appear in a static expression", what).
		Note("requires, ensures, invariants, assert and indices are over int and bool only").
		Note("test a float at run time with 'if', or convert it with to_int(x) first")
}

// wantFloat checks that t (the type of e) is a float.
func (fs *fstate) wantFloat(e syntax.Expr, t Ty) {
	switch t.(type) {
	case TyFloat, TyErr:
		return
	case TyInt:
		throw(diag.Errorf(e.Info().Pos, "expected float, found int").
			Note("ints and floats do not mix implicitly: convert with to_float(%s)", srcText(e)))
	}
	errf(e.Info().Pos, "expected float, found %s", shape(t))
}

// floatBuiltin checks to_float, to_int, sqrt, floor, ceil and fabs.
func (fs *fstate) floatBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	if n, ok := mathArity[e.Name]; ok {
		fs.arity(e, n)
		for _, a := range e.Args {
			fs.wantFloat(a, fs.infer(a))
		}
		return TyFloat{}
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
		fs.wantInt(arg, t)
		return TyFloat{}
	case "float_to_text":
		fs.wantFloat(arg, t)
		r := fs.newText(nil, nil)
		fs.assume(static.Bin(">=", r.Len, static.Int(1)))
		return r
	case "to_int":
		fs.wantFloat(arg, t)
		// Truncates toward zero and saturates (NaN gives 0), so the
		// result is always in int64's range, but nothing else is known.
		v := fs.fresh("to_int("+srcText(arg)+")", static.SInt)
		fs.assume(inInt64(v))
		return TyInt{Idx: v}
	}
	fs.wantFloat(arg, t)
	return TyFloat{}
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
		return TyFloat{}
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
	case "+", "-", "*", "/":
		return TyFloat{}
	case "<", "<=", ">", ">=", "==", "!=":
		// Opaque: the result is some bool (NaN compares false, except !=).
		return TyBool{fs.fresh("("+srcText(e)+")", static.SBool)}
	case "&", "|", "^", "<<", ">>":
		throw(diag.Errorf(e.Pos, "'%s' works on ints only, not floats", e.Op).
			Note("convert first with to_int(x)"))
	case "%":
		throw(diag.Errorf(e.Pos, "'%%' works on ints only, not floats").
			Note("for a float remainder write x - y * floor(x / y)"))
	}
	errf(e.Pos, "'%s' does not take floats", e.Op)
	return nil
}
