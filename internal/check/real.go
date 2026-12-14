package check

import (
	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Real numbers: 'real(x)' is the exact value of an int or a finite
// float, for contracts that compare a rounded result with the number it
// stands for. They exist only in proofs (a ghost value, TyData of sort
// SReal): the parser allows the type in spec fns, lemmas and axioms
// alone, and real(x) is an error in runtime code. They have + - * and
// the comparisons, all exact; no division, which would need its divisor
// proved nonzero where nothing runs. Ints, floats and reals do not mix
// implicitly, but a float literal (or constant) beside a real is read as
// one: exactly the value the literal has as a float, so 'x <= 0.1' and
// 'real(x) <= 0.1' say the same.

func init() {
	builtins["real"] = true
	pureBuiltins["real"] = true
}

// realBuiltin checks a call real(x) in a body.
func (fs *fstate) realBuiltin(e *syntax.CallE) Ty {
	if !fs.ghost && fs.erased == 0 {
		throw(diag.Errorf(e.Pos, "'real' can only be used in proofs").
			Note("a real number exists only in requires, ensures, assert, invariants, spec fns and lemmas; at run time compute with floats"))
	}
	fs.arity(e, 1)
	arg := e.Args[0]
	switch t := wideAsInt(fs.infer(arg)).(type) {
	case TyErr:
		return t
	case TyInt:
		return TyData{Idx: static.Real(t.Idx)}
	case TyFloat:
		return TyData{Idx: static.Real(fs.fval(t, srcText(arg)))}
	case TyData:
		if t.Idx.Sort() == static.SReal {
			throw(realAlready(arg))
		}
		throw(realArg(arg, shape(t)))
	default:
		throw(realArg(arg, shape(t)))
	}
	return nil
}

func realAlready(arg syntax.Expr) *diag.Error {
	return diag.Errorf(arg.Info().Pos, "'%s' is already a real", srcText(arg))
}

func realArg(arg syntax.Expr, found string) *diag.Error {
	return diag.Errorf(arg.Info().Pos, "real takes an int or a float, found %s", found)
}

// convReal converts real(x) in a static expression.
func convReal(e *syntax.CallE, look lookupFn, implicit implicitFn) static.Term {
	if len(e.Args) != 1 {
		errf(e.Pos, "'real' takes 1 argument, got %d", len(e.Args))
	}
	x := conv(e.Args[0], look, implicit)
	switch s := x.Sort(); {
	case s == static.SReal:
		throw(realAlready(e.Args[0]))
	case s != static.SInt && !static.IsFloatSort(s):
		throw(realArg(e.Args[0], s.String()))
	}
	return static.Real(x)
}

// isReal reports whether t is a real number.
func isReal(t Ty) bool {
	d, ok := t.(TyData)
	return ok && d.Idx.Sort() == static.SReal
}

// asReal reads x, the value of e, as a real where one is expected: a
// float literal is one. ok is false for any other float or an int.
func asReal(e syntax.Expr, x static.Term) (static.Term, bool) {
	if x.Sort() == static.SReal {
		return x, true
	}
	if floatLit(e) {
		if r := static.Real(x); r.Sort() == static.SReal {
			return r, true
		}
	}
	return x, false
}

// floatLit reports whether e is a float literal or constant, perhaps
// negated.
func floatLit(e syntax.Expr) bool {
	switch e := e.(type) {
	case *syntax.FloatE:
		return true
	case *syntax.UnE:
		return e.Op == "-" && floatLit(e.X)
	}
	return false
}

// wantReal is the error for the value of e, of sort (or shape) found,
// where a real is expected.
func wantReal(e syntax.Expr, what, found string) *diag.Error {
	err := diag.Errorf(e.Info().Pos, "%s, found %s", what, found)
	switch lit, ok := e.(*syntax.IntE); {
	case ok && lit.Const == "":
		err.Note("write the literal with a decimal point: %d.0", lit.Val)
	case found == "int" || found == "u64" || found == "i128" || found == "float" || found == "f32":
		err.Note("reals do not mix with ints and floats implicitly: write real(%s), its exact value", srcText(e))
	}
	return err
}

// realOp applies a binary operator with a real operand to l and r, the
// values of e.L and e.R.
func realOp(e *syntax.BinE, l, r static.Term) static.Term {
	l, lok := asReal(e.L, l)
	r, rok := asReal(e.R, r)
	if !lok {
		throw(wantReal(e.L, "'"+e.Op+"' with a real needs reals on both sides", l.Sort().String()))
	}
	if !rok {
		throw(wantReal(e.R, "'"+e.Op+"' with a real needs reals on both sides", r.Sort().String()))
	}
	switch e.Op {
	case "+", "-", "*", "<", "<=", ">", ">=":
		return static.Bin(e.Op, l, r)
	case "==":
		return static.Eq(l, r)
	case "!=":
		return static.Bin("distinct", l, r)
	case "/":
		throw(diag.Errorf(e.Pos, "reals have no '/'").
			Note("multiply the other side instead: 'r * b == a', or 'r * b <= a' for b > 0.0; for a constant factor write it as a literal (0.5)"))
	}
	errf(e.Pos, "'%s' does not take reals", e.Op)
	return nil
}

// realBinary checks a binary operator with a real operand in a body.
func (fs *fstate) realBinary(e *syntax.BinE, lt, rt Ty) Ty {
	if hasErr(lt) || hasErr(rt) {
		return TyErr{}
	}
	val := func(x syntax.Expr, t Ty) static.Term {
		switch t := wideAsInt(t).(type) {
		case TyData:
			return t.Idx
		case TyFloat:
			return fs.fval(t, srcText(x))
		case TyInt:
			return t.Idx
		case TyBool:
			return t.Idx
		}
		throw(wantReal(x, "'"+e.Op+"' with a real needs reals on both sides", shape(t)))
		return nil
	}
	t := realOp(e, val(e.L, lt), val(e.R, rt))
	if t.Sort() == static.SBool {
		return TyBool{t}
	}
	return TyData{Idx: t}
}
