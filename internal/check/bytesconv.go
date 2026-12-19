package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Conversions between texts, arr(u8) and arr(int). All four borrow
// their argument and return a new owned value of the same length with
// equal contents (texts and u8 arrays both have int contents, so the
// equality is one SMT array equality):
//
//	text_to_bytes(t: &text(n))     -> arr(u8, n)
//	bytes_to_text(a: &arr(u8, n))  -> text(n)
//	bytes_to_ints(a: &arr(u8, n))  -> arr(int, n)
//	ints_to_bytes(a: &arr(int, n)) -> arr(u8, n)    requires every element in 0..255

var convertBuiltins = map[string]bool{
	"text_to_bytes": true, "bytes_to_text": true, "bytes_to_ints": true, "ints_to_bytes": true,
}

var u8Elem = Elem{Kind: syntax.RInt, Name: "u8"}
var intElem = Elem{Kind: syntax.RInt}

func init() {
	for n := range convertBuiltins {
		builtins[n] = true
	}
}

// convArg borrows the argument of fn, which must be an array of elem
// (a text or a str when elem is textElem).
func (fs *fstate) convArg(e syntax.Expr, fn string, elem Elem, what string) (TyArr, bool) {
	if _, ok := e.(*syntax.StrE); ok && elem != textElem {
		errf(e.Info().Pos, "'%s' expects %s, found a str literal", fn, what)
	}
	t := fs.borrowIn(e, lendingFor(TyArr{Elem: elem}))
	if hasErr(t) {
		return TyArr{}, false
	}
	a, ok := t.(TyArr)
	if !ok || a.Elem != elem {
		throw(diag.Errorf(e.Info().Pos, "'%s' expects %s, found %s", fn, what, shape(t)).
			Note("the conversions are text_to_bytes, bytes_to_text (text <-> arr(u8)), bytes_to_ints and ints_to_bytes (arr(u8) <-> arr(int))"))
	}
	return a, true
}

// allBytes is 'forall k :: 0 <= k < n ==> 0 <= d[k] <= 255'.
func allBytes(d, n static.Term) static.Term {
	k := &static.Var{ID: boundID(), Display: "k", S: static.SInt}
	return &static.Quant{All: true, Vars: []*static.Var{k}, Body: byteFact(d, n, k)}
}

// byteFact is '0 <= k < n ==> 0 <= d[k] <= 255'.
func byteFact(d, n, k static.Term) static.Term {
	v := static.Select(d, k)
	return static.Implies(
		static.And(static.Bin("<=", static.Int(0), k), static.Bin("<", k, n)),
		static.And(static.Bin(">=", v, static.Int(0)), static.Bin("<=", v, static.Int(255))))
}

func (fs *fstate) convertBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	fs.arity(e, 1)
	arg := e.Args[0]
	switch e.Name {
	case "text_to_bytes":
		a, ok := fs.convArg(arg, e.Name, textElem, "a text")
		if !ok {
			return TyErr{}
		}
		return TyArr{u8Elem, a.Len, a.Data}
	case "bytes_to_text":
		a, ok := fs.convArg(arg, e.Name, u8Elem, "an arr(u8)")
		if !ok {
			return TyErr{}
		}
		return TyArr{textElem, a.Len, a.Data}
	case "bytes_to_ints":
		a, ok := fs.convArg(arg, e.Name, u8Elem, "an arr(u8)")
		if !ok {
			return TyErr{}
		}
		if a.Data != nil {
			fs.assume(allBytes(a.Data, a.Len)) // so ints_to_bytes(bytes_to_ints(a)) needs no loop
		}
		return TyArr{intElem, a.Len, a.Data}
	}
	a, ok := fs.convArg(arg, e.Name, intElem, "an arr(int)")
	if !ok {
		return TyErr{}
	}
	if a.Data != nil {
		fs.prove(allBytes(a.Data, a.Len), arg.Info().Pos,
			fmt.Sprintf("every element of '%s' must be in 0..255 to become a u8", exprName(arg)),
			"check the elements in a loop first, or reduce them with wrap_u8(x)")
	}
	return TyArr{u8Elem, a.Len, a.Data}
}
