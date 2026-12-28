package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// What a '&' parameter is lent when its argument does not name a place.
//
// A str where a text is borrowed ('text_find(t, ",")' with a parameter
// '&text(m)') is lent as one: the C struct of a text around the str's own
// bytes, no copy and nothing to free. That is sound because
//
//   - the bytes of a str never change and are never freed (a literal, or
//     C's under the rule of ffi.md), so they outlive the call, and a
//     borrowed text cannot outlive it;
//   - nothing writes through a borrowed text: texts are immutable, and
//     only owned ones grow in place;
//   - the length is strlen's: a literal holds no zero byte (the lexer
//     rejects it), so it is also len(literal), and a 0 follows the last
//     byte, as after every text.
//
// The str is a copied value, not a place: the call borrows no variable,
// so the aliasing rules (noOverlap, 'both moved and borrowed') do not see
// it.

// lending says what borrowIn accepts besides a live linear value.
type lending uint8

const (
	// lendCopy: an argument for '&T' of a generic function, where T may
	// turn out copyable. The value is copied, and a str stays a str.
	lendCopy lending = 1 << iota
	// lendStr: an argument where a text is borrowed. A str is lent as one.
	lendStr
	// lendView: an argument where an array or a text is borrowed. A part
	// a[i..j] is lent in place (view.go).
	lendView
	// lendTemp: an argument that is only looked at until the call returns. A
	// value made on the spot is lent, and freed then (temp.go).
	lendTemp
)

// lendingFor is what may be lent to a parameter of type t.
func lendingFor(t Ty) lending {
	if isText(t) {
		return lendStr | lendView | lendTemp
	}
	if _, ok := t.(TyArr); ok {
		return lendView | lendTemp
	}
	return lendTemp
}

// strAsText lends e, a str, as a text: the length and bytes of a literal
// are known, as after text_of, and those of another str are not.
func (fs *fstate) strAsText(e syntax.Expr) TyArr {
	e.Info().AsText = true
	return fs.textOfStr(e)
}

// textOfStr is the text with the bytes of the str e.
func (fs *fstate) textOfStr(e syntax.Expr) TyArr {
	s, ok := e.(*syntax.StrE)
	if !ok {
		n := fs.fresh("len("+srcText(e)+")", static.SInt)
		fs.assume(static.Bin(">=", n, static.Int(0)))
		return fs.newText(n, nil)
	}
	var data static.Term
	if len(s.Val) <= maxLiteralFacts {
		data = static.Const(static.Int(0))
		for i := 0; i < len(s.Val); i++ {
			data = static.Store(data, static.Int(int64(i)), static.Int(int64(s.Val[i])))
		}
	}
	return fs.newText(static.Int(int64(len(s.Val))), data)
}

// strNotLent is the error for a str where something else is borrowed.
func strNotLent(e syntax.Expr) *diag.Error {
	return diag.Errorf(e.Info().Pos, "expected an array or a record, found the str %s", srcText(e)).
		Note("a str is lent only where a text is borrowed ('&text')")
}

// ownedStr is the note for a str e where an owned text is needed.
func ownedStr(e syntax.Expr) string {
	return fmt.Sprintf("a text that is passed by value needs an owner: text_of(%s) makes one", srcText(e))
}

// strEq is the comparison e of a str, as a call that takes one.
func strEq(e *syntax.BinE) string {
	l, r := srcText(e.L), srcText(e.R)
	switch e.Op {
	case "==":
		return fmt.Sprintf("text_eq(%s, %s)", l, r)
	case "!=":
		return fmt.Sprintf("!text_eq(%s, %s)", l, r)
	}
	return fmt.Sprintf("text_cmp(%s, %s) %s 0", l, r, e.Op)
}
