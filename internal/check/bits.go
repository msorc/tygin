package check

import (
	"fmt"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Bitwise operators on ints (static/bits.go has their meaning for the
// solver): x & y, x | y, x ^ y, ~x, x << k, x >> k. Values stay
// mathematical ints; the operators are two's complement ones, which
// agree with C's int64_t on int64 operands. A shift amount is proved to
// be in 0..63. '<<' is multiplication by 2^k, so '--check-overflow'
// checks it like '*'; the others cannot leave int64 when their operands
// are int64.

// bitBoolNote rejects a bitwise operator on bools with the operator to
// use instead.
func bitBoolNote(e *syntax.BinE, lt, rt Ty) {
	_, lb := lt.(TyBool)
	_, rb := rt.(TyBool)
	if !lb && !rb {
		return
	}
	alt := map[string]string{"&": "&&", "|": "||", "^": "!="}[e.Op]
	err := diag.Errorf(e.Pos, "'%s' works on ints, not bools", e.Op)
	if alt != "" {
		err.Note("for bools write '%s'", alt)
	}
	throw(err)
}

// bitBinary checks x op y for a binary bitwise operator.
func (fs *fstate) bitBinary(e *syntax.BinE, l, r static.Term) Ty {
	t := static.BitBin(e.Op, l, r)
	if e.Op == "<<" || e.Op == ">>" {
		fs.prove(static.And(static.Bin(">=", r, static.Int(0)), static.Bin("<", r, static.Int(64))), e.R.Info().Pos,
			fmt.Sprintf("the shift amount %s may be out of range (0..63)", srcText(e.R)),
			"C leaves shifts by a negative amount or by 64 or more undefined; test the amount first, or mask it: 'k & 63'")
	}
	if e.Op == "<<" {
		fs.noOverflow(e.Pos, e.Op, t, l, r)
	} else {
		fs.inRange(t)
	}
	return TyInt{Idx: t}
}

// bitNot checks ~x, which is -x - 1.
func (fs *fstate) bitNot(e *syntax.UnE, t Ty) Ty {
	if _, ok := t.(TyBool); ok {
		throw(diag.Errorf(e.Pos, "'~' works on ints, not bools").Note("for bools write '!'"))
	}
	r := static.BitNot(fs.wantInt(e.X, t))
	fs.inRange(r)
	return TyInt{Idx: r}
}

// inRange assumes, under --check-overflow, that the result of an
// operator that cannot overflow is an int64 (its operands are runtime
// values, so they are); noOverflow assumes the same after its proof.
func (fs *fstate) inRange(t static.Term) {
	if CheckOverflow && !fs.ghost && fs.erased == 0 {
		fs.assume(inInt64(t))
	}
}
