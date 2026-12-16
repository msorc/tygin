package check

import (
	"fmt"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Bitwise operators on ints (static/bits.go has their meaning for the
// solver): x & y, x | y, x ^ y, ~x, x << k, x >> k, x >>> k. Values stay
// mathematical ints; the operators are two's complement ones, which
// agree with C's int64_t on int64 operands. A shift amount is proved to
// be in 0..63. '<<' is multiplication by 2^k, so overflow checking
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
	if e.Op == "<<" || e.Op == ">>" || e.Op == ">>>" {
		fs.proveCheck(static.And(static.Bin(">=", r, static.Int(0)), static.Bin("<", r, static.Int(64))), e.R.Info().Pos,
			fmt.Sprintf("the shift amount %s may be out of range (0..63)", srcText(e.R)), &e.RTShift,
			"C leaves shifts by a negative amount or by 64 or more undefined; test the amount first, or mask it: 'k & 63'")
	}
	fs.bitOperands(e.Pos, l, r)
	if e.Op == "<<" {
		fs.noOverflow(e.Pos, e.Op, &e.RTOverflow, t, l, r)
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
	x := fs.wantInt(e.X, t)
	fs.bitOperands(e.Pos, x)
	r := static.BitNot(x)
	fs.inRange(r)
	return TyInt{Idx: r}
}

// inRange assumes, under --check-overflow only, that the result of an
// operator that cannot overflow is an int64 (its operands are runtime
// values, so they are); noOverflow assumes the same after its proof.
func (fs *fstate) inRange(t static.Term) {
	if CheckOverflow && !fs.ghost && fs.erased == 0 {
		fs.assume(inInt64(t))
	}
}

// bitOperands assumes, unless overflow checking is off where the
// operator is, that the operands of a runtime bitwise operator are
// int64 values: they are (C's int64_t), and the bit-vector retry of the
// solver (static/bitvec.go) proves identities such as (x ^ y) ^ y == x
// only for int64 and u64 values. It keeps them, like noOverflow keeps a
// result's range.
func (fs *fstate) bitOperands(pos diag.Pos, ops ...static.Term) {
	if fs.ghost || fs.erased > 0 || fs.c.overflowModeAt(pos) == overflowOff {
		return
	}
	for _, o := range ops {
		if _, lit := o.(static.IntC); !lit {
			fs.assume(inInt64(o))
		}
	}
}

// bitsRangeNote explains a goal over bitwise operators that holds for
// every int64 and u64 value, when the facts do not bound its variables
// (static.BitsRange).
const bitsRangeNote = "this holds whenever its variables are in -2^63 .. 2^64 - 1 (int64 and u64 values) and its shift amounts in 0..63, but the facts do not show that (bitwise identities are proved over 64 bits): add bounds such as 'requires -9223372036854775808 <= x && x <= 9223372036854775807' (in a lemma or ghost code), or use the values in runtime code, where they are int64"
