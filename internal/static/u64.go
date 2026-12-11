package static

import (
	"math/big"
	"strconv"
)

// Unsigned 64-bit integers (check/u64.go) are mathematical integers in
// 0 .. 2^64 - 1, of sort SInt like every int. Two things here are their
// own: constants above the largest int64 (BigC), and the reduction
// wrap_u64(x) = x mod 2^64 (Euclidean, so in 0 .. 2^64 - 1 for every
// int x: exactly what C's conversion to uint64_t and its unsigned
// + - * << compute).

// BigC is an integer constant in 2^63 .. 2^64 - 1, which an IntC cannot
// hold. Big gives an IntC for smaller values, so a BigC is always above
// the int64 range (Eval does not compute with it).
type BigC struct{ V uint64 }

// Big is the constant v.
func Big(v uint64) Term {
	if v <= 1<<63-1 {
		return IntC{int64(v)}
	}
	return BigC{v}
}

// U64Max is 2^64 - 1, the largest u64.
var U64Max = Big(1<<64 - 1)

// u64Mod is the SMT literal of 2^64.
const u64Mod = "18446744073709551616"

func (BigC) Sort() Sort       { return SInt }
func (c BigC) SMT() string    { return strconv.FormatUint(c.V, 10) }
func (c BigC) String() string { return strconv.FormatUint(c.V, 10) }

// ConstU64 reads a non-negative integer constant (an IntC >= 0 or a
// BigC) as a uint64.
func ConstU64(t Term) (uint64, bool) {
	switch c := t.(type) {
	case IntC:
		if c.V >= 0 {
			return uint64(c.V), true
		}
	case BigC:
		return c.V, true
	}
	return 0, false
}

// fold64 computes x op y for + - * when the result is an int64.
func fold64(op string, x, y int64) (int64, bool) {
	a, b := big.NewInt(x), big.NewInt(y)
	r := new(big.Int)
	switch op {
	case "+":
		r.Add(a, b)
	case "-":
		r.Sub(a, b)
	case "*":
		r.Mul(a, b)
	default:
		return 0, false
	}
	if !r.IsInt64() {
		return 0, false
	}
	return r.Int64(), true
}

// pow2s spells 2^k as an SMT literal for 0 <= k <= 64.
func pow2s(k int) string {
	if k == 64 {
		return u64Mod
	}
	return strconv.FormatUint(uint64(1)<<uint(k), 10)
}
