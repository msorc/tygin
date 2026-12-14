package static

import "math/big"

// Unsigned 64-bit integers (check/u64.go) are mathematical integers in
// 0 .. 2^64 - 1, and 128-bit ones (check/i128.go) in -2^127 ..
// 2^127 - 1, of sort SInt like every int. Two things here are their own:
// constants outside the int64 range (BigC), and the reductions
// wrap_u64(x) = x mod 2^64 (Euclidean, so in 0 .. 2^64 - 1 for every
// int x: exactly what C's conversion to uint64_t and its unsigned
// + - * << compute) and wrap_i128(x), the same for the two's complement
// of 128 bits.

// BigC is an integer constant that an IntC cannot hold, of any size. S
// is its decimal spelling, so equal constants are equal Go values.
// BigInt gives an IntC for an int64, so a BigC is always outside the
// int64 range (Eval does not compute with it).
type BigC struct{ S string }

// BigInt is the constant v.
func BigInt(v *big.Int) Term {
	if v.IsInt64() {
		return IntC{v.Int64()}
	}
	return BigC{v.String()}
}

// Big is the constant v.
func Big(v uint64) Term { return BigInt(new(big.Int).SetUint64(v)) }

// ConstBig reads an integer constant (an IntC or a BigC).
func ConstBig(t Term) (*big.Int, bool) {
	switch c := t.(type) {
	case IntC:
		return big.NewInt(c.V), true
	case BigC:
		return c.val(), true
	}
	return nil, false
}

func (c BigC) val() *big.Int {
	v, ok := new(big.Int).SetString(c.S, 10)
	if !ok {
		panic("static: bad constant " + c.S)
	}
	return v
}

func (c BigC) neg() bool { return c.S[0] == '-' }

// U64Max is 2^64 - 1, the largest u64.
var U64Max = Big(1<<64 - 1)

// u64Mod is the SMT literal of 2^64.
const u64Mod = "18446744073709551616"

// i128Mod and i128Half are 2^128 and 2^127.
var (
	i128Mod  = new(big.Int).Lsh(big.NewInt(1), 128)
	i128Half = new(big.Int).Lsh(big.NewInt(1), 127)
)

// I128Min and I128Max are -2^127 and 2^127 - 1, the bounds of an i128.
var (
	I128Min = BigInt(new(big.Int).Neg(i128Half))
	I128Max = BigInt(new(big.Int).Sub(i128Half, big.NewInt(1)))
)

// wrapI128 is the int of 128 bits with v's two's complement bits.
func wrapI128(v *big.Int) *big.Int {
	r := new(big.Int).Add(v, i128Half)
	return r.Sub(r.Mod(r, i128Mod), i128Half)
}

func (BigC) Sort() Sort { return SInt }
func (c BigC) SMT() string {
	if c.neg() {
		return "(- " + c.S[1:] + ")"
	}
	return c.S
}
func (c BigC) String() string { return c.S }

// ConstU64 reads an integer constant in 0 .. 2^64 - 1.
func ConstU64(t Term) (uint64, bool) {
	if v, ok := ConstBig(t); ok && v.IsUint64() {
		return v.Uint64(), true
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

// pow2s spells 2^k as an SMT literal.
func pow2s(k int) string { return new(big.Int).Lsh(big.NewInt(1), uint(k)).String() }
