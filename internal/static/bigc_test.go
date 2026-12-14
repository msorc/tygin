package static

import (
	"math/big"
	"testing"
)

func bigOf(s string) Term {
	v, _ := new(big.Int).SetString(s, 10)
	return BigInt(v)
}

func TestBigConstants(t *testing.T) {
	for _, c := range []struct {
		t    Term
		smt  string
		text string
	}{
		{bigOf("5"), "5", "5"},
		{I128Max, "170141183460469231731687303715884105727", "170141183460469231731687303715884105727"},
		{I128Min, "(- 170141183460469231731687303715884105728)", "-170141183460469231731687303715884105728"},
		{Neg(Int(-1 << 63)), "9223372036854775808", "9223372036854775808"},
		{Neg(Big(1 << 63)), Int(-1 << 63).SMT(), "-9223372036854775808"},
		{Neg(I128Min), "170141183460469231731687303715884105728", "170141183460469231731687303715884105728"},
		{Wrap("wrap_u64", I128Min), "0", "0"},
		{Wrap("wrap_u64", bigOf("-18446744073709551615")), "1", "1"},
		{Wrap("wrap_i128", Neg(I128Min)), I128Min.SMT(), I128Min.String()},
		{Wrap("wrap_i128", bigOf("680564733841876926926749214863536422911")), "(- 1)", "-1"},
		{Wrap("wrap_i128", Int(-7)), "(- 7)", "-7"},
		{Bin("-", Int(1), I128Min), "(- 1 (- 170141183460469231731687303715884105728))", "1 - -170141183460469231731687303715884105728"},
	} {
		if c.t.SMT() != c.smt || c.t.String() != c.text {
			t.Errorf("got %s, %s; want %s, %s", c.t.SMT(), c.t, c.smt, c.text)
		}
	}
	if BigInt(big.NewInt(7)) != Int(7) || bigOf("99999999999999999999") != bigOf("99999999999999999999") {
		t.Error("equal constants differ")
	}
	if _, ok := ConstU64(I128Max); ok {
		t.Error("2^127 - 1 is not a u64")
	}
}

// Masks beyond 64 bits are exact, for negative operands too: checked by
// evaluating the runs of ones they expand to.
func TestBigMask(t *testing.T) {
	run := func(x, lo, hi *big.Int) *big.Int {
		return new(big.Int).Sub(new(big.Int).Mod(x, hi), new(big.Int).Mod(x, lo))
	}
	pow := func(k uint) *big.Int { return new(big.Int).Lsh(big.NewInt(1), k) }
	m := new(big.Int).Sub(pow(100), pow(70)) // bits 70..99
	want := "(- (mod x " + pow(100).String() + ") (mod x " + pow(70).String() + "))"
	if got := maskSMT("x", m); got != want {
		t.Errorf("got %s, want %s", got, want)
	}
	for _, x := range []*big.Int{big.NewInt(-1), pow(99), new(big.Int).Neg(pow(90)), big.NewInt(12345)} {
		if got, want := run(x, pow(70), pow(100)), new(big.Int).And(x, m); got.Cmp(want) != 0 {
			t.Errorf("%s & %s: got %s, want %s", x, m, got, want)
		}
	}
}
