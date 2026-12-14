package cgen

// i128 values (check/i128.go) are C's __int128, under the name tl_i128.
// Its operators go through small functions that compute in unsigned
// __int128, where C wraps: with 'overflow off' the checker says that the
// result is the two's complement one, and signed overflow would be
// undefined. Where overflow is proved absent the result is the same, and
// so is the machine code.

import (
	"fmt"
	"math/big"

	"github.com/misha/tygin/internal/syntax"
)

var i128Ops = map[string]string{"+": "tl_i128_add", "-": "tl_i128_sub", "*": "tl_i128_mul", "/": "tl_i128_div", "%": "tl_i128_rem"}

func isI128(rt *syntax.RType) bool { return rt != nil && rt.Kind == syntax.RI128 }

// i128Lit spells an integer constant as an i128: C has no literals above
// 64 bits, so a larger one is put together from its two halves.
func (g *gen) i128Lit(e *syntax.IntE) string {
	g.i128 = true
	if e.Big == "" {
		if e.Wide {
			return fmt.Sprintf("((tl_i128)UINT64_C(%d))", uint64(e.Val))
		}
		if e.Val == -1<<63 {
			return "((tl_i128)INT64_MIN)"
		}
		return fmt.Sprintf("((tl_i128)INT64_C(%d))", e.Val)
	}
	v, _ := new(big.Int).SetString(e.Big, 10)
	mask := new(big.Int).SetUint64(1<<64 - 1)
	lo := new(big.Int).And(v, mask) // two's complement
	hi := new(big.Int).And(new(big.Int).Rsh(v, 64), mask)
	return fmt.Sprintf("TL_I128(0x%x, 0x%x)", hi, lo)
}

// i128Support is the C for i128s, if the program has any.
func (g *gen) i128Support() string {
	if !g.i128 {
		return ""
	}
	return i128C
}

// i128Expect is the test support for them (testing.go).
func (g *gen) i128Expect() string {
	if !g.i128 {
		return ""
	}
	return i128ExpectC
}

const i128C = `
#ifndef __SIZEOF_INT128__
#error "i128 needs a C compiler with __int128: gcc or clang for a 64-bit target"
#endif
typedef __int128 tl_i128;
typedef unsigned __int128 tl_u128;
#define TL_I128(hi, lo) ((tl_i128)((tl_u128)UINT64_C(hi) << 64 | UINT64_C(lo)))
static inline tl_i128 tl_i128_add(tl_i128 a, tl_i128 b) { return (tl_i128)((tl_u128)a + (tl_u128)b); }
static inline tl_i128 tl_i128_sub(tl_i128 a, tl_i128 b) { return (tl_i128)((tl_u128)a - (tl_u128)b); }
static inline tl_i128 tl_i128_mul(tl_i128 a, tl_i128 b) { return (tl_i128)((tl_u128)a * (tl_u128)b); }
static inline tl_i128 tl_i128_div(tl_i128 a, tl_i128 b) { return b == -1 ? tl_i128_sub(0, a) : a / b; }
static inline tl_i128 tl_i128_rem(tl_i128 a, tl_i128 b) { return b == -1 ? 0 : a % b; }
/* x in decimal, into at least 41 bytes; returns the length. */
static int tl_i128_fmt(char *b, tl_i128 x) {
	char d[40];
	int n = 0, k = 0;
	tl_u128 u = x < 0 ? -(tl_u128)x : (tl_u128)x;
	do d[n++] = (char)('0' + (int)(u % 10)); while (u /= 10);
	if (x < 0) b[k++] = '-';
	while (n) b[k++] = d[--n];
	b[k] = 0;
	return k;
}
`

const i128ExpectC = `
static tl_unit tl_expect_i128(const char *at, tl_i128 got, tl_i128 want) {
	if (got != want) {
		char g[48], w[48], d[128];
		tl_i128_fmt(g, got);
		tl_i128_fmt(w, want);
		snprintf(d, sizeof d, "expected %s, got %s", w, g);
		tl_expect_stop(at, d);
	}
	return 0;
}
`
