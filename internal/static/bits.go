package static

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

// Bitwise operators on ints: x & y, x | y, x ^ y, ~x, x << k, x >> k,
// x >>> k, and the reductions wrap_u8(x) ... wrap_i32(x).
//
// Ints are mathematical, and these are the operators of two's
// complement with infinitely many bits, which agree with C's int64_t
// whenever the operands are int64 values (the result is one then too).
// The solver never sees bit-vectors: Z3's int2bv/bv2int bridge times
// out even on small goals over 64 bits. Instead:
//
//   - ~x is -x - 1, and x << k / x >> k are x * 2^k and floor(x / 2^k)
//     (exact; linear for a literal k, else 2^k is the function tg_pow2,
//     a table of 2^0 .. 2^63);
//   - x >>> k (logical shift) is x for k == 0, else floor((x mod 2^64) /
//     2^k): C's (int64_t)((uint64_t)x >> k) for an int64 x, and plain
//     x >> k for a u64 value;
//   - x & m with a literal m is exact and linear: each run of ones from
//     bit i to bit j - 1 in m keeps (x mod 2^j) - (x mod 2^i) of x, and a
//     negative m is x - (x & ~m);
//   - x | y is x + y - (x & y) and x ^ y is x + y - 2 * (x & y), so they
//     are exact whenever & is;
//   - x & y for two non-literal operands is the uninterpreted function
//     tg_band, and every query that mentions it gets the facts of
//     bandFacts for each pair it is applied to (signs, bounds such as
//     0 <= x & y <= y for y >= 0, x & x == x, the int64 range). Those
//     facts are true of the real operator, so proofs stay sound; what
//     they do not imply is unknown.
//
// wrap_u8(x) is x mod 256 (Euclidean, so in 0..255), wrap_i8(x) is
// (x + 128) mod 256 - 128, and so on: exact and linear.

// BitOps are the binary bitwise operators, as written.
var BitOps = map[string]bool{"&": true, "|": true, "^": true, "<<": true, ">>": true, ">>>": true}

// IsWrapOp reports whether op is a wrap_W reduction (wrap_u64 and
// wrap_i128 too: u64.go).
func IsWrapOp(op string) bool {
	_, _, ok := wrapRange(op)
	return ok || op == "wrap_u64" || op == "wrap_i128"
}

// wrapRange gives the low end and size of wrap_W's range.
func wrapRange(op string) (lo int64, size int64, ok bool) {
	switch op {
	case "wrap_u8":
		return 0, 1 << 8, true
	case "wrap_u16":
		return 0, 1 << 16, true
	case "wrap_u32":
		return 0, 1 << 32, true
	case "wrap_i8":
		return -1 << 7, 1 << 8, true
	case "wrap_i16":
		return -1 << 15, 1 << 16, true
	case "wrap_i32":
		return -1 << 31, 1 << 32, true
	}
	return 0, 0, false
}

// Wrap is wrap_W(x) for op "wrap_W".
func Wrap(op string, x Term) Term {
	if op == "wrap_u64" {
		if c, ok := ConstBig(x); ok {
			return BigInt(c.Mod(c, new(big.Int).Lsh(big.NewInt(1), 64)))
		}
		return &App{Op: op, Args: []Term{x}}
	}
	if op == "wrap_i128" {
		if c, ok := ConstBig(x); ok {
			return BigInt(wrapI128(c))
		}
		return &App{Op: op, Args: []Term{x}}
	}
	lo, size, _ := wrapRange(op)
	if c, ok := x.(IntC); ok {
		r := (c.V - lo) % size
		if r < 0 {
			r += size
		}
		return IntC{r + lo}
	}
	return &App{Op: op, Args: []Term{x}}
}

// BitNot is ~x.
func BitNot(x Term) Term {
	if c, ok := x.(IntC); ok {
		return IntC{^c.V}
	}
	return &App{Op: "~", Args: []Term{x}}
}

// BitBin builds x op y for a bitwise operator, folding literals.
func BitBin(op string, x, y Term) Term {
	a, aok := x.(IntC)
	b, bok := y.(IntC)
	if aok && bok {
		switch op {
		case "&":
			return IntC{a.V & b.V}
		case "|":
			return IntC{a.V | b.V}
		case "^":
			return IntC{a.V ^ b.V}
		case ">>":
			if b.V >= 0 && b.V < 64 {
				return IntC{a.V >> uint(b.V)}
			}
		case ">>>":
			if b.V > 0 && b.V < 64 {
				return IntC{int64(uint64(a.V) >> uint(b.V))}
			}
		case "<<":
			if b.V >= 0 && b.V < 63 {
				if r := a.V << uint(b.V); r>>uint(b.V) == a.V {
					return IntC{r} // no bits lost: the mathematical x * 2^k
				}
			}
		}
	}
	switch op {
	case "&":
		if aok && a.V == 0 || bok && b.V == 0 {
			return IntC{0}
		}
		if aok && a.V == -1 {
			return y
		}
		if bok && b.V == -1 {
			return x
		}
	case "|", "^":
		if aok && a.V == 0 {
			return y
		}
		if bok && b.V == 0 {
			return x
		}
	case "<<", ">>", ">>>":
		if bok && b.V == 0 {
			return x
		}
	}
	return &App{Op: op, Args: []Term{x, y}}
}

// pow2 spells 2^k as an SMT literal (0 <= k <= 63).
func pow2(k int64) string { return strconv.FormatUint(uint64(1)<<uint(k), 10) }

// bitSMT expands a bitwise or wrap App (see the package comment above).
func (a *App) bitSMT() string {
	switch a.Op {
	case "~":
		return fmt.Sprintf("(- (- %s) 1)", a.Args[0].SMT())
	case "&":
		return bandSMT(a.Args[0], a.Args[1])
	case "|":
		x, y := a.Args[0].SMT(), a.Args[1].SMT()
		return fmt.Sprintf("(- (+ %s %s) %s)", x, y, bandSMT(a.Args[0], a.Args[1]))
	case "^":
		x, y := a.Args[0].SMT(), a.Args[1].SMT()
		return fmt.Sprintf("(- (+ %s %s) (* 2 %s))", x, y, bandSMT(a.Args[0], a.Args[1]))
	case "<<", ">>":
		x := a.Args[0].SMT()
		p := fmt.Sprintf("(tg_pow2 %s)", a.Args[1].SMT())
		if k, ok := a.Args[1].(IntC); ok && k.V >= 0 && k.V < 64 {
			p = pow2(k.V)
		}
		if a.Op == "<<" {
			return fmt.Sprintf("(* %s %s)", x, p)
		}
		return fmt.Sprintf("(div %s %s)", x, p)
	case ">>>":
		x := a.Args[0].SMT()
		if k, ok := a.Args[1].(IntC); ok && k.V >= 0 && k.V < 64 {
			if k.V == 0 {
				return x
			}
			return fmt.Sprintf("(div (mod %s %s) %s)", x, u64Mod, pow2(k.V))
		}
		k := a.Args[1].SMT()
		return fmt.Sprintf("(ite (= %s 0) %s (div (mod %s %s) (tg_pow2 %s)))", k, x, x, u64Mod, k)
	}
	if a.Op == "wrap_u64" {
		return fmt.Sprintf("(mod %s %s)", a.Args[0].SMT(), u64Mod)
	}
	if a.Op == "wrap_i128" {
		return fmt.Sprintf("(- (mod (+ %s %s) %s) %s)", a.Args[0].SMT(), i128Half, i128Mod, i128Half)
	}
	lo, size, _ := wrapRange(a.Op)
	x := a.Args[0].SMT()
	if lo == 0 {
		return fmt.Sprintf("(mod %s %d)", x, size)
	}
	return fmt.Sprintf("(- (mod (+ %s %d) %d) %d)", x, -lo, size, -lo)
}

// bandSMT is x & y: exact with a literal operand, else tg_band (with the
// operands in a canonical order, as & commutes).
func bandSMT(x, y Term) string {
	if c, ok := ConstBig(y); ok {
		return maskSMT(x.SMT(), c)
	}
	if c, ok := ConstBig(x); ok {
		return maskSMT(y.SMT(), c)
	}
	a, b := x.SMT(), y.SMT()
	if IDLess(b, a) {
		a, b = b, a
	}
	return fmt.Sprintf("(tg_band %s %s)", a, b)
}

// IDLess orders SMT texts (and variable IDs) with the numbers in them
// compared as numbers. Variables are numbered by one counter that checks
// running in parallel share: which numbers a function gets varies from
// run to run, but a variable made later always gets a larger one. As
// plain strings x9 and x10 would swap when they become x10 and x11, and
// the query would not be a function of the program.
func IDLess(a, b string) bool {
	digit := func(c byte) bool { return '0' <= c && c <= '9' }
	for a != "" && b != "" {
		if !digit(a[0]) || !digit(b[0]) {
			if a[0] != b[0] {
				return a[0] < b[0]
			}
			a, b = a[1:], b[1:]
			continue
		}
		i, j := 0, 0
		for i < len(a) && digit(a[i]) {
			i++
		}
		for j < len(b) && digit(b[j]) {
			j++
		}
		if i != j { // no leading zeros: the longer number is larger
			return i < j
		}
		if a[:i] != b[:j] {
			return a[:i] < b[:j]
		}
		a, b = a[i:], b[j:]
	}
	return len(a) < len(b)
}

// maskSMT is x & m for a literal m.
func maskSMT(x string, m *big.Int) string {
	if m.Sign() == 0 {
		return "0"
	}
	if m.Sign() < 0 {
		rest := new(big.Int).Not(m)
		if rest.Sign() == 0 {
			return x // m is -1
		}
		return fmt.Sprintf("(- %s %s)", x, maskSMT(x, rest))
	}
	var parts []string
	for i, n := 0, m.BitLen(); i < n; {
		if m.Bit(i) == 0 {
			i++
			continue
		}
		j := i
		for j < n && m.Bit(j) == 1 {
			j++
		}
		hi := fmt.Sprintf("(mod %s %s)", x, pow2s(j))
		if i == 0 {
			parts = append(parts, hi)
		} else {
			parts = append(parts, fmt.Sprintf("(- %s (mod %s %s))", hi, x, pow2s(i)))
		}
		i = j
	}
	if len(parts) == 1 {
		return parts[0]
	}
	return "(+ " + strings.Join(parts, " ") + ")"
}

const int64Min, int64Max = "(- 9223372036854775808)", "9223372036854775807"

// bandFacts are true facts about r = x & y (x, y, r in SMT syntax), for
// the uninterpreted tg_band.
func bandFacts(x, y string) []string {
	r := fmt.Sprintf("(tg_band %s %s)", x, y)
	in64 := func(t string) string { return fmt.Sprintf("(and (<= %s %s) (<= %s %s))", int64Min, t, t, int64Max) }
	or := fmt.Sprintf("(- (+ %s %s) %s)", x, y, r)
	xor := fmt.Sprintf("(- (+ %s %s) (* 2 %s))", x, y, r)
	xn, yn := fmt.Sprintf("(< %s 0)", x), fmt.Sprintf("(< %s 0)", y)
	return []string{
		fmt.Sprintf("(=> (or (not %s) (not %s)) (<= 0 %s))", xn, yn, r),
		fmt.Sprintf("(=> (and %s %s) (and (< %s 0) (<= (+ %s %s 1) %s)))", xn, yn, r, x, y, r),
		fmt.Sprintf("(=> (or (not %s) %s) (<= %s %s))", xn, yn, r, x),
		fmt.Sprintf("(=> (or (not %s) %s) (<= %s %s))", yn, xn, r, y),
		fmt.Sprintf("(=> (or %s %s) (< %s 0))", xn, yn, or),
		fmt.Sprintf("(= (= %s %s) (<= 0 %s))", xn, yn, xor),
		fmt.Sprintf("(=> (= %s %s) (= %s %s))", x, y, r, x),
		fmt.Sprintf("(=> (or (= %s 0) (= %s 0)) (= %s 0))", x, y, r),
		fmt.Sprintf("(=> (= %s (- 1)) (= %s %s))", x, r, y),
		fmt.Sprintf("(=> (= %s (- 1)) (= %s %s))", y, r, x),
		fmt.Sprintf("(=> (and %s %s) (and %s %s %s))", in64(x), in64(y), in64(r), in64(or), in64(xor)),
		fmt.Sprintf("(=> (and %s %s) (and %s %s))", inU64(x), inU64(y), inU64(or), inU64(xor)),
	}
}

// inU64 is 0 <= t <= 2^64 - 1 in SMT syntax.
func inU64(t string) string {
	return fmt.Sprintf("(and (<= 0 %s) (< %s %s))", t, t, u64Mod)
}

// pow2Def defines tg_pow2(k) = 2^k for 0 <= k <= 63 (0 elsewhere: a
// shift amount is proved in range before it runs).
func pow2Def() string {
	var b strings.Builder
	b.WriteString("(define-fun tg_pow2 ((k Int)) Int ")
	for k := 0; k < 64; k++ {
		fmt.Fprintf(&b, "(ite (= k %d) %s ", k, pow2(int64(k)))
	}
	b.WriteString("0")
	b.WriteString(strings.Repeat(")", 64))
	b.WriteString(")")
	return b.String()
}

// bitSupport lists what a query over ts needs for its bitwise terms:
// declarations (tg_band, tg_pow2) and the facts of each tg_band
// application. An application under a quantifier that mentions the
// quantifier's variables gets no facts (they could not be stated
// outside it).
func bitSupport(ts []Term) (decls, facts []string) {
	band, shift := false, false
	pairs := map[string][2]string{}
	var visit func(t Term, bound map[string]bool)
	visit = func(t Term, bound map[string]bool) {
		switch t := t.(type) {
		case *App:
			switch t.Op {
			case "&", "|", "^":
				_, c1 := ConstBig(t.Args[0])
				_, c2 := ConstBig(t.Args[1])
				if !c1 && !c2 {
					band = true
					if !mentions(t, bound) {
						a, b := t.Args[0].SMT(), t.Args[1].SMT()
						if IDLess(b, a) {
							a, b = b, a
						}
						pairs[a+"\x00"+b] = [2]string{a, b}
					}
				}
			case "<<", ">>", ">>>":
				if k, ok := t.Args[1].(IntC); !ok || k.V < 0 || k.V >= 64 {
					shift = true
				}
			}
			for _, a := range t.Args {
				visit(a, bound)
			}
		case *UF:
			for _, a := range t.Args {
				visit(a, bound)
			}
		case *Quant:
			inner := map[string]bool{}
			for k := range bound {
				inner[k] = true
			}
			for _, v := range t.Vars {
				inner[v.ID] = true
			}
			visit(t.Body, inner)
		}
	}
	for _, t := range ts {
		visit(t, map[string]bool{})
	}
	if band {
		decls = append(decls, "(declare-fun tg_band (Int Int) Int)")
	}
	if shift {
		decls = append(decls, pow2Def())
	}
	keys := make([]string, 0, len(pairs))
	for k := range pairs {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool { return IDLess(keys[i], keys[j]) })
	for _, k := range keys {
		p := pairs[k]
		facts = append(facts, bandFacts(p[0], p[1])...)
	}
	return decls, facts
}

// mentions reports whether t has a free variable in bound.
func mentions(t Term, bound map[string]bool) bool {
	if len(bound) == 0 {
		return false
	}
	free := map[string]*Var{}
	FreeVars(t, free)
	for id := range free {
		if bound[id] {
			return true
		}
	}
	return false
}

// evalBit computes a bitwise or wrap operator for Eval (int64, as C does).
func evalBit(op string, a []int64) (int64, bool) {
	if op == "wrap_u64" {
		if a[0] < 0 {
			return 0, false // past int64: Eval does not compute it
		}
		return a[0], true
	}
	if IsWrapOp(op) {
		if c, ok := Wrap(op, IntC{a[0]}).(IntC); ok {
			return c.V, true
		}
		return 0, false
	}
	if op == "~" {
		return ^a[0], true
	}
	if len(a) != 2 {
		return 0, false
	}
	x, y := a[0], a[1]
	switch op {
	case "&":
		return x & y, true
	case "|":
		return x | y, true
	case "^":
		return x ^ y, true
	case "<<", ">>", ">>>":
		if y < 0 || y >= 64 {
			return 0, false
		}
		switch op {
		case "<<":
			return int64(uint64(x) << uint(y)), true
		case ">>>":
			if y == 0 {
				return x, true
			}
			return int64(uint64(x) >> uint(y)), true
		}
		return x >> uint(y), true
	}
	return 0, false
}
