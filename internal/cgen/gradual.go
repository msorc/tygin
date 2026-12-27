package cgen

import (
	"fmt"
	"math/big"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// Runtime checks (gradual verification, docs/language/gradual.md). The
// generated C has none, except where the program asks: the checked
// operations try_get/try_set/try_div, and the indices, divisors,
// 'match'es, overflows, shift amounts and callee preconditions the
// checker marked (RTCheck, RTOverflow, RTShift, ReqChecks) in checked
// and trusted fns because their proofs failed. A failed check prints where and why and
// stops the program with exit status 4.
//
// A hardened build (--hardened) also tests what the checker proved and
// marked RTProved, or ReqCheck.Proved. The C is that of a check whose
// proof failed; the message has one more line (tl_proved). Such a test
// is not an effect in order.go: no run of a correct program sees it.

// checkC is the support code for failed checks. tl_stop goes through
// tlrt_fatal when the program has the task runtime (flushes the task
// output buffers, one exit; it does not return, so msg may be a local).
const checkC = `
static _Noreturn void tl_check_stop(const char *msg) { tl_stop(4, msg); }
`

// checkProvedC is checkC in a hardened build: tl_proved(), called before
// the function of a failed check, says that the check was proved.
const checkProvedC = `
static __thread bool tl_was_proved;
static TL_COLD void tl_proved(void) { tl_was_proved = true; }
static _Noreturn void tl_check_stop(const char *msg) {
	char all[2048];
	if (!tl_was_proved) tl_stop(4, msg);
	snprintf(all, sizeof all, "%s` + provedNote + `\n", msg);
	tl_stop(4, all);
}
`

// provedNote is the line a hardened build adds to a failed check that
// the checker had proved (tests/fuzz/run.go looks for its start).
const provedNote = "tygin: the checker had proved this. Either a contract taken on trust is false ('tygin audit' lists them) or the checker has a bug: please report it"

// proved is the C put before the call of a failed check's function: a
// note that the checker had proved it, or nothing if its proof failed.
func (g *gen) proved(failed bool) string {
	if failed {
		return ""
	}
	g.provedChecks = true
	return "tl_proved(), "
}

const checkCommon = `
static _Noreturn TL_COLD void tl_check_index(const char *at, int64_t i, int64_t n) {
	char msg[512];
	snprintf(msg, sizeof msg, "tygin: runtime check failed at %s: index %" PRId64 " is out of bounds for length %" PRId64 "\n", at, i, n);
	tl_check_stop(msg);
}
static _Noreturn TL_COLD void tl_check_range(const char *at, int64_t i, int64_t j, int64_t n) {
	char msg[512];
	snprintf(msg, sizeof msg, "tygin: runtime check failed at %s: %" PRId64 "..%" PRId64 " is not a range of an array of length %" PRId64 "\n", at, i, j, n);
	tl_check_stop(msg);
}
static _Noreturn TL_COLD void tl_check_div(const char *at) {
	char msg[512];
	snprintf(msg, sizeof msg, "tygin: runtime check failed at %s: division by zero\n", at);
	tl_check_stop(msg);
}
static _Noreturn TL_COLD void tl_abort(const char *at, const char *why) {
	char msg[1024];
	snprintf(msg, sizeof msg, "tygin: aborted at %s: %s\n", at, why);
	tl_check_stop(msg);
}
static _Noreturn TL_COLD void tl_todo(const char *at, const char *why) {
	char msg[512];
	snprintf(msg, sizeof msg, "tygin: todo at %s: %s\n", at, why);
	tl_check_stop(msg);
}
static _Noreturn TL_COLD void tl_check_shift(const char *at, int64_t k) {
	char msg[512];
	snprintf(msg, sizeof msg, "tygin: runtime check failed at %s: shift amount %" PRId64 " is out of range (0..63)\n", at, k);
	tl_check_stop(msg);
}
/* Appends ", name = value" (or "name = value" first) to b. */
static void tl_req_val(char *b, size_t n, const char *name, __int128 v, int isbool) {
	size_t k = __builtin_strlen(b);
	char d[48];
	int m = 0;
	unsigned __int128 u = v < 0 ? -(unsigned __int128)v : (unsigned __int128)v;
	if (isbool) { snprintf(b + k, n - k, "%s%s = %s", k ? ", " : "", name, v ? "true" : "false"); return; }
	do d[m++] = (char)('0' + (int)(u % 10)); while (u /= 10);
	if (v < 0) d[m++] = '-';
	char s[48];
	for (int i = 0; i < m; i++) s[i] = d[m - 1 - i];
	s[m] = 0;
	snprintf(b + k, n - k, "%s%s = %s", k ? ", " : "", name, s);
}
/* The n named values a failed precondition reads follow: name, value
   (__int128), is it a bool. */
static _Noreturn TL_COLD void tl_check_requires(const char *at, const char *what, int n, ...) {
	char msg[1536], vals[512];
	vals[0] = 0;
	va_list ap;
	va_start(ap, n);
	for (int i = 0; i < n; i++) {
		const char *name = va_arg(ap, const char *);
		__int128 v = va_arg(ap, __int128);
		tl_req_val(vals, sizeof vals, name, v, va_arg(ap, int));
	}
	va_end(ap);
	if (vals[0]) snprintf(msg, sizeof msg, "tygin: runtime check failed at %s: %s (%s)\n", at, what, vals);
	else snprintf(msg, sizeof msg, "tygin: runtime check failed at %s: %s\n", at, what);
	tl_check_stop(msg);
}
static _Noreturn TL_COLD void tl_check_overflow(const char *at, const char *what) {
	char msg[512];
	snprintf(msg, sizeof msg, "tygin: runtime check failed at %s: %s\n", at, what);
	tl_check_stop(msg);
}
static _Noreturn TL_COLD void tl_check_fit(const char *at, const char *what, const char *v, const char *ty) {
	char msg[512];
	snprintf(msg, sizeof msg, "tygin: runtime check failed at %s: %s%s does not fit in %s\n", at, what, v, ty);
	tl_check_stop(msg);
}
static _Noreturn TL_COLD void tl_check_match(const char *at, const char *variant) {
	char msg[512];
	snprintf(msg, sizeof msg, "tygin: runtime check failed at %s: no arm of this 'match' covers '%s'\n", at, variant);
	tl_check_stop(msg);
}
static _Noreturn TL_COLD void tl_check_fit_int(const char *at, const char *what, int64_t v, const char *ty) {
	char b[24];
	snprintf(b, sizeof b, "%" PRId64, v);
	tl_check_fit(at, what, b, ty);
}
static _Noreturn TL_COLD void tl_check_fit_u64(const char *at, const char *what, uint64_t v, const char *ty) {
	char b[24];
	snprintf(b, sizeof b, "%" PRIu64, v);
	tl_check_fit(at, what, b, ty);
}
`

const checkFitI128 = `static _Noreturn TL_COLD void tl_check_fit_i128(const char *at, const char *what, tl_i128 v, const char *ty) {
	char b[48];
	tl_i128_fmt(b, v);
	tl_check_fit(at, what, b, ty);
}
`

func (g *gen) checkSupport() string {
	if !g.checks {
		return ""
	}
	stop := checkC
	if g.provedChecks {
		stop = checkProvedC
	}
	if g.i128 {
		return stop + checkCommon + checkFitI128
	}
	return stop + checkCommon
}

// stopsProgram are the built-ins that do not return.
var stopsProgram = map[string]bool{"abort": true, "todo": true, "exit": true}

// stopCall emits abort, todo or exit. Where the checker gave it a type
// (check/stop.go), the C expression has that type, and no value: it is
// never reached.
func (g *gen) stopCall(e *syntax.CallE, args []string) string {
	var stop string
	switch {
	case e.Name == "exit" && g.tests:
		g.expects = true
		stop = fmt.Sprintf("tl_expect_exit(%s, %s)", g.at(e.Pos), args[0])
	case e.Name == "exit":
		stop = fmt.Sprintf("tl_stop((int)(%s), \"\")", args[0])
	case e.Name == "todo":
		g.checks = true
		stop = fmt.Sprintf("tl_todo(%s, %s)", g.at(e.Pos), g.cstr(e.Args[0], args[0]))
	default:
		g.checks = true
		stop = fmt.Sprintf("tl_abort(%s, %s)", g.at(e.Pos), g.cstr(e.Args[0], args[0]))
	}
	if e.RT == nil || e.RT.Kind == syntax.RUnit {
		return "({ " + stop + "; (tl_unit)0; })"
	}
	g.counter++
	return fmt.Sprintf("({ %s; %s nv_%d; nv_%d; })", stop, g.ctype(e.RT), g.counter, g.counter)
}

// at renders a position for a runtime check message: path:line:col.
func (g *gen) at(p diag.Pos) string {
	f := p.File
	if f == "" {
		f = g.root
	}
	if f == "" {
		f = "main"
	}
	return cstring(fmt.Sprintf("%s:%d:%d", f, p.Line, p.Col))
}

// checkedIndex is a[i] with a bounds test.
func (g *gen) checkedIndex(e *syntax.IndexE) string {
	g.checks = true
	g.counter++
	n := g.counter
	return fmt.Sprintf("({ __typeof__(%s) ca_%d = %s; int64_t ci_%d = %s; if ((uint64_t)ci_%d >= (uint64_t)ca_%d.len) %stl_check_index(%s, ci_%d, ca_%d.len); ca_%d.data[ci_%d]; })",
		g.expr(e.Arr), n, g.expr(e.Arr), n, g.expr(e.Idx), n, n, g.proved(e.RTCheck), g.at(e.Idx.Info().Pos), n, n, n, n)
}

// lvalue is a place written by 'x.f = v': a local record, a field of
// one, or an element of an array (in its buffer, so the write stays
// when the array struct is a copy). A checked index takes the
// element's address after its bounds test.
func (g *gen) lvalue(e syntax.Expr) string {
	switch e := e.(type) {
	case *syntax.FieldE:
		if rt := e.X.Info().RT; rt != nil && rt.Kind == syntax.RTup {
			return fmt.Sprintf("(%s).f%s", g.lvalue(e.X), e.Field) // t.0 = v
		}
		return fmt.Sprintf("(%s).%s", g.lvalue(e.X), g.field(e))
	case *syntax.IndexE:
		if e.RTCheck || e.RTProved {
			g.checks = true
			g.counter++
			n := g.counter
			return fmt.Sprintf("(*({ __typeof__(%s) ca_%d = %s; int64_t ci_%d = %s; if ((uint64_t)ci_%d >= (uint64_t)ca_%d.len) %stl_check_index(%s, ci_%d, ca_%d.len); &ca_%d.data[ci_%d]; }))",
				g.expr(e.Arr), n, g.expr(e.Arr), n, g.expr(e.Idx), n, n, g.proved(e.RTCheck), g.at(e.Idx.Info().Pos), n, n, n, n)
		}
		return fmt.Sprintf("%s.data[%s]", g.expr(e.Arr), g.expr(e.Idx))
	}
	return g.expr(e)
}

// checkedStore is a[i] = v with a bounds test (index before value, as
// in the unchecked store's evaluation by the checker).
func (g *gen) checkedStore(b *strings.Builder, s *syntax.AssignIdxS) {
	g.checks = true
	g.counter++
	n := g.counter
	fmt.Fprintf(b, "{ __typeof__(%s) ca_%d = %s; int64_t ci_%d = %s; if ((uint64_t)ci_%d >= (uint64_t)ca_%d.len) %stl_check_index(%s, ci_%d, ca_%d.len); ca_%d.data[ci_%d] = %s; } ",
		g.expr(s.Arr), n, g.expr(s.Arr), n, g.expr(s.Idx), n, n, g.proved(s.RTCheck), g.at(s.Idx.Info().Pos), n, n, n, n, g.expr(s.Val))
}

// checkedDiv is l / r or l % r with a zero test of the divisor (if
// RTCheck or RTProved) and a test of the one quotient out of range, MIN / -1 (if
// RTOverflow).
func (g *gen) checkedDiv(e *syntax.BinE) string {
	g.checks = true
	g.counter++
	n := g.counter
	ct, op, min, width := "int64_t", fmt.Sprintf("cl_%d %s cr_%d", n, e.Op, n), "INT64_MIN", "int64"
	switch {
	case e.RT.Kind == syntax.RU64:
		ct = "uint64_t"
	case isI128(e.RT):
		ct, op = g.ctype(e.RT), fmt.Sprintf("%s(cl_%d, cr_%d)", i128Ops[e.Op], n, n)
		min, width = "((tl_i128)((tl_u128)1 << 127))", "i128"
	}
	test := ""
	if e.RTCheck || e.RTProved {
		test = fmt.Sprintf("if (cr_%d == 0) %stl_check_div(%s); ", n, g.proved(e.RTCheck), g.at(e.R.Info().Pos))
	}
	if e.RTOverflow && ct != "uint64_t" {
		test += fmt.Sprintf("if (cr_%d == -1 && cl_%d == %s) tl_check_overflow(%s, %s); ", n, n, min, g.at(e.Pos),
			cstring(fmt.Sprintf("this '%s' overflows %s", e.Op, width)))
	}
	return fmt.Sprintf("({ %s cl_%d = %s; %s cr_%d = %s; %s%s; })",
		ct, n, g.expr(e.L), ct, n, g.expr(e.R), test, op)
}

// overflowWidth names the C type and the Tygin type of a checked
// arithmetic operator's result.
func (g *gen) overflowWidth(rt *syntax.RType) (ct, name string) {
	switch {
	case rt != nil && rt.Kind == syntax.RU64:
		return "uint64_t", "u64"
	case isI128(rt):
		return g.ctype(rt), "i128"
	}
	return "int64_t", "int64"
}

// checkedArith is l + r, l - r, l * r or l << k (ints, u64 or i128)
// with an overflow test: the checker could not prove the mathematical
// result in range (check/gradual.go), so the program stops (status 4)
// where it is not, and otherwise the result is that mathematical value.
// Operands are evaluated once, left to right. + - * use the compiler's
// __builtin_*_overflow, exact for every width; x << k (k in 0..63,
// proved or tested first) fits when x is within the type's range
// shifted right by k.
func (g *gen) checkedArith(e *syntax.BinE) string {
	if e.Op == "/" || e.Op == "%" {
		return g.checkedDiv(e)
	}
	g.checks = true
	g.counter++
	n := g.counter
	ct, width := g.overflowWidth(e.RT)
	what := fmt.Sprintf("this '%s' overflows %s", e.Op, width)
	if width == "u64" && e.Op == "-" {
		what = "this '-' goes below 0: a u64 has no negative values"
	}
	at := g.at(e.Pos)
	if e.Op == "<<" {
		k := fmt.Sprintf("({ int64_t ck_%d = (int64_t)(%s); if ((uint64_t)ck_%d > 63) tl_check_shift(%s, ck_%d); ck_%d; })",
			n, g.expr(e.R), n, g.at(e.R.Info().Pos), n, n)
		if !e.RTShift {
			k = fmt.Sprintf("(int64_t)(%s)", g.expr(e.R))
		}
		if width == "u64" {
			return fmt.Sprintf("({ uint64_t cl_%d = %s; int64_t cr_%d = %s; if (cl_%d > (UINT64_MAX >> cr_%d)) tl_check_overflow(%s, %s); cl_%d << cr_%d; })",
				n, g.expr(e.L), n, k, n, n, at, cstring(what), n, n)
		}
		return fmt.Sprintf("({ int64_t cl_%d = %s; int64_t cr_%d = %s; if (cl_%d > (INT64_MAX >> cr_%d) || cl_%d < (INT64_MIN >> cr_%d)) tl_check_overflow(%s, %s); (int64_t)((uint64_t)cl_%d << cr_%d); })",
			n, g.expr(e.L), n, k, n, n, n, n, at, cstring(what), n, n)
	}
	fn := map[string]string{"+": "__builtin_add_overflow", "-": "__builtin_sub_overflow", "*": "__builtin_mul_overflow"}[e.Op]
	return fmt.Sprintf("({ %s cl_%d = %s; %s cr_%d = %s; %s cv_%d; if (%s(cl_%d, cr_%d, &cv_%d)) tl_check_overflow(%s, %s); cv_%d; })",
		ct, n, g.expr(e.L), ct, n, g.expr(e.R), ct, n, fn, n, n, n, at, cstring(what), n)
}

// checkedNeg is -x (an int or an i128) with an overflow test: -MIN does
// not fit.
func (g *gen) checkedNeg(e *syntax.UnE) string {
	g.checks = true
	g.counter++
	n := g.counter
	ct, width := g.overflowWidth(e.RT)
	return fmt.Sprintf("({ %s cx_%d = %s; %s cv_%d; if (__builtin_sub_overflow((%s)0, cx_%d, &cv_%d)) tl_check_overflow(%s, %s); cv_%d; })",
		ct, n, g.expr(e.X), ct, n, ct, n, n, g.at(e.Pos), cstring("this '-' overflows "+width), n)
}

// checkedShift is x << k or x >> k (ints or u64) whose amount k the
// checker could not prove in 0..63: tested first.
func (g *gen) checkedShift(e *syntax.BinE) string {
	g.checks = true
	g.counter++
	n := g.counter
	ct, _ := g.overflowWidth(e.RT)
	x, k := fmt.Sprintf("cl_%d", n), fmt.Sprintf("ck_%d", n)
	var op string
	switch {
	case ct == "uint64_t" && e.Op == ">>>":
		op = fmt.Sprintf("%s >> %s", x, k) // logical already on u64
	case ct == "uint64_t":
		op = fmt.Sprintf("%s %s %s", x, e.Op, k)
	case e.Op == ">>>":
		op = fmt.Sprintf("(int64_t)((uint64_t)%s >> %s)", x, k)
	case e.Op == "<<":
		op = fmt.Sprintf("(int64_t)((uint64_t)%s << %s)", x, k)
	default:
		op = fmt.Sprintf("%s < 0 ? ~(~%s >> %s) : %s >> %s", x, x, k, x, k)
	}
	return fmt.Sprintf("({ %s %s = %s; int64_t %s = (int64_t)(%s); if ((uint64_t)%s > 63) tl_check_shift(%s, %s); %s; })",
		ct, x, g.expr(e.L), k, g.expr(e.R), k, g.at(e.R.Info().Pos), k, op)
}

// gradualCall emits try_get, try_set and try_div ("" for other calls).
func (g *gen) gradualCall(e *syntax.CallE, args []string) string {
	switch e.Name {
	case "try_get":
		g.counter++
		n := g.counter
		id := cid(e.RT.Name)
		return fmt.Sprintf("({ __typeof__(%s) ga_%d = %s; int64_t gi_%d = %s; (uint64_t)gi_%d < (uint64_t)ga_%d.len ? "+
			"(tl_enum_%s){ .tag = 1, .u.v_Just = { .f_value = ga_%d.data[gi_%d] } } : (tl_enum_%s){ .tag = 0 }; })",
			args[0], n, args[0], n, args[1], n, n, id, n, n, id)
	case "try_set":
		g.counter++
		n := g.counter
		return fmt.Sprintf("({ __typeof__(%s) ga_%d = %s; int64_t gi_%d = %s; __typeof__(ga_%d.data[0]) gv_%d = %s; bool ok_%d = (uint64_t)gi_%d < (uint64_t)ga_%d.len; if (ok_%d) ga_%d.data[gi_%d] = gv_%d; ok_%d; })",
			args[0], n, args[0], n, args[1], n, n, args[2], n, n, n, n, n, n, n, n)
	case "try_div":
		g.counter++
		n := g.counter
		id := cid(e.RT.Name)
		return fmt.Sprintf("({ int64_t gl_%d = %s; int64_t gr_%d = %s; gr_%d == 0 || (gr_%d == -1 && gl_%d == INT64_MIN) ? (tl_enum_%s){ .tag = 0 } : "+
			"(tl_enum_%s){ .tag = 1, .u.v_Just = { .f_value = gl_%d / gr_%d } }; })",
			n, args[0], n, args[1], n, n, n, id, id, n, n)
	}
	return ""
}

// reqCheckedCall is the call e with preconditions to test, which the
// checker could not prove or a hardened build tests anyway (e.ReqChecks): the arguments are evaluated once, left to
// right, into temporaries, each condition is tested on them, and then
// the call is made with the temporaries.
func (g *gen) reqCheckedCall(e *syntax.CallE, args []string, prts []*syntax.RType) string {
	g.checks = true
	var b strings.Builder
	b.WriteString("({ ")
	vals := make([]string, len(args))
	for i, a := range args {
		g.counter++
		tmp := fmt.Sprintf("q_%d", g.counter)
		fmt.Fprintf(&b, "__auto_type %s = %s; ", tmp, a)
		args[i] = tmp
		vals[i] = tmp
		if i < len(prts) && prts[i] != nil && prts[i].Ref {
			vals[i] = "(*" + tmp + ")" // a borrowed record: a pointer
		}
	}
	for _, rc := range e.ReqChecks {
		fmt.Fprintf(&b, "if (!(%s)) %stl_check_requires(%s, %s, %s); ",
			g.checkTerm(rc.Cond, vals), g.proved(!rc.Proved), g.at(rc.Pos), cstring(rc.Msg), g.reqValues(rc.Cond, vals))
	}
	fmt.Fprintf(&b, "%s; })", g.callArgs(e, args))
	return b.String()
}

// checkTerm is the C for a condition the checker made (syntax.CheckTerm)
// over argument values vals. Integers are computed in __int128: the
// checker admitted the term only if every intermediate value fits.
func (g *gen) checkTerm(t *syntax.CheckTerm, vals []string) string {
	a := func(i int) string { return g.checkTerm(t.Args[i], vals) }
	switch t.Op {
	case "int":
		v, _ := new(big.Int).SetString(t.Val, 10)
		if v.IsInt64() {
			return fmt.Sprintf("((__int128)INT64_C(%d))", v.Int64())
		}
		mask := new(big.Int).SetUint64(1<<64 - 1)
		u := new(big.Int).Set(v)
		if u.Sign() < 0 {
			u.Add(u, new(big.Int).Lsh(big.NewInt(1), 128)) // two's complement
		}
		lo := new(big.Int).And(u, mask)
		hi := new(big.Int).And(new(big.Int).Rsh(u, 64), mask)
		return fmt.Sprintf("((__int128)((unsigned __int128)UINT64_C(0x%x) << 64 | UINT64_C(0x%x)))", hi, lo)
	case "bool":
		return t.Val
	case "argc":
		return "((__int128)tl_argc)"
	case "arg":
		x := vals[t.Arg]
		for _, f := range t.Path {
			x = fmt.Sprintf("(%s).%s", x, f)
		}
		switch t.Get {
		case "len":
			return fmt.Sprintf("((__int128)(%s).len)", x)
		case "tag":
			return fmt.Sprintf("((__int128)(%s).tag)", x)
		case "bool":
			return fmt.Sprintf("((bool)(%s))", x)
		}
		return fmt.Sprintf("((__int128)(%s))", x)
	case "neg":
		return fmt.Sprintf("(-%s)", a(0))
	case "!":
		return fmt.Sprintf("(!%s)", a(0))
	case "ite":
		return fmt.Sprintf("(%s ? %s : %s)", a(0), a(1), a(2))
	case "==>":
		return fmt.Sprintf("(!%s || %s)", a(0), a(1))
	}
	return fmt.Sprintf("(%s %s %s)", a(0), t.Op, a(1))
}

// checkedFit is the value of e, an int stored in the fixed-width type w
// that the checker could not prove it fits (Node.RTFit), with a range
// test.
func (g *gen) checkedFit(e syntax.Expr, w string) string {
	g.checks = true
	g.counter++
	n := g.counter
	lo, hi, _, _ := syntax.FixedRange(w)
	v := fmt.Sprintf("cf_%d", n)
	return fmt.Sprintf("({ int64_t %s = %s; if (%s < INT64_C(%d) || %s > INT64_C(%d)) tl_check_fit_int(%s, \"value \", %s, %s); %s; })",
		v, g.expr0(e), v, lo, v, hi, g.at(e.Info().Pos), v, cstring(w), v)
}

// checkedConv is the conversion e (to_u8(x), ..., to_u64(x), to_int(x))
// whose argument the checker could not prove to fit: the argument is
// evaluated once, tested, and then converted.
func (g *gen) checkedConv(e *syntax.CallE, args []string) string {
	g.checks = true
	g.counter++
	n := g.counter
	q := fmt.Sprintf("cq_%d", n)
	rt := e.Args[0].Info().RT
	target := strings.TrimPrefix(e.Name, "to_")
	var bad, kind string // kind: tl_check_fit_KIND prints the value
	switch {
	case rt.Kind == syntax.RU64: // to_int
		bad = fmt.Sprintf("%s > (uint64_t)INT64_MAX", q)
		kind = "u64"
		target = "int"
	case isI128(rt):
		g.i128 = true
		if target == "u64" {
			bad = fmt.Sprintf("%s < 0 || %s > (tl_i128)UINT64_MAX", q, q)
		} else {
			bad = fmt.Sprintf("%s < (tl_i128)INT64_MIN || %s > (tl_i128)INT64_MAX", q, q)
			target = "int"
		}
		kind = "i128"
	default: // an int
		kind = "int"
		if lo, hi, _, ok := syntax.FixedRange(target); ok {
			bad = fmt.Sprintf("%s < INT64_C(%d) || %s > INT64_C(%d)", q, lo, q, hi)
		} else { // to_u64
			bad = fmt.Sprintf("%s < 0", q)
		}
	}
	return fmt.Sprintf("({ __auto_type %s = %s; if (%s) tl_check_fit_%s(%s, %s, %s, %s); %s; })",
		q, args[0], bad, kind, g.at(e.Pos), cstring(e.Name+"(...): "), q, cstring(target), g.callArgs(e, []string{q}))
}

// reqValues is the last arguments of tl_check_requires: the number of
// named argument values the failed condition mentions, then each one's
// name, value and whether it is a bool (shown as "i = 5, j = 3").
func (g *gen) reqValues(t *syntax.CheckTerm, vals []string) string {
	var b strings.Builder
	n := 0
	seen := map[string]bool{}
	var walk func(*syntax.CheckTerm)
	walk = func(t *syntax.CheckTerm) {
		if t.Op == "arg" && t.Label != "" && (t.Get == "val" || t.Get == "bool" || t.Get == "len") && !seen[t.Label] {
			seen[t.Label] = true
			isb := 0
			if t.Get == "bool" {
				isb = 1
			}
			n++
			fmt.Fprintf(&b, ", %s, (__int128)(%s), %d", cstring(t.Label), g.checkTerm(t, vals), isb)
		}
		for _, a := range t.Args {
			walk(a)
		}
	}
	walk(t)
	return fmt.Sprint(n) + b.String()
}
