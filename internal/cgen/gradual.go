package cgen

import (
	"fmt"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/syntax"
)

// Runtime checks (gradual verification, docs/language/gradual.md). The
// generated C has none, except where the program asks: the checked
// operations try_get/try_set/try_div, and the indices, divisors and
// 'match'es the checker marked (RTCheck) in checked and trusted fns
// because their proofs failed. A failed check prints where and why and
// stops the program with exit status 4.

// checkC is the support code for failed checks, without the runtime.
const checkC = `
static _Noreturn void tl_check_stop(const char *msg) {
	fflush(stdout);
	fputs(msg, stderr);
	exit(4);
}
`

// checkTasks: with the runtime, through tlrt_fatal (flushes the task
// output buffers, one exit).
const checkTasks = `
static _Noreturn void tl_check_stop(const char *msg) {
	static char copy[512];
	snprintf(copy, sizeof copy, "%s", msg);
	tlrt_fatal(4, copy);
}
`

const checkCommon = `
static _Noreturn void tl_check_index(const char *at, int64_t i, int64_t n) {
	char msg[512];
	snprintf(msg, sizeof msg, "tygin: runtime check failed at %s: index %" PRId64 " is out of bounds for length %" PRId64 "\n", at, i, n);
	tl_check_stop(msg);
}
static _Noreturn void tl_check_div(const char *at) {
	char msg[512];
	snprintf(msg, sizeof msg, "tygin: runtime check failed at %s: division by zero\n", at);
	tl_check_stop(msg);
}
static _Noreturn void tl_abort(const char *why) {
	char msg[512];
	snprintf(msg, sizeof msg, "tygin: aborted: %s\n", why);
	tl_check_stop(msg);
}
static _Noreturn void tl_check_match(const char *at, const char *variant) {
	char msg[512];
	snprintf(msg, sizeof msg, "tygin: runtime check failed at %s: no arm of this 'match' covers '%s'\n", at, variant);
	tl_check_stop(msg);
}
`

func (g *gen) checkSupport() string {
	if !g.checks {
		return ""
	}
	if g.threads {
		return checkTasks + checkCommon
	}
	return checkC + checkCommon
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
	return fmt.Sprintf("({ __typeof__(%s) ca_%d = %s; int64_t ci_%d = %s; if ((uint64_t)ci_%d >= (uint64_t)ca_%d.len) tl_check_index(%s, ci_%d, ca_%d.len); ca_%d.data[ci_%d]; })",
		g.expr(e.Arr), n, g.expr(e.Arr), n, g.expr(e.Idx), n, n, g.at(e.Idx.Info().Pos), n, n, n, n)
}

// lvalue is a place written by 'x.f = v': a local record, a field of
// one, or an element of an array (in its buffer, so the write stays
// when the array struct is a copy). A checked index takes the
// element's address after its bounds test.
func (g *gen) lvalue(e syntax.Expr) string {
	switch e := e.(type) {
	case *syntax.FieldE:
		return fmt.Sprintf("(%s).%s", g.lvalue(e.X), e.Field)
	case *syntax.IndexE:
		if e.RTCheck {
			g.checks = true
			g.counter++
			n := g.counter
			return fmt.Sprintf("(*({ __typeof__(%s) ca_%d = %s; int64_t ci_%d = %s; if ((uint64_t)ci_%d >= (uint64_t)ca_%d.len) tl_check_index(%s, ci_%d, ca_%d.len); &ca_%d.data[ci_%d]; }))",
				g.expr(e.Arr), n, g.expr(e.Arr), n, g.expr(e.Idx), n, n, g.at(e.Idx.Info().Pos), n, n, n, n)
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
	fmt.Fprintf(b, "{ __typeof__(%s) ca_%d = %s; int64_t ci_%d = %s; if ((uint64_t)ci_%d >= (uint64_t)ca_%d.len) tl_check_index(%s, ci_%d, ca_%d.len); ca_%d.data[ci_%d] = %s; } ",
		g.expr(s.Arr), n, g.expr(s.Arr), n, g.expr(s.Idx), n, n, g.at(s.Idx.Info().Pos), n, n, n, n, g.expr(s.Val))
}

// checkedDiv is l / r or l % r with a zero test of the divisor.
func (g *gen) checkedDiv(e *syntax.BinE) string {
	g.checks = true
	g.counter++
	n := g.counter
	ct, op := "int64_t", fmt.Sprintf("cl_%d %s cr_%d", n, e.Op, n)
	switch {
	case e.RT.Kind == syntax.RU64:
		ct = "uint64_t"
	case isI128(e.RT):
		ct, op = g.ctype(e.RT), fmt.Sprintf("%s(cl_%d, cr_%d)", i128Ops[e.Op], n, n)
	}
	return fmt.Sprintf("({ %s cl_%d = %s; %s cr_%d = %s; if (cr_%d == 0) tl_check_div(%s); %s; })",
		ct, n, g.expr(e.L), ct, n, g.expr(e.R), n, g.at(e.R.Info().Pos), op)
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
