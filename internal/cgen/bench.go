package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Benchmarks (docs/tooling.md, "Benchmarks"). 'tygin bench' generates
// the program with GenerateBench: the root file's 'bench fn's are
// compiled in and C main calls tl_testmain (named like the test entry),
// which finds the benchmark named by argv[1] and times it for about
// argv[2] milliseconds. The harness calibrates the iteration count the
// way Go's testing does: run 1, then grow n by the predicted ratio until
// one batch of n calls takes at least the budget. It reports one line on
// stderr, "TYGIN-BENCH <name> <n> <total ns>", which the CLI formats;
// whatever the benchmark prints goes to stdout and is shown only with -v.

// benchMain is the dispatcher: one 'if' per benchmark of the root file.
func (g *gen) benchMain(prog *syntax.Program) string {
	var b strings.Builder
	runs := g.testRuns(prog, &b)
	b.WriteString("\nstatic tl_unit tl_testmain(void) {\n\tconst char *want = tl_argc > 1 ? tl_argv[1] : \"\";\n")
	b.WriteString("\tint64_t budget_ms = tl_argc > 2 ? atoll(tl_argv[2]) : 1000;\n")
	for _, d := range prog.Decls {
		if d.Bench && d.Pos.File == "" && d.Kind == syntax.KFn {
			fmt.Fprintf(&b, "\tif (!strcmp(want, %s)) { tl_bench_run(%s, %s, budget_ms); return 0; }\n", cstring(d.Name), cstring(d.Name), runs[d])
		}
	}
	b.WriteString("\tfprintf(stderr, \"tygin: no benchmark named '%s'\\n\", want);\n\ttl_exit(2);\n}\n")
	return b.String()
}

// benchSupport is the timing harness, added in bench mode only.
func (g *gen) benchSupport() string {
	if !g.bench {
		return ""
	}
	return benchC
}

const benchC = `
#include <string.h>
static int64_t tl_bench_ns(void) {
	struct timespec ts;
	clock_gettime(CLOCK_MONOTONIC, &ts);
	return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}
static void tl_bench_run(const char *name, tl_unit (*f)(void), int64_t budget_ms) {
	int64_t budget = budget_ms * 1000000;
	int64_t n = 1, dt = 0;
	f(); /* warm-up: caches, lazily started runtime */
	for (;;) {
		int64_t t0 = tl_bench_ns();
		for (int64_t i = 0; i < n; i++) f();
		dt = tl_bench_ns() - t0;
		if (dt >= budget || n >= 1000000000) break;
		/* predict the n that fills 1.2 * budget, grow at least 1.2x and at most 100x */
		int64_t next = dt > 0 ? (int64_t)((double)n * (double)budget * 1.2 / (double)dt) : n * 100;
		if (next < n + n / 5 + 1) next = n + n / 5 + 1;
		if (next > n * 100) next = n * 100;
		if (next > 1000000000) next = 1000000000;
		n = next;
	}
	fflush(stdout);
	fprintf(stderr, "TYGIN-BENCH %s %" PRId64 " %" PRId64 "\n", name, n, dt);
}
`
