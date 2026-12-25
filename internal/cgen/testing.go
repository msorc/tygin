package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/syntax"
)

// Tests (docs/tooling.md, "Testing"). 'tygin test' generates the program
// with GenerateTests: the tests of the root file are compiled in, and C
// main calls tl_testmain, which runs the test named by the first
// argument (the CLI starts the binary once per test, so a test that
// crashes, deadlocks or fails an expectation ends only its own process).
// expect and expect_eq test at run time; a failure prints
// "test 'name' failed at file:line: ..." and exits with status 1.

var testBuiltins = map[string]bool{"expect": true, "expect_eq": true, "black_box": true}

// testMain is the dispatcher: one 'if' per test of the root file.
func (g *gen) testMain(prog *syntax.Program) string {
	g.expects = true // tl_test_name
	var b strings.Builder
	runs := g.testRuns(prog, &b)
	b.WriteString("\nstatic tl_unit tl_testmain(void) {\n\tconst char *want = tl_argc > 1 ? tl_argv[1] : \"\";\n")
	for _, d := range prog.Decls {
		if d.Test && !d.Bench && d.Pos.File == "" && d.Kind == syntax.KFn {
			fmt.Fprintf(&b, "\tif (!strcmp(want, %s)) { tl_test_name = %s; %s(); return 0; }\n", cstring(d.Name), cstring(d.Name), runs[d])
		}
	}
	b.WriteString("\tfprintf(stderr, \"tygin: no test named '%s'\\n\", want);\n\ttl_exit(2);\n}\n")
	return b.String()
}

// testRuns gives the C function that runs each test (or, in bench mode,
// benchmark) of the root file. For one that returns a result or an option
// it is a wrapper, written to b: Err or None fails the test with the
// error, and whatever was returned is freed.
func (g *gen) testRuns(prog *syntax.Program, b *strings.Builder) map[*syntax.FnDecl]string {
	runs := map[*syntax.FnDecl]string{}
	for _, d := range prog.Decls {
		if !d.Test || d.Bench != g.bench || d.Pos.File != "" || d.Kind != syntax.KFn {
			continue
		}
		runs[d] = cname(d)
		if d.Ret == nil {
			continue
		}
		g.expects = true // tl_expect_stop
		runs[d] = "tl_run_" + cname(d)
		t := d.Ret.Tys[0].(*syntax.TNamed)
		acc := "."
		if g.boxed[t.Name] {
			acc = "->"
		}
		fmt.Fprintf(b, "\nstatic tl_unit %s(void) {\n\t%s r = %s();\n", runs[d], g.retType(d), cname(d))
		for i, v := range g.edecls[t.Name].Variants {
			name := v.Name[strings.LastIndex(v.Name, ".")+1:]
			if name != "Err" && name != "None" {
				continue
			}
			fmt.Fprintf(b, "\tif (r%stag == %d) {\n", acc, i)
			shown := cstring("the test returned " + name)
			if d.ShowErr {
				g.showTup = true // tl_sb
				fmt.Fprintf(b, "\t\ttl_sb buf = {0, 0, 0}, *sb = &buf;\n\t\ttl_sb_str(sb, \"the test returned Err(\"); %s tl_sb_str(sb, \")\");\n",
					g.showStmt(v.Fields[0].Ty, fmt.Sprintf("r%su.v_%s.f_%s", acc, cid(v.Name), v.Fields[0].Name)))
				shown = "buf.p"
			}
			fmt.Fprintf(b, "\t\t%s\n\t\ttl_expect_stop(%s, %s);\n\t}\n", g.dropOf(t, "r"), g.at(d.Pos), shown)
		}
		fmt.Fprintf(b, "\t%s\n\treturn 0;\n}\n", g.dropOf(t, "r"))
	}
	return runs
}

// testCall emits expect(cond) and expect_eq(got, want).
func (g *gen) testCall(e *syntax.CallE, args []string) string {
	if e.Name == "black_box" {
		// An empty asm that "changes" the value: the optimizer must
		// compute x and cannot assume anything about the result.
		g.counter++
		return fmt.Sprintf("({ __typeof__(%s) bb_%d = %s; __asm__ volatile(\"\" : \"+m\"(bb_%d) : : \"memory\"); bb_%d; })", args[0], g.counter, args[0], g.counter, g.counter)
	}
	g.expects = true
	at := g.at(e.Pos)
	if e.Name == "expect" {
		return fmt.Sprintf("tl_expect(%s, %s, %s)", at, args[0], cstring(srcOf(e.Args[0])))
	}
	if rt := e.Args[0].Info().RT; g.structured(rt) {
		g.expectShown = true
		g.counter++
		n := g.counter
		return fmt.Sprintf("({ __typeof__(%s) ea_%d = %s; __typeof__(%s) eb_%d = %s; if (!%s) { char *eg_%d = %s; char *ew_%d = %s; tl_expect_shown(%s, eg_%d, ew_%d); } (tl_unit)0; })",
			args[0], n, args[0], args[1], n, args[1], g.eqCall(rt, fmt.Sprintf("ea_%d", n), fmt.Sprintf("eb_%d", n)), n, g.showString(rt, fmt.Sprintf("ea_%d", n)), n, g.showString(rt, fmt.Sprintf("eb_%d", n)), at, n, n)
	}
	switch rt := e.Args[0].Info().RT; rt.Kind {
	case syntax.REnum:
		names := "tl_names_" + cid(rt.Name)
		return fmt.Sprintf("tl_expect_enum(%s, (%s).tag, (%s).tag, %s)", at, args[0], args[1], names)
	case syntax.RBool:
		return fmt.Sprintf("tl_expect_bool(%s, %s, %s)", at, args[0], args[1])
	case syntax.RStr:
		return fmt.Sprintf("tl_expect_str(%s, %s, %s)", at, args[0], args[1])
	case syntax.RFloat:
		return fmt.Sprintf("tl_expect_float(%s, %s, %s)", at, args[0], args[1])
	case syntax.RF32:
		return fmt.Sprintf("tl_expect_f32(%s, %s, %s)", at, args[0], args[1])
	case syntax.RU64:
		return fmt.Sprintf("tl_expect_u64(%s, %s, %s)", at, args[0], args[1])
	case syntax.RI128:
		return fmt.Sprintf("tl_expect_i128(%s, %s, %s)", at, args[0], args[1])
	}
	return fmt.Sprintf("tl_expect_int(%s, %s, %s)", at, args[0], args[1])
}

func srcOf(e syntax.Expr) string {
	s := format.ExprString(e)
	if i := strings.IndexByte(s, '\n'); i >= 0 {
		s = s[:i] + " ..."
	}
	return s
}

func (g *gen) testSupport() string {
	if !g.expects {
		return ""
	}
	if g.threads {
		return testTasksC + testC + g.i128Expect()
	}
	return testPlainC + testC + g.i128Expect()
}

const testPlainC = `
#include <string.h>
static const char *tl_test_name = "";
static _Noreturn void tl_expect_stop(const char *at, const char *detail) {
	fflush(stdout);
	if (*tl_test_name) fprintf(stderr, "test '%s' failed at %s: %s\n", tl_test_name, at, detail);
	else fprintf(stderr, "expectation failed at %s: %s\n", at, detail);
	tl_exit(1);
}
`

const testTasksC = `
static const char *tl_test_name = "";
static _Noreturn void tl_expect_stop(const char *at, const char *detail) {
	static char msg[1024];
	if (*tl_test_name) snprintf(msg, sizeof msg, "test '%s' failed at %s: %s\n", tl_test_name, at, detail);
	else snprintf(msg, sizeof msg, "expectation failed at %s: %s\n", at, detail);
	tlrt_fatal(1, msg);
}
`

const testC = `
/* exit ends a test before it is done, so it fails it, also with status 0. */
static _Noreturn void tl_expect_exit(const char *at, int64_t code) {
	char d[64];
	snprintf(d, sizeof d, "exit(%" PRId64 ") called in a test", code);
	tl_expect_stop(at, d);
}
static tl_unit tl_expect(const char *at, int cond, const char *src) {
	if (!cond) {
		char d[512];
		snprintf(d, sizeof d, "expect(%s) is false", src);
		tl_expect_stop(at, d);
	}
	return 0;
}
static tl_unit tl_expect_int(const char *at, int64_t got, int64_t want) {
	if (got != want) {
		char d[128];
		snprintf(d, sizeof d, "expected %" PRId64 ", got %" PRId64, want, got);
		tl_expect_stop(at, d);
	}
	return 0;
}
static tl_unit tl_expect_u64(const char *at, uint64_t got, uint64_t want) {
	if (got != want) {
		char d[128];
		snprintf(d, sizeof d, "expected %" PRIu64 ", got %" PRIu64, want, got);
		tl_expect_stop(at, d);
	}
	return 0;
}
static tl_unit tl_expect_bool(const char *at, int got, int want) {
	if (!got != !want) {
		char d[64];
		snprintf(d, sizeof d, "expected %s, got %s", want ? "true" : "false", got ? "true" : "false");
		tl_expect_stop(at, d);
	}
	return 0;
}
static tl_unit tl_expect_f32(const char *at, float got, float want) {
	if (!(got == want)) {
		char d[128];
		snprintf(d, sizeof d, "expected %.9g, got %.9g", (double)want, (double)got);
		tl_expect_stop(at, d);
	}
	return 0;
}
static tl_unit tl_expect_float(const char *at, double got, double want) {
	if (!(got == want)) {
		char d[128];
		snprintf(d, sizeof d, "expected %.17g, got %.17g", want, got);
		tl_expect_stop(at, d);
	}
	return 0;
}
static tl_unit tl_expect_str(const char *at, const char *got, const char *want) {
	if (strcmp(got, want) != 0) {
		char d[512];
		snprintf(d, sizeof d, "expected \"%.200s\", got \"%.200s\"", want, got);
		tl_expect_stop(at, d);
	}
	return 0;
}
static tl_unit tl_expect_enum(const char *at, int32_t got, int32_t want, const char *const *names) {
	if (got != want) {
		char d[128];
		snprintf(d, sizeof d, "expected %s, got %s", names[want], names[got]);
		tl_expect_stop(at, d);
	}
	return 0;
}
`
