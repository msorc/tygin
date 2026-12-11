package cgen

import (
	"strconv"
	"strings"

	"github.com/misha/tygin/internal/syntax"
)

// Floats are C doubles. The checker proves nothing about them, and
// nothing about them needs a runtime check: IEEE arithmetic has no
// undefined behaviour, and the one conversion that would have some in C
// (double to int64 out of range, or NaN) goes through tl_to_int, which
// saturates and maps NaN to 0.

var floatBuiltins = map[string]bool{
	"to_float": true, "to_int": true, "sqrt": true, "floor": true, "ceil": true, "fabs": true,
}

// floatLit spells a float literal for C: shortest round-trip, always
// with a '.' or an exponent so that C reads a double.
func floatLit(v float64) string {
	s := strconv.FormatFloat(v, 'g', -1, 64)
	if !strings.ContainsAny(s, ".eEn") {
		s += ".0"
	}
	return s
}

// floatCall emits to_float, to_int and the math built-ins.
func (g *gen) floatCall(e *syntax.CallE, args []string) string {
	g.float = true
	switch e.Name {
	case "to_float":
		return "((double)(" + args[0] + "))"
	case "to_int":
		return "tl_to_int(" + args[0] + ")"
	}
	g.libm = true
	return "tl_" + e.Name + "(" + args[0] + ")"
}

// floatSupport is the C for floats, after the I/O built-ins. The
// marker TYGIN_LIBM tells the CLI to link with -lm.
func (g *gen) floatSupport() string {
	if !g.float {
		return ""
	}
	s := floatC
	if g.libm {
		s = "\n#include <math.h> /* TYGIN_LIBM */\n" + floatMath + s
	}
	if g.threads {
		return s + floatTasks
	}
	return s + floatPlain
}

const floatMath = `static double tl_sqrt(double x) { return sqrt(x); }
static double tl_floor(double x) { return floor(x); }
static double tl_ceil(double x) { return ceil(x); }
static double tl_fabs(double x) { return fabs(x); }
`

const floatC = `
/* to_int: truncates toward zero, saturates at the int64 range, NaN is 0. */
static int64_t tl_to_int(double x) {
	if (x != x) return 0;
	if (x >= 9223372036854775807.0) return INT64_MAX; /* 2^63 */
	if (x <= -9223372036854775808.0) return INT64_MIN;
	return (int64_t)x;
}
/* The shortest decimal that reads back as x; integral values get ".0". */
static int tl_float_fmt(char *b, size_t n, double x) {
	if (x != x) return snprintf(b, n, "nan");
	if (x == 1.0 / 0.0) return snprintf(b, n, "inf");
	if (x == -1.0 / 0.0) return snprintf(b, n, "-inf");
	int k = 0;
	for (int p = 1; p <= 17; p++) {
		k = snprintf(b, n, "%.*g", p, x);
		if (strtod(b, NULL) == x) break;
	}
	for (int i = 0; i < k; i++) {
		if (b[i] == 'e') {
			/* %g chose an exponent because x has fewer digits than its
			   magnitude: below 1e16 write all of them (100.0, not 1e+02). */
			int ex = atoi(b + i + 1);
			if (ex < 0 || ex >= 16) return k;
			k = snprintf(b, n, "%.*g", ex + 1, x);
			break;
		}
		if (b[i] == '.') return k;
	}
	return k + snprintf(b + k, n - (size_t)k, ".0");
}
`

const floatPlain = `static tl_unit tl_print_float(double x) { char b[40]; tl_float_fmt(b, sizeof b, x); fputs(b, stdout); return 0; }
static tl_unit tl_println_float(double x) { char b[40]; tl_float_fmt(b, sizeof b, x); puts(b); return 0; }
`

const floatTasks = `static tl_unit tl_print_float(double x) { char b[40]; tlrt_out_put(b, tl_float_fmt(b, sizeof b, x), 0); return 0; }
static tl_unit tl_println_float(double x) { char b[40]; tlrt_out_put(b, tl_float_fmt(b, sizeof b, x), 1); return 0; }
`
