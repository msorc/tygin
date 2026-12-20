package cgen

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Floats are C doubles (f32s C floats), and the checker's model of them (static/float.go)
// is IEEE binary64 with round-to-nearest-even, operation by operation: the
// C must compute exactly that, so it is built without -ffast-math and
// with -ffp-contract=off (no fused multiply-add; cmd/tygin), and for
// x86-64, whose SSE2 doubles have no excess precision (not the x87).
// Nothing about floats needs a runtime check: IEEE arithmetic has no
// undefined behaviour, and the one conversion that would have some in C
// (double to int64 out of range, or NaN) goes through tl_to_int, which
// saturates and maps NaN to 0.

var floatBuiltins = map[string]bool{
	"to_float": true, "to_int": true, "sqrt": true, "floor": true, "ceil": true, "fabs": true,
	"pow": true, "exp": true, "log": true, "sin": true, "cos": true, "tan": true, "atan2": true,
	"round": true, "pi": true, "parse_float": true, "float_to_text": true,
	"is_nan": true, "is_finite": true,
	"inf": true, "nan": true, "inf_f32": true, "nan_f32": true,
	"to_f32": true, "parse_f32": true, "f32_to_text": true,
	"float_bits": true, "float_from_bits": true, "f32_bits": true, "f32_from_bits": true,
}

// floatLit spells a float literal for C: shortest round-trip, always
// with a '.' or an exponent so that C reads a double.
func floatLit(v float64) string {
	s := strconv.FormatFloat(v, 'g', -1, 64)
	if !strings.ContainsAny(s, ".eEn") {
		s += ".0"
	}
	if strings.HasPrefix(s, "-") { // a constant: '-' before it must not read '--'
		return "(" + s + ")"
	}
	return s
}

// f32Lit spells an f32 literal (a binary32 value) for C: the shortest
// decimal that reads back as it, with the suffix f, which C reads as a
// float directly (one rounding, which is exact here).
func f32Lit(v float64) string {
	s := strconv.FormatFloat(v, 'g', -1, 32)
	if !strings.ContainsAny(s, ".eEn") {
		s += ".0"
	}
	if s += "f"; strings.HasPrefix(s, "-") {
		return "(" + s + ")"
	}
	return s
}

// isF32 reports whether the expression is an f32.
func isF32(e syntax.Expr) bool {
	rt := e.Info().RT
	return rt != nil && rt.Kind == syntax.RF32
}

// floatCall emits to_float, to_f32, to_int and the math built-ins. On
// f32s the math built-ins are libm's float functions (sqrtf, ...), so
// nothing is computed in double precision.
func (g *gen) floatCall(e *syntax.CallE, args []string) string {
	g.float = true
	switch e.Name {
	case "to_float":
		return "((double)(" + args[0] + "))"
	case "to_f32":
		g.f32 = true
		return "((float)(" + args[0] + "))"
	case "to_int":
		if e.Args[0].Info().RT.Kind == syntax.RU64 {
			return "((int64_t)(" + args[0] + "))" // proved <= 2^63 - 1 (check/u64.go)
		}
		if isI128(e.Args[0].Info().RT) {
			return "((int64_t)(" + args[0] + "))" // proved to fit (check/i128.go)
		}
		return "tl_to_int(" + args[0] + ")" // an f32 widens exactly
	case "inf":
		return "__builtin_inf()" // constant expressions (GCC and clang)
	case "nan":
		return "__builtin_nan(\"\")"
	case "inf_f32":
		g.f32 = true
		return "__builtin_inff()"
	case "nan_f32":
		g.f32 = true
		return "__builtin_nanf(\"\")"
	case "is_nan":
		return "(__builtin_isnan(" + args[0] + ") != 0)"
	case "is_finite":
		return "(__builtin_isfinite(" + args[0] + ") != 0)"
	case "float_bits", "float_from_bits":
		return "tl_" + e.Name + "(" + args[0] + ")"
	case "f32_bits", "f32_from_bits":
		g.f32 = true
		return "tl_" + e.Name + "(" + args[0] + ")"
	case "float_to_text":
		g.text = true
		return "tl_float_to_text(" + args[0] + ")"
	case "f32_to_text":
		g.text, g.f32 = true, true
		return "tl_f32_to_text(" + args[0] + ")"
	case "parse_float":
		g.text = true
		g.counter++
		n := g.counter
		return fmt.Sprintf("({ double v_%d; tl_parse_float(%s, &v_%d) ? %s : %s; })",
			n, args[0], n, g.variant("maybe_float", "IsFloat", fmt.Sprintf("v_%d", n)), g.variant("maybe_float", "NotFloat"))
	case "parse_f32":
		g.text, g.f32 = true, true
		g.counter++
		n := g.counter
		return fmt.Sprintf("({ float v_%d; tl_parse_f32(%s, &v_%d) ? %s : %s; })",
			n, args[0], n, g.variant("maybe_f32", "IsF32", fmt.Sprintf("v_%d", n)), g.variant("maybe_f32", "NotF32"))
	}
	g.libm = true
	if len(e.Args) > 0 && isF32(e.Args[0]) {
		g.f32 = true
		return "tl_" + e.Name + "f(" + strings.Join(args, ", ") + ")"
	}
	return "tl_" + e.Name + "(" + strings.Join(args, ", ") + ")"
}

// floatSupport is the C for floats, after the I/O built-ins. The
// marker TYGIN_LIBM tells the CLI to link with -lm.
func (g *gen) floatSupport() string {
	if !g.float {
		return ""
	}
	s := floatC
	if g.f32 {
		s += f32C
	}
	if g.libm {
		m := floatMath
		if g.f32 {
			m += f32Math
		}
		s = "\n#include <math.h> /* TYGIN_LIBM */\n" + m + s
	}
	if g.text {
		s += floatText
		if g.f32 {
			s += f32Text
		}
	}
	if g.threads {
		s += floatTasks
		if g.f32 {
			s += f32Tasks
		}
		return s
	}
	s += floatPlain
	if g.f32 {
		s += f32Plain
	}
	return s
}

const floatMath = `static double tl_sqrt(double x) { return sqrt(x); }
static double tl_floor(double x) { return floor(x); }
static double tl_ceil(double x) { return ceil(x); }
static double tl_fabs(double x) { return fabs(x); }
static double tl_pow(double x, double y) { return pow(x, y); }
static double tl_exp(double x) { return exp(x); }
static double tl_log(double x) { return log(x); }
/* sin, cos and atan2 are kept in the ranges the checker assumes, whatever
   libm rounds to (NaN stays NaN). */
static double tl_clamp(double r, double b) { return r > b ? b : r < -b ? -b : r; }
static double tl_sin(double x) { return tl_clamp(sin(x), 1.0); }
static double tl_cos(double x) { return tl_clamp(cos(x), 1.0); }
static double tl_tan(double x) { return tan(x); }
static double tl_atan2(double y, double x) { return tl_clamp(atan2(y, x), 3.14159265358979323846); }
static double tl_round(double x) { return round(x); }
static double tl_pi(void) { return 3.14159265358979323846; }
`

const floatC = `
/* to_int: truncates toward zero, saturates at the int64 range, NaN is 0. */
static int64_t tl_to_int(double x) {
	if (__builtin_expect(x > -9223372036854775808.0 && x < 9223372036854775808.0, 1)) return (int64_t)x; /* 2^63 */
	return x != x ? 0 : x > 0 ? INT64_MAX : INT64_MIN;
}
/* The bits of a double, and the double they store (a union: C reads the
   member's bytes as the other type). */
static inline uint64_t tl_float_bits(double x) { union { double d; uint64_t u; } v = { .d = x }; return v.u; }
static inline double tl_float_from_bits(uint64_t u) { union { uint64_t u; double d; } v = { .u = u }; return v.d; }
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

/* Texts are used only when the program calls float_to_text/parse_float. */
const floatText = `
static tl_text tl_float_to_text(double x) {
	char b[40];
	return tl_text_bytes(b, (int64_t)tl_float_fmt(b, sizeof b, x));
}
/* The syntax parse_float and parse_f32 accept, the whole text: an
   optional sign, then a decimal (digits [. digits] [e [+-] digits]), a C99
   hex float (0x digits [. digits] [p [+-] digits], hex digits) or inf,
   infinity or nan in any case. No spaces. 1 is a number for strtod/strtof
   (which then must read all of it), 2 an infinity, 3 a NaN, 0 none. */
static int tl_float_syntax(tl_text t, bool *neg) {
	int64_t i = 0, n = t.len;
	*neg = false;
	if (n > 0 && (t.data[0] == '+' || t.data[0] == '-')) *neg = t.data[0] == '-', i = 1;
	if (i == n) return 0;
	static const char *const words[] = { "inf", "infinity", "nan" };
	static const int64_t lens[] = { 3, 8, 3 };
	for (int w = 0; w < 3; w++) {
		int64_t k = lens[w];
		if (n - i != k) continue;
		int64_t j = 0;
		while (j < k && (t.data[i + j] | 0x20) == words[w][j]) j++;
		if (j == k) return w == 2 ? 3 : 2;
	}
	bool hex = n - i > 2 && t.data[i] == '0' && (t.data[i + 1] | 0x20) == 'x';
	for (int64_t j = hex ? i + 2 : i; j < n; j++) {
		uint8_t c = t.data[j], l = c | 0x20;
		bool ok = (c >= '0' && c <= '9') || c == '+' || c == '-' || c == '.' ||
			(hex ? (l >= 'a' && l <= 'f') || l == 'p' : l == 'e');
		if (!ok) return 0;
	}
	return 1;
}
/* A float, the whole text (tl_float_syntax); a number that overflows to
   infinity is not one. */
static bool tl_parse_float(tl_text t, double *out) {
	bool neg;
	switch (tl_float_syntax(t, &neg)) {
	case 2: *out = neg ? -__builtin_inf() : __builtin_inf(); return true;
	case 3: *out = __builtin_nan(""); return true;
	case 0: return false;
	}
	TL_KEEP keep = NULL; /* strtod reads on into what follows a view */
	const char *s = tl_cstr(t, &keep);
	char *end;
	double v = strtod(s, &end);
	if (end != s + t.len) return false;
	if (v == 1.0 / 0.0 || v == -1.0 / 0.0) return false;
	*out = v;
	return true;
}
`

const floatPlain = `static tl_unit tl_print_float(double x) { char b[40]; tl_float_fmt(b, sizeof b, x); fputs(b, stdout); return 0; }
static tl_unit tl_println_float(double x) { char b[40]; tl_float_fmt(b, sizeof b, x); puts(b); return 0; }
`

const floatTasks = `static tl_unit tl_print_float(double x) { char b[40]; tlrt_out_put(b, tl_float_fmt(b, sizeof b, x), 0); return 0; }
static tl_unit tl_println_float(double x) { char b[40]; tlrt_out_put(b, tl_float_fmt(b, sizeof b, x), 1); return 0; }
`

// The f32 versions: libm's float functions take and return floats, so
// C's usual conversions never widen the arithmetic to double.
const f32Math = `static float tl_sqrtf(float x) { return sqrtf(x); }
static float tl_floorf(float x) { return floorf(x); }
static float tl_ceilf(float x) { return ceilf(x); }
static float tl_fabsf(float x) { return fabsf(x); }
static float tl_powf(float x, float y) { return powf(x, y); }
static float tl_expf(float x) { return expf(x); }
static float tl_logf(float x) { return logf(x); }
static float tl_clampf(float r, float b) { return r > b ? b : r < -b ? -b : r; }
static float tl_sinf(float x) { return tl_clampf(sinf(x), 1.0f); }
static float tl_cosf(float x) { return tl_clampf(cosf(x), 1.0f); }
static float tl_tanf(float x) { return tanf(x); }
static float tl_atan2f(float y, float x) { return tl_clampf(atan2f(y, x), 3.14159265358979323846f); }
static float tl_roundf(float x) { return roundf(x); }
`

const f32C = `
static inline int64_t tl_f32_bits(float x) { union { float f; uint32_t u; } v = { .f = x }; return v.u; }
static inline float tl_f32_from_bits(int64_t u) { union { uint32_t u; float f; } v = { .u = (uint32_t)u }; return v.f; }
/* The shortest decimal that reads back as the f32 x (strtof), like
   tl_float_fmt. x is widened exactly for snprintf's varargs. */
static int tl_f32_fmt(char *b, size_t n, float x) {
	if (x != x) return snprintf(b, n, "nan");
	if (x == 1.0f / 0.0f) return snprintf(b, n, "inf");
	if (x == -1.0f / 0.0f) return snprintf(b, n, "-inf");
	int k = 0;
	for (int p = 1; p <= 9; p++) {
		k = snprintf(b, n, "%.*g", p, (double)x);
		if (strtof(b, NULL) == x) break;
	}
	for (int i = 0; i < k; i++) {
		if (b[i] == 'e') {
			int ex = atoi(b + i + 1);
			if (ex < 0 || ex >= 16) return k;
			k = snprintf(b, n, "%.*g", ex + 1, (double)x);
			break;
		}
		if (b[i] == '.') return k;
	}
	return k + snprintf(b + k, n - (size_t)k, ".0");
}
`

const f32Text = `
static tl_text tl_f32_to_text(float x) {
	char b[40];
	return tl_text_bytes(b, (int64_t)tl_f32_fmt(b, sizeof b, x));
}
/* parse_float's syntax, read by strtof: rounded once, to the nearest f32. */
static bool tl_parse_f32(tl_text t, float *out) {
	bool neg;
	switch (tl_float_syntax(t, &neg)) {
	case 2: *out = neg ? -__builtin_inff() : __builtin_inff(); return true;
	case 3: *out = __builtin_nanf(""); return true;
	case 0: return false;
	}
	TL_KEEP keep = NULL;
	const char *s = tl_cstr(t, &keep);
	char *end;
	float v = strtof(s, &end);
	if (end != s + t.len) return false;
	if (v == 1.0f / 0.0f || v == -1.0f / 0.0f) return false;
	*out = v;
	return true;
}
`

const f32Plain = `static tl_unit tl_print_f32(float x) { char b[40]; tl_f32_fmt(b, sizeof b, x); fputs(b, stdout); return 0; }
static tl_unit tl_println_f32(float x) { char b[40]; tl_f32_fmt(b, sizeof b, x); puts(b); return 0; }
`

const f32Tasks = `static tl_unit tl_print_f32(float x) { char b[40]; tlrt_out_put(b, tl_f32_fmt(b, sizeof b, x), 0); return 0; }
static tl_unit tl_println_f32(float x) { char b[40]; tlrt_out_put(b, tl_f32_fmt(b, sizeof b, x), 1); return 0; }
`
