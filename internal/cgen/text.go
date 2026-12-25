package cgen

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Texts and files. A text is a tl_text: a length and a heap buffer that
// holds the bytes and a 0 after them, so a text can be passed to C as a
// path. Files are tl_file pointers around a descriptor and a read
// buffer. The support code is included only in programs that use them
// (g.text), after the runtime or ioPlain, whose stdin and stdout it
// shares: in a program with tasks a read or write that would block
// parks the task on the poller (tlrt_wait_fd), and files are opened
// with O_NONBLOCK so that pipes and FIFOs do too. Regular files never
// report EAGAIN, so their reads and writes block the worker briefly.

// textBuiltins are the built-ins compiled by textCall.
var textBuiltins = map[string]bool{
	"text_of": true, "concat": true, "append_text": true, "append_byte": true, "slice": true,
	"byte_at": true, "text_eq": true, "text_cmp": true, "int_to_text": true, "parse_int": true,
	"parse_u64": true, "u64_to_text": true, "read_line": true, "open_read": true, "open_write": true, "open_append": true, "open_update": true, "open_new": true, "read_line_from": true,
	"write_text": true, "close_file": true, "remove_file": true, "process_id": true,
	"arg_count": true, "arg": true, "get_env": true, syntax.FmtName: true,
}

func isTextRT(t *syntax.RType) bool {
	return t != nil && t.Kind == syntax.RArr && t.Elem != nil && t.Elem.Kind == syntax.RByte
}

// textSupport is the C code for texts and files, or "" if the program
// uses none.
func (g *gen) textSupport() string {
	if !g.text {
		return ""
	}
	pre := ""
	if g.proc {
		// The hooks in textC for processes and their pipes (process.go).
		pre = "\n#ifndef _WIN32\n#define TL_PROC 1\n#endif\n"
	}
	if g.tls {
		// The hooks in textC and netC that send a TLS conn's I/O through
		// OpenSSL (tls.go), whose code follows netC.
		pre += "\n#ifndef _WIN32\n#define TL_TLS 1\n#endif\n"
	}
	return pre + g.textIO()
}

// textIO is textSupport's code without the TLS switch.
func (g *gen) textIO() string {
	if g.threads {
		return "\n#ifdef _WIN32\n#define TL_OPEN_NONBLOCK 0\n#else\n#define TL_OPEN_NONBLOCK O_NONBLOCK\n#endif\n#define TL_WAIT_FD(fd, ev) tlrt_wait_fd(fd, ev)\n#define TL_WAIT_FD_UNTIL(fd, ev, at) tlrt_wait_fd_until(fd, ev, at)\n#define TL_MONO_NS() tlrt_now()\n" + textC + textTasks + g.binSupport() + g.netSupport() + g.tlsSupport() + g.procSupport()
	}
	return "\n#define TL_OPEN_NONBLOCK 0\n" +
		"#ifdef _WIN32 /* a read or write waits by itself */\n#define TL_WAIT_FD(fd, ev) ((void)0)\n#define TL_WAIT_FD_UNTIL(fd, ev, at) 0\n#else\n" +
		"#include <poll.h>\n#define TL_WAIT_FD(fd, ev) tl_wait_plain(fd, ev)\n" +
		"static void tl_wait_plain(int fd, short ev) { struct pollfd p = { fd, ev, 0 }; poll(&p, 1, -1); }\n" +
		"static int64_t tl_mono_ns(void);\n" +
		"/* poll(2) with the time left; 1 once the deadline has passed. */\n" +
		"static int tl_wait_plain_until(int fd, short ev, int64_t at) {\n" +
		"\tint64_t now = tl_mono_ns();\n\tif (now >= at) return 1;\n\tint64_t ms = (at - now + 999999) / 1000000;\n" +
		"\tstruct pollfd p = { fd, ev, 0 };\n\treturn poll(&p, 1, ms > 1000000000 ? 1000000000 : (int)ms) == 0;\n}\n" +
		"#define TL_WAIT_FD_UNTIL(fd, ev, at) tl_wait_plain_until(fd, ev, at)\n#endif\n" +
		"static int64_t tl_mono_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec; }\n" +
		"#define TL_MONO_NS() tl_mono_ns()\n" + textC + textPlain + g.binSupport() + g.netSupport() + g.tlsSupport() + g.procSupport()
}

// variant builds a value of a built-in enum (line, opened, maybe_int)
// from C expressions for its payload.
func (g *gen) variant(enum, name string, vals ...string) string {
	ed := g.edecls[enum]
	if ed == nil {
		panic("cgen: missing built-in enum " + enum)
	}
	tag := -1
	var fields []syntax.FieldDecl
	for i, v := range ed.Variants {
		if v.Name == name {
			tag, fields = i, v.Fields
		}
	}
	if tag < 0 {
		panic("cgen: missing variant " + name)
	}
	if len(vals) == 0 {
		return g.nullary(&syntax.CtorRef{Enum: enum, Tag: tag})
	}
	id := cid(enum)
	if g.boxed[enum] {
		g.counter++
		n := g.counter
		var b strings.Builder
		fmt.Fprintf(&b, "({ tl_enum_%s n_%d = malloc(sizeof *n_%d); if (!n_%d) tl_oom(); n_%d->tag = %d; ", id, n, n, n, n, tag)
		for i, v := range vals {
			fmt.Fprintf(&b, "n_%d->u.v_%s.f_%s = %s; ", n, cid(name), fields[i].Name, v)
		}
		fmt.Fprintf(&b, "n_%d; })", n)
		return b.String()
	}
	var parts []string
	for i, v := range vals {
		parts = append(parts, fmt.Sprintf(".f_%s = %s", fields[i].Name, v))
	}
	return fmt.Sprintf("((tl_enum_%s){ .tag = %d, .u.v_%s = { %s } })", id, tag, cid(name), strings.Join(parts, ", "))
}

// cstr is a C string for a str or text argument.
//
// A 0 follows every owned text and every str, but a view (check/view.go)
// may end in the middle of one, and a borrowed text may be a view. So the
// byte after the text is looked at (it can always be read: it is a byte
// of the text the view is cut from, or the 0 after it), and a text that
// something else follows is copied for the length of the call (keepCstrs).
func (g *gen) cstr(e syntax.Expr, c string) string {
	if isTextRT(e.Info().RT) {
		g.text = true
		g.counter++
		k := fmt.Sprintf("ck_%d", g.counter)
		g.keeps = append(g.keeps, k)
		return fmt.Sprintf("tl_cstr(%s, &%s)", c, k)
	}
	return c
}

// keepCstrs wraps the C of a built-in's call, given by f, in the variables
// that hold the copies cstr made; they are freed when the call is over.
func (g *gen) keepCstrs(f func() string) string {
	saved := g.keeps
	g.keeps = nil
	s := f()
	if len(g.keeps) > 0 {
		var b strings.Builder
		b.WriteString("({ ")
		for _, k := range g.keeps {
			fmt.Fprintf(&b, "TL_KEEP %s = NULL; ", k)
		}
		s = b.String() + s + "; })"
	}
	g.keeps = saved
	return s
}

// strAsText is a str lent where a text is borrowed (check/lend.go): the
// text's struct around the bytes of the str, which nobody writes.
func (g *gen) strAsText(e syntax.Expr) string {
	g.text = true
	if s, ok := e.(*syntax.StrE); ok {
		return fmt.Sprintf("((tl_text){ %d, (uint8_t *)%s })", len(s.Val), cstring(s.Val))
	}
	return fmt.Sprintf("tl_text_lend(%s)", g.expr0(e))
}

func (g *gen) textCall(e *syntax.CallE, args []string) string {
	g.text = true
	g.counter++
	n := g.counter
	switch e.Name {
	case syntax.FmtName:
		return g.fmtText(e, args, n)
	case "text_of":
		return fmt.Sprintf("tl_text_of(%s)", args[0])
	case "concat", "append_text", "slice", "text_eq", "text_cmp", "int_to_text", "u64_to_text", "append_byte":
		return fmt.Sprintf("tl_%s(%s)", e.Name, joinArgs(args))
	case "byte_at":
		return fmt.Sprintf("((int64_t)(%s).data[%s])", args[0], args[1])
	case "parse_int":
		return fmt.Sprintf("({ int64_t v_%d; tl_parse_int(%s, &v_%d) ? %s : %s; })",
			n, args[0], n, g.variant("maybe_int", "IsInt", fmt.Sprintf("v_%d", n)), g.variant("maybe_int", "NotInt"))
	case "parse_u64":
		return fmt.Sprintf("({ uint64_t v_%d; tl_parse_u64(%s, &v_%d) ? %s : %s; })",
			n, args[0], n, g.variant("maybe_u64", "IsU64", fmt.Sprintf("v_%d", n)), g.variant("maybe_u64", "NotU64"))
	case "read_line", "read_line_from":
		call := fmt.Sprintf("tl_read_line(&t_%d)", n)
		if e.Name == "read_line_from" {
			call = fmt.Sprintf("tl_file_line(%s, &t_%d)", args[0], n)
		}
		return fmt.Sprintf("({ tl_text t_%d; %s ? %s : %s; })",
			n, call, g.variant("line", "Line", fmt.Sprintf("t_%d", n)), g.variant("line", "Eof"))
	case "open_read", "open_write", "open_append", "open_update", "open_new":
		wr := map[string]int{"open_read": 0, "open_write": 1, "open_append": 2, "open_update": 3, "open_new": 4}[e.Name]
		return fmt.Sprintf("({ tl_file *f_%d; int e_%d = tl_open(%s, %d, &f_%d); e_%d ? %s : %s; })",
			n, n, g.cstr(e.Args[0], args[0]), wr, n, n,
			g.variant("opened", "OpenFailed", fmt.Sprintf("(int64_t)e_%d", n)), g.variant("opened", "Opened", fmt.Sprintf("f_%d", n)))
	case "write_text":
		if isTempText(e.Args[1]) { // a temporary: freed after the write
			return fmt.Sprintf("({ tl_text w_%d = %s; bool r_%d = tl_write_bytes(%s, w_%d.data, w_%d.len); free(w_%d.data); r_%d; })", n, args[1], n, args[0], n, n, n, n)
		}
		if isTextRT(e.Args[1].Info().RT) {
			return fmt.Sprintf("({ tl_text w_%d = %s; tl_write_bytes(%s, w_%d.data, w_%d.len); })", n, args[1], args[0], n, n)
		}
		return fmt.Sprintf("({ const char *w_%d = %s; tl_write_bytes(%s, w_%d, (int64_t)strlen(w_%d)); })", n, args[1], args[0], n, n)
	case "close_file":
		return fmt.Sprintf("tl_close_file(%s)", args[0])
	case "remove_file":
		return fmt.Sprintf("tl_remove_file(%s)", g.cstr(e.Args[0], args[0]))
	case "process_id":
		return "((int64_t)getpid())"
	case "arg_count":
		return "((int64_t)tl_argc)"
	case "arg":
		return fmt.Sprintf("tl_text_of(tl_argv[%s])", args[0])
	case "get_env":
		return fmt.Sprintf("({ const char *v_%d = tl_getenv(%s); v_%d ? %s : %s; })", n, g.cstr(e.Args[0], args[0]), n,
			g.variant("env", "Set", fmt.Sprintf("tl_text_of(v_%d)", n)), g.variant("env", "Unset"))
	}
	panic("cgen: unknown text built-in " + e.Name)
}

// isTempText tells whether e, an argument that is written out, is a new
// text that a call returns (f"...", bytes_to_text(b)): nothing else owns
// it, so it is freed after the write (check.outArg).
func isTempText(e syntax.Expr) bool {
	_, ok := e.(*syntax.CallE)
	return ok && isTextRT(e.Info().RT)
}

// fmtText builds the text of an f"...": the literal pieces and the
// holes are appended one after the other to a growing buffer.
func (g *gen) fmtText(e *syntax.CallE, args []string, n int) string {
	var b strings.Builder
	fmt.Fprintf(&b, "({ tl_text f_%d = tl_text_new(0); ", n)
	k := 0
	for _, part := range e.Fmt {
		if !part.Hole {
			fmt.Fprintf(&b, "f_%d = tl_fmt_lit(f_%d, %s, %d); ", n, n, cstring(part.Lit), len(part.Lit))
			continue
		}
		arg, rt := args[k], e.Args[k].Info().RT
		k++
		left, width, prec := 0, 0, -1
		spec := part.Spec
		if strings.HasPrefix(spec, "<") {
			left, spec = 1, spec[1:]
		}
		w, p, hasP := strings.Cut(spec, ".")
		if w != "" {
			width, _ = strconv.Atoi(w)
		}
		if hasP {
			prec, _ = strconv.Atoi(p)
		}
		put := fmt.Sprintf("f_%d = tl_fmt_put(f_%d, ", n, n)
		tail := fmt.Sprintf(", %d, %d); ", width, left)
		switch rt.Kind {
		case syntax.RInt:
			fmt.Fprintf(&b, "{ char b_%d[24]; int l_%d = snprintf(b_%d, sizeof b_%d, \"%%\" PRId64, (int64_t)(%s)); %sb_%d, l_%d%s} ", n, n, n, n, arg, put, n, n, tail)
		case syntax.RU64:
			fmt.Fprintf(&b, "{ char b_%d[24]; int l_%d = snprintf(b_%d, sizeof b_%d, \"%%\" PRIu64, (uint64_t)(%s)); %sb_%d, l_%d%s} ", n, n, n, n, arg, put, n, n, tail)
		case syntax.RI128:
			g.i128 = true
			fmt.Fprintf(&b, "{ char b_%d[48]; int l_%d = tl_i128_fmt(b_%d, %s); %sb_%d, l_%d%s} ", n, n, n, arg, put, n, n, tail)
		case syntax.RBool:
			fmt.Fprintf(&b, "{ const char *s_%d = (%s) ? \"true\" : \"false\"; %ss_%d, (int)strlen(s_%d)%s} ", n, arg, put, n, n, tail)
		case syntax.RStr:
			fmt.Fprintf(&b, "{ const char *s_%d = %s; %ss_%d, (int64_t)strlen(s_%d)%s} ", n, arg, put, n, n, tail)
		case syntax.RFloat:
			g.float = true
			if prec >= 0 {
				fmt.Fprintf(&b, "{ char b_%d[512]; int l_%d = snprintf(b_%d, sizeof b_%d, \"%%.%df\", (double)(%s)); %sb_%d, l_%d%s} ", n, n, n, n, prec, arg, put, n, n, tail)
			} else {
				fmt.Fprintf(&b, "{ char b_%d[40]; int l_%d = (int)tl_float_fmt(b_%d, sizeof b_%d, %s); %sb_%d, l_%d%s} ", n, n, n, n, arg, put, n, n, tail)
			}
		case syntax.RF32:
			g.float, g.f32 = true, true
			if prec >= 0 { // the f32 widened to a double: exact
				fmt.Fprintf(&b, "{ char b_%d[512]; int l_%d = snprintf(b_%d, sizeof b_%d, \"%%.%df\", (double)(%s)); %sb_%d, l_%d%s} ", n, n, n, n, prec, arg, put, n, n, tail)
			} else {
				fmt.Fprintf(&b, "{ char b_%d[40]; int l_%d = (int)tl_f32_fmt(b_%d, sizeof b_%d, %s); %sb_%d, l_%d%s} ", n, n, n, n, arg, put, n, n, tail)
			}
		case syntax.RArr: // a borrowed text
			fmt.Fprintf(&b, "{ tl_text s_%d = %s; %ss_%d.data, s_%d.len%s} ", n, arg, put, n, n, tail)
		case syntax.REnum, syntax.RRec, syntax.RTup:
			if g.structured(rt) {
				fmt.Fprintf(&b, "{ char *s_%d = %s; %ss_%d, (int64_t)strlen(s_%d)%s free(s_%d); } ", n, g.showString(rt, arg), put, n, n, strings.TrimSuffix(tail, " "), n)
				break
			}
			fmt.Fprintf(&b, "{ const char *s_%d = tl_names_%s[(%s).tag]; %ss_%d, (int64_t)strlen(s_%d)%s} ", n, cid(rt.Name), arg, put, n, n, tail)
		default:
			panic("cgen: cannot format " + rt.Name)
		}
	}
	fmt.Fprintf(&b, "f_%d; })", n)
	return b.String()
}

func joinArgs(args []string) string {
	s := ""
	for i, a := range args {
		if i > 0 {
			s += ", "
		}
		s += a
	}
	return s
}

const textC = `
/* ---- texts and files (TYGIN_TEXT) ---- */
#include <string.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#ifdef _WIN32` + winFiles + `#else
#include <poll.h>
#include <sys/socket.h>
#define tl_getenv getenv
#endif

/* A text owns len bytes and a 0 after them. Its buffer holds at least
   tl_text_cap(len) bytes, so appending grows it in place, doubling. */
typedef struct { int64_t len; uint8_t *data; } tl_text;
/* A file, or a socket (kind TL_CONN, TL_LISTENER, TL_UDP; net.go), or a
   child's pipe (TL_PIPE) or the child itself (TL_PROCESS, with its pid;
   process.go). Reads go
   through buf; writes to a file collect in wbuf (allocated on the first
   write) and go out when it fills, on flush and on close. werr sticks
   once a write failed. eof sticks at the end and after a failed read,
   whose errno is rerr (0 at the end); a seek clears both. Writes to a
   conn are not buffered. A TLS conn has its OpenSSL SSL in ssl, a TLS
   listener its SSL_CTX in sslctx (tls.go); both are NULL otherwise. wat
   is the deadline of the write_text_within that runs (TL_MONO_NS), or 0. */
enum { TL_FILE, TL_CONN, TL_LISTENER, TL_UDP, TL_PIPE, TL_PROCESS };
#define TL_WBUF 8192
typedef struct tl_file { int fd; int eof; int kind; int werr; int rerr; long start, end; char *wbuf; long wlen; void *ssl, *sslctx; char buf[4096]; int pid; int64_t wat; } tl_file;
#ifdef TL_PROC
static int64_t tl_wait_process(tl_file *p);
static ssize_t tl_pipe_write(int fd, const void *p, size_t n);
#endif
#ifdef TL_TLS
static long tl_tls_read(tl_file *f, void *p, long n, int64_t at);
static bool tl_tls_write(tl_file *f, const void *p, int64_t n);
static bool tl_tls_readable(tl_file *f, int64_t at);
static int tl_tls_accepted(tl_file *c, void *ctx);
static void tl_tls_close(tl_file *f);
#endif

/* The smallest power of two above n, at least 16. */
static inline size_t tl_text_cap(int64_t n) {
	if (n < 0 || n > INT64_MAX / 2) tl_bytes(SIZE_MAX, 2);
	return n < 16 ? 16 : (size_t)1 << (64 - __builtin_clzll((uint64_t)n));
}
static tl_text tl_text_new(int64_t n) {
	tl_text t = { n, malloc(tl_text_cap(n)) };
	if (!t.data) tl_oom();
	t.data[n] = 0;
	return t;
}
static tl_text tl_text_bytes(const void *p, int64_t n) {
	tl_text t = tl_text_new(n);
	if (n) memcpy(t.data, p, (size_t)n);
	return t;
}
static tl_text tl_text_of(const char *s) { return tl_text_bytes(s, (int64_t)strlen(s)); }
/* t as a C string: its own bytes when a 0 follows them, else (a view that
   ends inside another text) a copy that *keep frees (TL_KEEP). */
static void tl_keep_free(char **p) { free(*p); }
#define TL_KEEP __attribute__((cleanup(tl_keep_free))) char *
static const char *tl_cstr(tl_text t, char **keep) {
	if (t.data[t.len] == 0) return (const char *)t.data;
	char *c = malloc((size_t)t.len + 1);
	if (!c) tl_oom();
	memcpy(c, t.data, (size_t)t.len);
	c[t.len] = 0;
	return *keep = c;
}
/* The bytes of a str as a borrowed text. */
static inline tl_text tl_text_lend(const char *s) { return (tl_text){ (int64_t)strlen(s), (uint8_t *)s }; }
/* t with length n, keeping its bytes; grown in place when it can be. */
static tl_text tl_text_grow(tl_text t, int64_t n) {
	if (tl_text_cap(n) > tl_text_cap(t.len)) {
		t.data = realloc(t.data, tl_text_cap(n));
		if (!t.data) tl_oom();
	}
	t.len = n;
	t.data[n] = 0;
	return t;
}
static tl_text tl_concat(tl_text a, tl_text b) {
	tl_text t = tl_text_new(a.len + b.len);
	memcpy(t.data, a.data, (size_t)a.len);
	memcpy(t.data + a.len, b.data, (size_t)b.len);
	return t;
}
static tl_text tl_append_text(tl_text a, tl_text b) {
	int64_t n = a.len;
	a = tl_text_grow(a, n + b.len);
	memcpy(a.data + n, b.data, (size_t)b.len);
	return a;
}
/* f"...": append a literal piece, or a hole's bytes padded to width
   (on the left, or on the right when left is set). */
static tl_text tl_fmt_lit(tl_text t, const char *s, int64_t n) {
	int64_t at = t.len;
	t = tl_text_grow(t, at + n);
	memcpy(t.data + at, s, (size_t)n);
	return t;
}
static tl_text tl_fmt_put(tl_text t, const void *s, int64_t n, int64_t width, int left) {
	int64_t pad = width > n ? width - n : 0, at = t.len;
	t = tl_text_grow(t, at + n + pad);
	if (!left && pad) memset(t.data + at, ' ', (size_t)pad);
	memcpy(t.data + at + (left ? 0 : pad), s, (size_t)n);
	if (left && pad) memset(t.data + at + n, ' ', (size_t)pad);
	return t;
}
/* The buffer is full only when the byte and its 0 would pass a power of
   two from 16 on: n + 1 is then tl_text_cap(n). */
static inline tl_text tl_append_byte(tl_text a, int64_t b) {
	int64_t n = a.len;
	if (n >= 15 && (n & (n + 1)) == 0) a = tl_text_grow(a, n + 1);
	a.data[n] = (uint8_t)b;
	a.data[n + 1] = 0;
	a.len = n + 1;
	return a;
}
static tl_text tl_slice(tl_text t, int64_t i, int64_t j) { return tl_text_bytes(t.data + i, j - i); }
/* Whether n bytes are equal. From 8 to 16, as many words and keys are, they
   are compared in place, as two words that may overlap: a call of memcmp
   costs more. The rest is out of line, to keep what inlines this small. */
static __attribute__((noinline, unused)) bool tl_bytes_eq_rest(const uint8_t *a, const uint8_t *b, size_t n) {
	if (n > 16) return memcmp(a, b, n) == 0;
	if (n >= 4) {
		uint32_t a0, a1, b0, b1;
		memcpy(&a0, a, 4); memcpy(&a1, a + n - 4, 4);
		memcpy(&b0, b, 4); memcpy(&b1, b + n - 4, 4);
		return ((a0 ^ b0) | (a1 ^ b1)) == 0;
	}
	return n == 0 || (a[0] == b[0] && a[n / 2] == b[n / 2] && a[n - 1] == b[n - 1]);
}
static inline bool tl_bytes_eq(const uint8_t *a, const uint8_t *b, size_t n) {
	if (n < 8 || n > 16) return tl_bytes_eq_rest(a, b, n);
	uint64_t a0, a1, b0, b1;
	memcpy(&a0, a, 8); memcpy(&a1, a + n - 8, 8);
	memcpy(&b0, b, 8); memcpy(&b1, b + n - 8, 8);
	return ((a0 ^ b0) | (a1 ^ b1)) == 0;
}
static bool tl_text_eq(tl_text a, tl_text b) { return a.len == b.len && tl_bytes_eq(a.data, b.data, (size_t)a.len); }
static int64_t tl_text_cmp(tl_text a, tl_text b) {
	int r = memcmp(a.data, b.data, (size_t)(a.len < b.len ? a.len : b.len));
	if (r == 0) r = (a.len > b.len) - (a.len < b.len);
	return (r > 0) - (r < 0);
}
static tl_text tl_int_to_text(int64_t x) {
	char b[24];
	return tl_text_bytes(b, snprintf(b, sizeof b, "%" PRId64, x));
}
static tl_text tl_u64_to_text(uint64_t x) {
	char b[24];
	return tl_text_bytes(b, snprintf(b, sizeof b, "%" PRIu64, x));
}
/* Decimal digits only (no sign, no spaces), the whole text, at most 2^64 - 1. */
static bool tl_parse_u64(tl_text t, uint64_t *out) {
	if (t.len == 0) return false;
	uint64_t v = 0;
	for (int64_t i = 0; i < t.len; i++) {
		if (t.data[i] < '0' || t.data[i] > '9') return false;
		uint64_t d = (uint64_t)(t.data[i] - '0');
		if (v > (UINT64_MAX - d) / 10) return false;
		v = v * 10 + d;
	}
	*out = v;
	return true;
}
/* An optional sign and decimal digits, the whole text, in int64 range. */
static bool tl_parse_int(tl_text t, int64_t *out) {
	int64_t i = 0;
	bool neg = false;
	if (i < t.len && (t.data[i] == '-' || t.data[i] == '+')) neg = t.data[i++] == '-';
	if (i == t.len) return false;
	uint64_t v = 0, lim = neg ? (uint64_t)INT64_MAX + 1 : (uint64_t)INT64_MAX;
	for (; i < t.len; i++) {
		if (t.data[i] < '0' || t.data[i] > '9') return false;
		uint64_t d = (uint64_t)(t.data[i] - '0');
		if (v > (lim - d) / 10) return false;
		v = v * 10 + d;
	}
	*out = !neg ? (int64_t)v : v == (uint64_t)INT64_MAX + 1 ? INT64_MIN : -(int64_t)v;
	return true;
}

static tl_file *tl_file_new(int fd, int kind) {
	tl_file *f = malloc(sizeof *f);
	if (!f) tl_oom();
	f->fd = fd, f->eof = 0, f->kind = kind, f->werr = 0, f->rerr = 0, f->start = f->end = 0, f->wbuf = NULL, f->wlen = 0;
	f->ssl = f->sslctx = NULL;
	return f;
}
/* 0, or the errno of the failed open. mode: 0 read, 1 write (truncate),
   2 append, 3 update (read and write, created if missing), 4 new (read
   and write, the file must not exist). */
static int tl_open(const char *path, int mode, tl_file **out) {
	static const int how[] = { O_RDONLY, O_WRONLY | O_CREAT | O_TRUNC, O_WRONLY | O_CREAT | O_APPEND,
		O_RDWR | O_CREAT, O_RDWR | O_CREAT | O_EXCL };
	int flags = how[mode] | O_CLOEXEC | TL_OPEN_NONBLOCK;
	int fd;
	while ((fd = open(path, flags, 0666)) < 0 && errno == EINTR) {}
	if (fd < 0) return errno ? errno : EIO;
	*out = tl_file_new(fd, TL_FILE);
	return 0;
}
static bool tl_flush(tl_file *f);
/* A file open for update both reads and writes: before a read, what was
   written goes out (the read starts after it); before a write, what was
   read ahead is given back to the kernel's position, so the write lands
   where the program is. A pipe cannot seek back: its read-ahead stays. */
static void tl_file_reading(tl_file *f) {
	if (f->wlen > 0) tl_flush(f);
}
static void tl_file_unread(tl_file *f) {
	if (f->start < f->end && lseek(f->fd, -(off_t)(f->end - f->start), SEEK_CUR) >= 0) f->start = f->end = 0;
}
/* Reads more of f: 1 if bytes came, 0 at the end or on an error. */
static int tl_file_fill(tl_file *f) {
	tl_file_reading(f);
#ifdef TL_TLS
	if (f->ssl) {
		long r = tl_tls_read(f, f->buf, (long)sizeof f->buf, INT64_MAX);
		if (r > 0) {
			f->start = 0, f->end = r;
			return 1;
		}
		f->eof = 1;
		return 0;
	}
#endif
	for (;;) {
		ssize_t r = read(f->fd, f->buf, sizeof f->buf);
		if (r > 0) {
			f->start = 0, f->end = r;
			return 1;
		}
		if (r < 0 && errno == EINTR) continue;
		if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
			TL_WAIT_FD(f->fd, POLLIN);
			continue;
		}
		if (r < 0) f->rerr = errno ? errno : EIO;
		f->eof = 1;
		return 0;
	}
}
/* The next line of f without its '\n' (the last one may lack it). */
static bool tl_file_line(tl_file *f, tl_text *out) {
	tl_text t = tl_text_new(0);
	bool any = false;
	for (;;) {
		if (f->start < f->end) {
			char *p = f->buf + f->start;
			char *nl = memchr(p, '\n', (size_t)(f->end - f->start));
			long k = nl ? nl - p : f->end - f->start;
			int64_t n = t.len;
			t = tl_text_grow(t, n + k);
			memcpy(t.data + n, p, (size_t)k);
			f->start += k + (nl != NULL);
			any = true;
			if (nl) break;
		} else if (f->eof || !tl_file_fill(f)) {
			break;
		}
	}
	if (!any) {
		free(t.data);
		return false;
	}
	*out = t;
	return true;
}
#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0 /* sockets get SO_NOSIGPIPE instead (net.go) */
#endif
/* Writes all n bytes of p to f's descriptor: false on an error. A write
   to a conn whose peer is gone fails with EPIPE instead of a signal. */
static bool tl_write_raw(tl_file *f, const void *p, int64_t n) {
#ifdef TL_TLS
	if (f->ssl) return tl_tls_write(f, p, n);
#endif
	const char *s = p;
	while (n > 0) {
		ssize_t r =
#ifndef _WIN32
			f->kind == TL_CONN ? send(f->fd, s, (size_t)n, MSG_NOSIGNAL | (f->wat ? MSG_DONTWAIT : 0)) :
#endif
#ifdef TL_PROC
			f->kind == TL_PIPE ? tl_pipe_write(f->fd, s, (size_t)n) :
#endif
			write(f->fd, s, (size_t)n);
		if (r > 0) {
			s += r, n -= r;
			continue;
		}
		if (r < 0 && errno == EINTR) continue;
		if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
			if (!f->wat) TL_WAIT_FD(f->fd, POLLOUT);
			else if (TL_WAIT_FD_UNTIL(f->fd, POLLOUT, f->wat)) return false;
			continue;
		}
		return false;
	}
	return true;
}
/* Writes out what f's buffer holds: false if this or an earlier write
   failed. */
static bool tl_flush(tl_file *f) {
	if (f->wlen > 0 && !f->werr && !tl_write_raw(f, f->wbuf, f->wlen)) f->werr = 1;
	f->wlen = 0;
	return !f->werr;
}
static bool tl_write_bytes(tl_file *f, const void *p, int64_t n) {
	if (f->werr) return false;
	if (f->kind != TL_FILE) return tl_write_raw(f, p, n);
	tl_file_unread(f);
	if (f->wlen + n > TL_WBUF && !tl_flush(f)) return false;
	if (n >= TL_WBUF) {
		if (!tl_write_raw(f, p, n)) f->werr = 1;
		return !f->werr;
	}
	if (!f->wbuf && !(f->wbuf = malloc(TL_WBUF))) tl_oom();
	memcpy(f->wbuf + f->wlen, p, (size_t)n);
	f->wlen += (long)n;
	return true;
}
/* Closes f (a file, conn or listener) after writing out its buffer. A
   process (dropped with a record that holds it) is waited for. */
static bool tl_close_file(tl_file *f) {
#ifdef TL_PROC
	if (f->kind == TL_PROCESS) {
		tl_wait_process(f);
		return true;
	}
#endif
	bool ok = tl_flush(f);
#ifdef TL_TLS
	if (f->ssl || f->sslctx) tl_tls_close(f);
#endif
	int r = close(f->fd);
	free(f->wbuf);
	free(f);
	return ok && r == 0;
}
static bool tl_remove_file(const char *path) { return unlink(path) == 0; }
`

// textPlain: stdin and stdout through stdio, as in ioPlain.
const textPlain = `
static tl_unit tl_print_text(tl_text t) { fwrite(t.data, 1, (size_t)t.len, stdout); return 0; }
static tl_unit tl_println_text(tl_text t) { fwrite(t.data, 1, (size_t)t.len, stdout); putchar('\n'); return 0; }
static bool tl_read_line(tl_text *out) {
	tl_text t = tl_text_new(0);
	bool any = false;
	int c;
	while ((c = TL_GETC()) != EOF) {
		any = true;
		if (c == '\n') break;
		t = tl_append_byte(t, c);
	}
	if (!any) {
		free(t.data);
		return false;
	}
	*out = t;
	return true;
}
`

// textTasks: stdin and stdout through the runtime's buffers. A line is
// taken from the stdin buffer whole once its '\n' (or the end of the
// input) has arrived, so tasks reading lines at once get whole lines;
// only a line longer than the buffer is taken in parts.
const textTasks = `
static tl_unit tl_print_text(tl_text t) { tlrt_out_put((const char *)t.data, t.len, 0); return 0; }
static tl_unit tl_println_text(tl_text t) { tlrt_out_put((const char *)t.data, t.len, 1); return 0; }
static bool tl_read_line(tl_text *out) {
	tl_text t = tl_text_new(0);
	bool any = false;
	for (;;) {
		tlrt_lock_take(&tlrt_in.mu);
		char *p = tlrt_in.buf + tlrt_in.start;
		long avail = tlrt_in.end - tlrt_in.start;
		char *nl = avail > 0 ? memchr(p, '\n', (size_t)avail) : NULL;
		int full = tlrt_in.start == 0 && tlrt_in.end == (int)sizeof tlrt_in.buf;
		if (nl || (avail > 0 && (tlrt_in.eof || full))) {
			long k = nl ? nl - p : avail;
			int64_t n = t.len;
			t = tl_text_grow(t, n + k);
			memcpy(t.data + n, p, (size_t)k);
			tlrt_in.start += (int)(k + (nl != NULL));
			any = true;
			int done = nl || tlrt_in.eof;
			tlrt_lock_give(&tlrt_in.mu);
			if (done) break;
			continue;
		}
		if (tlrt_in.eof) {
			tlrt_lock_give(&tlrt_in.mu);
			break;
		}
		int got = tlrt_in_fill();
		tlrt_lock_give(&tlrt_in.mu);
		if (!got) tlrt_wait_fd(0, POLLIN);
	}
	if (!any) {
		free(t.data);
		return false;
	}
	*out = t;
	return true;
}
`
