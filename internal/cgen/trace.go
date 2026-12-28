package cgen

// A program that stops on an error says where: after the message comes the
// line
//
//	tygin: trace 4f1c2a9b 254b 2650 124f3 30e9 (tygin trace server)
//
// with the build it is of and the return addresses on the stack, as they are
// in the file of the program. 'tygin trace' (cmd/tygin/trace.go) makes the
// functions and lines of them, from the line table of the C compiler. So the
// program does the least at the moment when something is wrong with it, and
// nothing at all until then: no frame pointers, no table of names, and the
// same code as without. Names in the program were tried: they doubled its
// size, and those of functions that had been inlined were wrong.
//
// The line comes with statuses 2 and 4 (no memory, a failed check, abort,
// todo), which stop where the cause is, with a recv that has no senders, and
// with a stack overflow, for the innermost calls. A deadlock has no place, and
// exit is no error. TYGIN_TRACE names a file for the line instead of stderr
// ('tygin run' and 'tygin test' read it there), and 'off' leaves it out.
//
// Unwinding is that of the C compiler's own library, which a
// program links statically (cmd/tygin, compileFor) and which allocates nothing.
const traceC = `
#ifdef TL_TRACE
#if defined(_WIN32) || defined(TL_NO_TRACE)
static void __attribute__((unused)) tl_trace(int code, const char *msg) { (void)code, (void)msg; }
static void __attribute__((unused)) tl_trace_overflow(int sig) { (void)sig; }
#else
/* ---- where the program stopped ---- */
#include <fcntl.h>
#include <signal.h>
#include <string.h>
#include <unistd.h>
#include <unwind.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#include <mach-o/getsect.h>
#else
#include <link.h>
extern const ElfW(Ehdr) __ehdr_start __attribute__((visibility("hidden"))); /* the linker's */
#endif
#ifndef TL_BUILD_ID
#define TL_BUILD_ID "-" /* not built by tygin */
#endif
/* 'tygin trace' looks for this in the program. */
static const char tl_build[] __attribute__((used)) = "tygin build " TL_BUILD_ID;
#define TL_TRACE_MAX 64
typedef struct { uintptr_t lo, hi, bias; int n; bool more; uintptr_t at[TL_TRACE_MAX]; } tl_frames;
static _Unwind_Reason_Code tl_trace_frame(struct _Unwind_Context *c, void *p) {
	tl_frames *f = p;
	int exact = 0; /* a signal's frame has the instruction itself, others the one after a call */
	uintptr_t a = (uintptr_t)_Unwind_GetIPInfo(c, &exact) - !exact;
	if (a < f->lo || a >= f->hi) return _URC_NO_REASON; /* the C library */
	if (f->n == TL_TRACE_MAX) {
		f->more = true;
		return _URC_END_OF_STACK;
	}
	f->at[f->n++] = a - f->bias;
	return _URC_NO_REASON;
}
static __attribute__((noinline)) void tl_trace_write(void) {
	const char *to = getenv("TYGIN_TRACE");
	if (to && strcmp(to, "off") == 0) return;
	tl_frames f;
	f.n = 0, f.more = false;
#ifdef __APPLE__
	f.bias = (uintptr_t)_dyld_get_image_vmaddr_slide(0);
	const struct segment_command_64 *s = getsegbyname("__TEXT");
	if (!s) return;
	f.lo = f.bias + s->vmaddr, f.hi = f.lo + s->vmsize;
#else
	uintptr_t base = (uintptr_t)&__ehdr_start;
	const ElfW(Phdr) *h = (const ElfW(Phdr) *)(base + __ehdr_start.e_phoff);
	uintptr_t first = UINTPTR_MAX, end = 0;
	for (int i = 0; i < __ehdr_start.e_phnum; i++) {
		if (h[i].p_type != PT_LOAD) continue;
		if (h[i].p_vaddr < first) first = h[i].p_vaddr;
		if (h[i].p_vaddr + h[i].p_memsz > end) end = h[i].p_vaddr + h[i].p_memsz;
	}
	f.bias = base - first, f.lo = base, f.hi = f.bias + end;
#endif
	_Unwind_Backtrace(tl_trace_frame, &f);
	/* No stdio: this also runs in a signal handler. */
	char line[TL_TRACE_MAX * 17 + 400], *o = line;
	const char *name = tl_argc > 0 ? tl_argv[0] : "PROGRAM", *slash = strrchr(name, '/');
	if (slash) name = slash + 1;
#define TL_PUT(t) do { size_t k = strlen(t); memcpy(o, t, k); o += k; } while (0)
	TL_PUT("tygin: trace ");
	TL_PUT(tl_build + 12);
	for (int i = 0; i < f.n; i++) {
		*o++ = ' ';
		int d = 60;
		while (d > 0 && f.at[i] >> d == 0) d -= 4;
		for (; d >= 0; d -= 4) *o++ = "0123456789abcdef"[f.at[i] >> d & 15];
	}
	if (f.more) TL_PUT(" ...");
	if (strlen(name) < 256) {
		TL_PUT(" (tygin trace ");
		TL_PUT(name);
		TL_PUT(")");
	}
	*o++ = '\n';
	int fd = to && *to ? open(to, O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC, 0600) : 2;
	if (fd < 0) fd = 2;
	if (write(fd, line, (size_t)(o - line)) < 0) {}
	if (fd != 2) close(fd);
}
static void __attribute__((unused)) tl_trace(int code, const char *msg) {
	if ((code == 2 || code == 4) && *msg || strncmp(msg, "tygin: recv ", 12) == 0) tl_trace_write();
}
/* From the handler of sig, with the message written. A second fault, or a
   lock of the C library that the interrupted code holds, must not keep the
   program from ending. */
static void __attribute__((unused)) tl_trace_overflow(int sig) {
	signal(sig, SIG_DFL);
	signal(SIGALRM, SIG_DFL);
	alarm(5);
	tl_trace_write();
}
#endif
#else
#define tl_trace_overflow(sig) ((void)0)
#define tl_trace_write() ((void)0)
#endif
`

func (g *gen) traceDefine() string {
	if !g.lines {
		return ""
	}
	return "#define TL_TRACE 1\n"
}
