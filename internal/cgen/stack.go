package cgen

// stackC gives the program a large stack, so that deep (non-tail)
// recursion such as building a list of a million elements with
// 'Cons(h, f(t))' does not overflow the 8 MiB the system gives main.
//
// A stack is an mmap'd region reserved with MAP_NORESERVE: it costs
// address space, and memory only for the pages the program touches. A
// guard page at its bottom makes an overflow fault instead of
// corrupting memory. TYGIN_STACK sets the size of main's stack (bytes,
// or with a K, M or G suffix; default 1G; 0 or malformed: the default).
// TYGIN_TASK_STACK sets the size of each spawned task's stack
// (default 64M), used by the green-thread runtime.
const stackC = `
/* ---- stacks (TYGIN_STACK, TYGIN_TASK_STACK) ---- */
#ifndef _WIN32
#include <sys/mman.h>
#include <ucontext.h>
#endif

/* Under AddressSanitizer, tell ASan about each switch to another stack.
   Its fast unwinder walks only frames inside the stack it knows, so
   without this every malloc made on our stacks gets an empty stack trace
   and LeakSanitizer drops leaks of those blocks. Erased in other builds. */
#if defined(__SANITIZE_ADDRESS__)
#define TL_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define TL_ASAN 1
#endif
#endif
#ifdef TL_ASAN
void __sanitizer_start_switch_fiber(void **fake_stack_save, const void *bottom, size_t size);
void __sanitizer_finish_switch_fiber(void *fake_stack_save, const void **bottom_old, size_t *size_old);
#define TL_ASAN_DO(...) __VA_ARGS__
#else
#define TL_ASAN_DO(...)
#endif

/* Command-line arguments, set by C main. */
static int tl_argc;
static char **tl_argv;

/* The lowest address of the stack of a parallel loop's helper (parallel.go). */
static __thread char *tl_helper_stack __attribute__((unused));

#define TL_MAIN_STACK ((size_t)1 << 30)
#define TL_TASK_STACK ((size_t)64 << 20)

/* The size of the guard at the low end of a stack: at least a page,
   which is 16K on arm64 macOS and up to 64K on arm64 Linux (the kernel
   that runs the program decides). */
#if defined(__APPLE__)
#define TL_GUARD 16384
#elif defined(__aarch64__)
#define TL_GUARD 65536
#else
#define TL_GUARD 4096
#endif

/* A size from the environment: "65536", "512K", "256M" or "1G". Unset or
   malformed or 0: def (the 8M system stack would overflow silently). */
static size_t tl_stack_size(const char *name, size_t def) {
	const char *s = getenv(name);
	if (!s || !*s) return def;
	char *end;
	unsigned long long v = strtoull(s, &end, 10);
	switch (*end) {
	case 'k': case 'K': v <<= 10, end++; break;
	case 'm': case 'M': v <<= 20, end++; break;
	case 'g': case 'G': v <<= 30, end++; break;
	}
	if (*end || end == s) return def;
	if (v == 0) return def;
	if (v < 65536 + TL_GUARD) v = 65536 + TL_GUARD;
	return (size_t)v;
}

#ifdef _WIN32` + winStack + `#else
/* Reserved, not committed; NULL if the address space is not there. */
static char *tl_stack_alloc(size_t size) {
	char *p = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
	if (p == MAP_FAILED) return NULL;
	mprotect(p, TL_GUARD, PROT_NONE); /* guard page: overflow faults instead of corrupting */
	return p;
}

static void __attribute__((unused)) tl_stack_free(ucontext_t *c, char *stack, size_t size) {
	(void)c;
	munmap(stack, size);
}

/* Gives c the stack for makecontext. That of macOS zeroes all it is
   given, which would fault on the guard page and commit the whole stack,
   so it is told only of the top 32K (MINSIGSTKSZ); the stack grows down
   past that. */
static void tl_ctx_stack(ucontext_t *c, char *stack, size_t size) {
#ifdef __APPLE__
	stack += size - 32768, size = 32768;
#endif
	c->uc_stack.ss_sp = stack;
	c->uc_stack.ss_size = size;
}
#endif
`

// mainPlain is C main for a program without tasks: it switches to a
// large stack (stackC), runs tf_main (or the test entry) there and comes back to return.
//
// A fault in the guard page (or just below it) prints "stack overflow"
// before the program dies of the SIGSEGV (SIGBUS on macOS) as before; the handler runs on
// its own small signal stack. Under ASan both switches are announced
// (TL_ASAN_DO), so leaks of blocks allocated on the big stack are reported.
const mainPlain = `
#ifdef _WIN32` + winMain + `#else
#include <signal.h>
#include <unistd.h>
static ucontext_t tl_main_ctx, tl_back_ctx;
static char *tl_main_stack;
TL_ASAN_DO(static void *tl_back_fake; static const void *tl_sys_bot; static size_t tl_sys_size;)
static void tl_main_entry(void) {
	TL_ASAN_DO(__sanitizer_finish_switch_fiber(NULL, &tl_sys_bot, &tl_sys_size));
	tf_main();
	TL_ASAN_DO(__sanitizer_start_switch_fiber(NULL, tl_sys_bot, tl_sys_size)); /* back to main for good */
}
static void tl_on_segv(int sig, siginfo_t *si, void *uc) {
	(void)uc;
	uintptr_t a = (uintptr_t)si->si_addr, lo = (uintptr_t)(tl_helper_stack ? tl_helper_stack : tl_main_stack);
	if (a + ((uintptr_t)1 << 20) >= lo && a < lo + TL_GUARD) {
		static const char msg[] = "tygin: stack overflow (set TYGIN_STACK to a larger size, e.g. TYGIN_STACK=4G)\n";
		if (write(2, msg, sizeof msg - 1) < 0) {}
		tl_trace_overflow(sig);
	}
	signal(sig, SIG_DFL); /* returning re-runs the access, which now kills the program */
}
int main(int argc, char **argv) {
	tl_argc = argc;
	tl_argv = argv;
	size_t size = tl_stack_size("TYGIN_STACK", TL_MAIN_STACK);
	char *stack = tl_stack_alloc(size);
	if (!stack) { /* no address space for it */
		tf_main();
		return 0;
	}
	tl_main_stack = stack;
	static char altstack[65536];
	stack_t ss = { .ss_sp = altstack, .ss_size = sizeof altstack };
	struct sigaction sa = { .sa_sigaction = tl_on_segv, .sa_flags = SA_SIGINFO | SA_ONSTACK };
	if (sigaltstack(&ss, NULL) == 0) {
		sigaction(SIGSEGV, &sa, NULL);
#ifdef __APPLE__
		sigaction(SIGBUS, &sa, NULL); /* what a guard page raises there */
#endif
	}
	getcontext(&tl_main_ctx);
	tl_ctx_stack(&tl_main_ctx, stack, size);
	tl_main_ctx.uc_link = &tl_back_ctx;
	makecontext(&tl_main_ctx, tl_main_entry, 0);
	TL_ASAN_DO(__sanitizer_start_switch_fiber(&tl_back_fake, stack, size));
	swapcontext(&tl_back_ctx, &tl_main_ctx);
	TL_ASAN_DO(__sanitizer_finish_switch_fiber(tl_back_fake, NULL, NULL));
	return 0;
}
#endif
`
