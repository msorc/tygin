package cgen

// stackC gives the program a large stack, so that deep (non-tail)
// recursion such as building a list of a million elements with
// 'Cons(h, f(t))' does not overflow the 8 MiB the system gives main.
//
// A stack is an mmap'd region reserved with MAP_NORESERVE: it costs
// address space, and memory only for the pages the program touches. A
// guard page at its bottom makes an overflow fault instead of
// corrupting memory. TYGIN_STACK sets the size of main's stack (bytes,
// or with a K, M or G suffix; default 1G; 0 runs main on the system
// stack). TYGIN_TASK_STACK sets the size of each spawned task's stack
// (default 64M), used by the green-thread runtime.
const stackC = `
/* ---- stacks (TYGIN_STACK, TYGIN_TASK_STACK) ---- */
#include <sys/mman.h>
#include <ucontext.h>

#define TL_MAIN_STACK ((size_t)1 << 30)
#define TL_TASK_STACK ((size_t)64 << 20)

/* A size from the environment: "65536", "512K", "256M" or "1G". Unset or
   malformed: def. 0 is kept (main: use the system stack). */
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
	if (v != 0 && v < 65536) v = 65536;
	return (size_t)v;
}

/* Reserved, not committed; NULL if the address space is not there. */
static char *tl_stack_alloc(size_t size) {
	char *p = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
	if (p == MAP_FAILED) return NULL;
	mprotect(p, 4096, PROT_NONE); /* guard page: overflow faults instead of corrupting */
	return p;
}
`

// mainPlain is C main for a program without tasks: it switches to a
// large stack (stackC), runs tl_main there and comes back to return.
//
// A fault in the guard page (or just below it) prints "stack overflow"
// before the program dies of the SIGSEGV as before; the handler runs on
// its own small signal stack.
const mainPlain = `
#include <signal.h>
#include <unistd.h>
static ucontext_t tl_main_ctx, tl_back_ctx;
static char *tl_main_stack;
static void tl_main_entry(void) { tl_main(); }
static void tl_on_segv(int sig, siginfo_t *si, void *uc) {
	(void)uc;
	uintptr_t a = (uintptr_t)si->si_addr, lo = (uintptr_t)tl_main_stack;
	if (a + ((uintptr_t)1 << 20) >= lo && a < lo + 4096) {
		static const char msg[] = "tygin: stack overflow (set TYGIN_STACK to a larger size, e.g. TYGIN_STACK=4G)\n";
		if (write(2, msg, sizeof msg - 1) < 0) {}
	}
	signal(sig, SIG_DFL); /* returning re-runs the access, which now kills the program */
}
int main(void) {
	size_t size = tl_stack_size("TYGIN_STACK", TL_MAIN_STACK);
	char *stack = size ? tl_stack_alloc(size) : NULL;
	if (!stack) { /* TYGIN_STACK=0, or no address space for it */
		tl_main();
		return 0;
	}
	tl_main_stack = stack;
	static char altstack[65536];
	stack_t ss = { .ss_sp = altstack, .ss_size = sizeof altstack };
	struct sigaction sa = { .sa_sigaction = tl_on_segv, .sa_flags = SA_SIGINFO | SA_ONSTACK };
	if (sigaltstack(&ss, NULL) == 0) sigaction(SIGSEGV, &sa, NULL);
	getcontext(&tl_main_ctx);
	tl_main_ctx.uc_stack.ss_sp = stack;
	tl_main_ctx.uc_stack.ss_size = size;
	tl_main_ctx.uc_link = &tl_back_ctx;
	makecontext(&tl_main_ctx, tl_main_entry, 0);
	swapcontext(&tl_back_ctx, &tl_main_ctx);
	return 0;
}
`
