package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Parallel loops (check/parallel.go proves that the iterations are
// independent). The body becomes a C function tl_par_N(env, lo, hi) that
// runs a range of the iterations in an ordinary loop, so the C compiler
// optimizes it as before; env holds the values of the locals it uses.
// They are copied: the body cannot change them, and an array or a record
// copied this way still points to the same buffers. Nothing is moved, so
// nothing is dropped. tl_par_run (parallelC) splits the range.
func (g *gen) parallelFor(b *strings.Builder, s *syntax.ForS) {
	g.par = true
	g.npar++
	id := g.npar
	g.counter++
	n := g.counter
	lo, hi := g.expr(s.Lo), g.expr(s.Hi)
	red := s.Par.Reduce
	fmt.Fprintf(b, "{ int64_t lo_%d = %s; int64_t hi_%d = %s; ", n, lo, n, hi)
	if len(red) > 0 {
		// The blocks: the smallest power of two that makes at most
		// 4096 of them; it depends on the number of iterations only.
		fmt.Fprintf(b, "if (lo_%d < hi_%d) { uint64_t len_%d = (uint64_t)hi_%d - (uint64_t)lo_%d; uint64_t bs_%d = 1; "+
			"while ((len_%d - 1) / bs_%d >= 4096) bs_%d *= 2; int64_t nb_%d = (int64_t)((len_%d - 1) / bs_%d + 1); ",
			n, n, n, n, n, n, n, n, n, n, n, n)
		for i, r := range red {
			t := g.ctype(r.RT)
			fmt.Fprintf(b, "%s *r%d_%d = malloc((size_t)nb_%d * sizeof(%s)); if (!r%d_%d) tl_oom(); ", t, i, n, n, t, i, n)
		}
	}
	fmt.Fprintf(b, "struct tl_penv_%d pe_%d = { 0", id, n)
	for i, c := range s.Par.Captures {
		fmt.Fprintf(b, ", .c%d = %s", i, g.lookup(c.Name))
	}
	if len(red) > 0 {
		fmt.Fprintf(b, ", .lo = lo_%d, .hi = hi_%d, .bs = bs_%d", n, n, n)
		for i := range red {
			fmt.Fprintf(b, ", .r%d = r%d_%d", i, i, n)
		}
		fmt.Fprintf(b, " }; tl_par_run(tl_par_%d, &pe_%d, 0, nb_%d); ", id, n, n)
		// The fixed tree: pairs of neighbours, then pairs of pairs.
		for i, r := range red {
			p := fmt.Sprintf("r%d_%d", i, n)
			fmt.Fprintf(b, "for (int64_t w_%d = 1; w_%d < nb_%d; w_%d *= 2) for (int64_t k_%d = 0; k_%d + w_%d < nb_%d; k_%d += 2 * w_%d) %s[k_%d] = %s; ",
				n, n, n, n, n, n, n, n, n, n, p, n, combine(r.Op, fmt.Sprintf("%s[k_%d]", p, n), fmt.Sprintf("%s[k_%d + w_%d]", p, n, n)))
			v := g.lookup(r.Name)
			fmt.Fprintf(b, "%s = %s; free(%s); ", v, combine(r.Op, v, p+"[0]"), p)
		}
		b.WriteString("} } ")
	} else {
		fmt.Fprintf(b, " }; tl_par_run(tl_par_%d, &pe_%d, lo_%d, hi_%d); } ", id, n, n, n)
	}

	savedEnv, savedLoops := g.env, g.loops
	g.env, g.loops = nil, nil
	var fields, unpack strings.Builder
	for i, c := range s.Par.Captures {
		rt := *c.RT
		rt.Ref = false // the record itself
		fmt.Fprintf(&fields, " %s c%d;", g.ctype(&rt), i)
		v := g.local(c.Name)
		fmt.Fprintf(&unpack, "\t%s %s = pe->c%d;\n", g.ctype(&rt), v, i)
	}
	if len(red) > 0 {
		fields.WriteString(" int64_t lo, hi; uint64_t bs;")
		for i, r := range red {
			fmt.Fprintf(&fields, " %s *r%d;", g.ctype(r.RT), i)
		}
	}
	var shares, start, end strings.Builder // of the reductions
	for i, r := range red {
		t := g.ctype(r.RT)
		v := g.local(r.Name) // the iteration's share
		fmt.Fprintf(&shares, "\t\t%s a%d = %s;\n", t, i, identity(r))
		fmt.Fprintf(&start, " %s %s = %s;", t, v, identity(r))
		fmt.Fprintf(&end, " a%d = %s;", i, combine(r.Op, fmt.Sprintf("a%d", i), v))
	}
	g.counter++
	l := &loopLabels{n: g.counter}
	i := g.local(s.Var)
	g.loops = append(g.loops, l)
	body := g.expr(s.Body)
	cont := ""
	if l.cont {
		cont = fmt.Sprintf(" tl_cont_%d:;", l.n)
	}
	fmt.Fprintf(&g.closures, "\nstruct tl_penv_%d { char none;%s };\n%sstatic void tl_par_%d(const void *env, int64_t lo, int64_t hi) {\n"+
		"\tconst struct tl_penv_%d *pe = env;\n\t(void)pe;\n%s", id, fields.String(), g.line(s.Pos), id, id, unpack.String())
	if len(red) == 0 {
		fmt.Fprintf(&g.closures, "\tfor (int64_t %s = lo; %s < hi; %s++) { (void)%s;%s }\n}\n", i, i, i, body, cont)
	} else {
		// Iterations of blocks lo..hi: each block's shares are combined
		// in index order, from the identity.
		fmt.Fprintf(&g.closures, "\tfor (int64_t tl_b = lo; tl_b < hi; tl_b++) {\n"+
			"\t\tint64_t tl_from = (int64_t)((uint64_t)pe->lo + (uint64_t)tl_b * pe->bs);\n"+
			"\t\tint64_t tl_to = (uint64_t)pe->hi - (uint64_t)tl_from > pe->bs ? (int64_t)((uint64_t)tl_from + pe->bs) : pe->hi;\n%s"+
			"\t\tfor (int64_t %s = tl_from; %s < tl_to; %s++) {%s (void)%s;%s%s }\n",
			shares.String(), i, i, i, start.String(), body, cont, end.String())
		for k := range red {
			fmt.Fprintf(&g.closures, "\t\tpe->r%d[tl_b] = a%d;\n", k, k)
		}
		g.closures.WriteString("\t}\n}\n")
	}
	if g.debug {
		g.closures.WriteString(resetMarker + "\n")
	}
	g.env, g.loops = savedEnv, savedLoops
}

// combine is the C for 'x op y' of a reduction; x and y are names.
// min and max are std/order's: y unless y < x (min: y if y < x).
func combine(op, x, y string) string {
	switch op {
	case "min":
		return fmt.Sprintf("(%s < %s ? %s : %s)", y, x, y, x)
	case "max":
		return fmt.Sprintf("(%s < %s ? %s : %s)", y, x, x, y)
	}
	return fmt.Sprintf("(%s %s %s)", x, op, y)
}

// identity is the C value of a reduction's identity.
func identity(r *syntax.Reduction) string {
	switch r.RT.Kind {
	case syntax.RBool:
		if r.Op == "&&" {
			return "true"
		}
		return "false"
	case syntax.RFloat, syntax.RF32:
		f := ""
		if r.RT.Kind == syntax.RF32 {
			f = "f"
		}
		switch r.Op {
		case "+":
			return "-0.0" + f
		case "*":
			return "1.0" + f
		case "min":
			return "__builtin_inf" + f + "()"
		}
		return "(-__builtin_inf" + f + "())"
	case syntax.RU64:
		if r.Op == "&" || r.Op == "min" {
			return "UINT64_MAX"
		}
		return "(uint64_t)0"
	}
	switch r.Op {
	case "&":
		return "(int64_t)-1"
	case "min":
		return "INT64_MAX"
	case "max":
		return "INT64_MIN"
	}
	return "(int64_t)0"
}

func (g *gen) parSupport() string {
	if !g.par {
		return ""
	}
	return parallelC
}

// parallelC runs parallel loops on a pool of plain threads, apart from
// the green-thread runtime: its workers must not be held up by a long
// chunk, and they wake up now and then, which these never do.
//
// tl_par_run starts alone, with growing chunks, and so finds out what an
// iteration costs. A loop that is over within 5 us never touches the
// pool. After that it estimates the rest, and as soon as that is 20 us or
// more it shares it: it puts a job on the heap and wakes one helper per
// 10 us of remaining work. Waking more would cost more than it gains.
//
// Everyone, the caller too, then claims chunks from the job's counter
// until none is left, and the caller waits until all claimed chunks are
// done. Iterations need not cost the same, so a chunk is at most a share
// of what is left (chunks shrink towards the end) and about 100 us of
// work (and at least 2 us) at the speed of the thread's last one; and whoever finds that the
// rest will take longer than was thought wakes more helpers. The job is counted by reference, since a helper can come by after
// the caller has left; env, on the caller's stack, is read only with a
// claimed chunk in hand, and then the caller is still waiting.
//
// The pool has one thread for every CPU the process may use, the caller
// included (TYGIN_WORKERS overrides that). The first loop that wants help
// starts one thread, which starts the others. They sleep between loops.
// Only one loop at a time gets help: a loop inside a parallel loop, or
// one that another task starts meanwhile, runs on its own thread.
//
// A helper's stack is as large as main's, so a body that fits there fits
// here. -DTL_PAR_EAGER (tests) skips the start alone and makes chunks of
// one iteration, so that the threads really mix.
const parallelC = `
/* ---- parallel loops (TYGIN_PARALLEL) ---- */
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/syscall.h>
#endif
typedef void (*tl_par_fn)(const void *env, int64_t lo, int64_t hi);
typedef struct {
	tl_par_fn f;
	const void *env;
	int64_t lo, n;              /* iterations lo + k for k < n */
	double cost;                /* ns per iteration, the caller's estimate */
	bool shared;                /* helpers may join */
	_Atomic int64_t woken;      /* helpers asked to join */
	_Atomic int64_t next, done; /* the k to claim next; how many have run */
	atomic_int refs;
	int waiting;                /* the caller sleeps on cv (under mu) */
	pthread_mutex_t mu;
	pthread_cond_t cv;
} tl_par_job;
static pthread_mutex_t tl_par_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t tl_par_cv = PTHREAD_COND_INITIALIZER;
static tl_par_job *tl_par_cur; /* the job that takes helpers, under tl_par_mu */
static uint64_t tl_par_gen;    /* its number: a helper joins a job once */
static pthread_once_t tl_par_once = PTHREAD_ONCE_INIT;
static int tl_par_helpers;     /* the pool without the caller */
static pthread_once_t tl_par_started = PTHREAD_ONCE_INIT;
static __thread bool tl_par_inside; /* this thread runs a chunk */

static int64_t tl_par_now(void) {
	struct timespec ts;
	clock_gettime(CLOCK_MONOTONIC, &ts);
	return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}
static void tl_par_relax(void) {
#if defined(__x86_64__) || defined(__i386__)
	__builtin_ia32_pause();
#elif defined(__aarch64__)
	__asm__ volatile("yield");
#endif
}
static void tl_par_size(void) {
	long n = 0;
	const char *s = getenv("TYGIN_WORKERS");
	if (s) n = atol(s);
#ifdef __linux__
	if (n <= 0) { /* the CPUs this process may use, not all there are */
		static unsigned char mask[8192];
		long r = syscall(SYS_sched_getaffinity, 0, sizeof mask, mask);
		for (n = 0; r > 0; r--) n += __builtin_popcount(mask[r - 1]);
	}
#endif
#ifdef _WIN32
	if (n <= 0) n = tl_win_cpus();
#else
	if (n <= 0) n = sysconf(_SC_NPROCESSORS_ONLN);
#endif
	if (n > 1024) n = 1024;
	tl_par_helpers = n > 1 ? (int)n - 1 : 0;
}
static void tl_par_unref(tl_par_job *j) {
	if (atomic_fetch_sub(&j->refs, 1) != 1) return;
	pthread_mutex_destroy(&j->mu);
	pthread_cond_destroy(&j->cv);
	free(j);
}
/* Wakes helpers until there is one per 10 us of a remaining work of ns. */
static void tl_par_wake(tl_par_job *j, double ns) {
	int64_t want = ns / 10000 < (double)tl_par_helpers ? (int64_t)(ns / 10000) : tl_par_helpers;
	int64_t have = atomic_load(&j->woken);
	while (want > have && !atomic_compare_exchange_weak(&j->woken, &have, want)) {}
	for (; have < want; have++) pthread_cond_signal(&tl_par_cv);
}
static void tl_par_work(tl_par_job *j) {
	double cost = j->cost;
	int64_t t = tl_par_now();
	for (;;) {
		int64_t a = atomic_load(&j->next), k;
		do {
			if (a >= j->n) return;
#ifdef TL_PAR_EAGER
			k = 1;
#else
			k = (j->n - a) / (atomic_load_explicit(&j->woken, memory_order_relaxed) + 1);
			if ((double)k * cost < 2000) k = (int64_t)(2000 / cost) + 1; /* else the counter is the bottleneck */
			if ((double)k * cost > 100000) k = (int64_t)(100000 / cost);
			if (k < 1) k = 1;
			if (k > j->n - a) k = j->n - a;
#endif
		} while (!atomic_compare_exchange_weak(&j->next, &a, a + k));
		j->f(j->env, j->lo + a, j->lo + a + k);
		int64_t now = tl_par_now();
		if (now - t > 500) cost = (double)(now - t) / (double)k; /* else mostly the clock's own cost */
		t = now;
		if (j->shared) tl_par_wake(j, cost * (double)(j->n - atomic_load(&j->next)));
		if (atomic_fetch_add(&j->done, k) + k == j->n) {
			pthread_mutex_lock(&j->mu);
			if (j->waiting) pthread_cond_signal(&j->cv);
			pthread_mutex_unlock(&j->mu);
		}
	}
}
static void *tl_par_helper(void *stack) {
	tl_helper_stack = stack;
#ifdef _WIN32
	tl_win_guard();
#else
	char *alt = tl_stack_alloc(65536 + TL_GUARD); /* to report a stack overflow on */
	stack_t ss = { .ss_sp = alt + TL_GUARD, .ss_size = 65536 };
	if (alt) sigaltstack(&ss, NULL);
#endif
	tl_par_inside = true;
	uint64_t seen = 0;
	for (;;) {
		pthread_mutex_lock(&tl_par_mu);
		while (!tl_par_cur || tl_par_gen == seen) pthread_cond_wait(&tl_par_cv, &tl_par_mu);
		seen = tl_par_gen;
		tl_par_job *j = tl_par_cur;
		atomic_fetch_add(&j->refs, 1);
		pthread_mutex_unlock(&tl_par_mu);
		tl_par_work(j);
		tl_par_unref(j);
	}
	return NULL;
}
#ifdef _WIN32
static DWORD WINAPI tl_par_enter(void *f) {
	((void *(*)(void *))f)(NULL);
	return 0;
}
static bool tl_par_thread(void *(*f)(void *)) {
	HANDLE h = CreateThread(NULL, tl_stack_size("TYGIN_STACK", TL_MAIN_STACK), tl_par_enter, (void *)f, STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
	if (h) CloseHandle(h);
	return h != NULL;
}
#else
static bool tl_par_thread(void *(*f)(void *)) {
	size_t size = (tl_stack_size("TYGIN_STACK", TL_MAIN_STACK) + 65535) & ~(size_t)65535;
	char *stack = tl_stack_alloc(size);
	if (!stack) return false; /* no room for more: fewer helpers */
	pthread_attr_t at;
	pthread_t t;
	sigset_t all, old;
	pthread_attr_init(&at);
	pthread_attr_setstack(&at, stack, size);
	pthread_attr_setdetachstate(&at, PTHREAD_CREATE_DETACHED);
	sigfillset(&all);
	sigdelset(&all, SIGSEGV);
	sigdelset(&all, SIGBUS);
	pthread_sigmask(SIG_SETMASK, &all, &old); /* signals go to the program's own threads */
	bool ok = pthread_create(&t, &at, f, stack) == 0;
	pthread_sigmask(SIG_SETMASK, &old, NULL);
	pthread_attr_destroy(&at);
	if (!ok) munmap(stack, size);
	return ok;
}
#endif
static void *tl_par_starter(void *stack) {
	for (int i = 1; i < tl_par_helpers && tl_par_thread(tl_par_helper); i++) {}
	return tl_par_helper(stack);
}
static void tl_par_start(void) { tl_par_thread(tl_par_starter); }

static void tl_par_run(tl_par_fn f, const void *env, int64_t lo, int64_t hi) {
	if (lo >= hi) return;
	uint64_t len = (uint64_t)hi - (uint64_t)lo;
	pthread_once(&tl_par_once, tl_par_size);
	if (tl_par_inside || tl_par_helpers == 0 || len < 2 || len >> 50) {
		f(env, lo, hi);
		return;
	}
	int64_t n = (int64_t)len, a = 0;
	double rest = 1e18, cost = 0;
#ifndef TL_PAR_EAGER
	int64_t t0 = tl_par_now(), before = 0, k = 1;
	for (;;) {
		if (k > (n - a) / 2) k = (n - a + 1) / 2; /* the end may cost more */
		f(env, lo + a, lo + a + k);
		a += k;
		if (a == n) return;
		int64_t t = tl_par_now() - t0;
		cost = (double)(t - before) / (double)k;
		before = t;
		if (cost < (double)t / (double)a) cost = (double)t / (double)a;
		if (t < 5000) { k *= 2; continue; }
		rest = cost * (double)(n - a);
		if (rest >= 20000) break; /* else the estimate is made again after the next chunk */
	}
#endif
	tl_par_job *j = malloc(sizeof *j);
	if (!j) { f(env, lo + a, hi); return; }
	*j = (tl_par_job){ .f = f, .env = env, .lo = lo + a, .n = n - a, .cost = cost, .refs = 1 };
	pthread_mutex_init(&j->mu, NULL);
	pthread_cond_init(&j->cv, NULL);
	pthread_mutex_lock(&tl_par_mu);
	bool mine = !tl_par_cur;
	if (mine) {
		j->shared = true;
		tl_par_cur = j;
		tl_par_gen++;
	}
	pthread_mutex_unlock(&tl_par_mu);
	if (mine) {
		pthread_once(&tl_par_started, tl_par_start);
		tl_par_wake(j, rest);
	} /* else another loop has the pool */
	tl_par_inside = true;
	tl_par_work(j);
	tl_par_inside = false;
	if (mine) {
		pthread_mutex_lock(&tl_par_mu);
		tl_par_cur = NULL;
		pthread_mutex_unlock(&tl_par_mu);
	}
	for (int64_t s = tl_par_now(); atomic_load(&j->done) < j->n && tl_par_now() - s < 20000;) tl_par_relax();
	if (atomic_load(&j->done) < j->n) {
		pthread_mutex_lock(&j->mu);
		j->waiting = 1;
		while (atomic_load(&j->done) < j->n) pthread_cond_wait(&j->cv, &j->mu);
		pthread_mutex_unlock(&j->mu);
	}
	tl_par_unref(j);
}
`
