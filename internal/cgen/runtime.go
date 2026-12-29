package cgen

// runtimeC is the green-thread runtime, included only in programs that
// spawn tasks or use channels.
//
// It is an M:N scheduler: one worker thread per core (TYGIN_WORKERS to
// override) runs many tasks. Each task is a ucontext coroutine on its
// own mmap'd stack, reserved with MAP_NORESERVE so memory is committed
// only as the stack grows, with a guard page below it. Every worker has
// a deque: it pushes and pops its own tasks at the bottom (LIFO, cache
// friendly), and an idle worker steals from the top of another's (FIFO).
//
// Main's thread. C libraries tie state to threads (an OpenGL context),
// and some work only on the process's first one (window systems), so
// main's task always runs there. With one worker that thread is the
// worker. With more it runs nothing but main's task, in addition to the
// N workers: a long task can then not delay main. A wake of main's task
// goes to tlrt_main instead of a deque, so nobody can steal it.
//
// Idle. A worker that finds no task sleeps until a push. The pusher
// counts the task in tlrt_queued, then looks at tlrt_sleepers; the
// worker counts itself there, then looks at tlrt_queued: one of the two
// sees the other, so no push is missed.
//
// Blocking. A task that must wait registers itself while holding the
// locks that guard what it waits for, then switches to its worker's
// scheduler, which releases those locks only after the switch. A waker
// needs one of the locks to find the task, so it always finds the
// task's context fully saved, and no wakeup can slip in between the
// task's last check and its sleep.
//
// Channels are bounded buffers, and every wait is a select: plain send
// and recv are a select of one operation. A waiting operation is a
// waiter node on one of the channel's queues (sends, receives, and the
// two queues of 'closed' arms), pointing at the task's select state,
// whose 'fired' word is claimed with one CAS by whoever completes an
// operation for it (a channel peer, the closer of an endpoint, or the
// timer). The claimer does the operation on the waiter's behalf (hands
// the message over), so a woken select never retries and never loses a
// wakeup that another waiter needed. Nodes that lost the race are
// skipped and unlinked by later peers, or by the task itself, which
// takes all its locks again after waking to unlink what is left. A
// select scans its operations from a random offset, so when several
// are ready each gets its turn.
//
// Closing. close() changes the endpoint counts under the channel lock
// and, under the same lock, wakes what the close lets go: 'closed'
// arms, plain sends once the receiver is gone (their message is
// dropped), and plain recvs once no sender is left and the buffer is
// empty (they stop the program with an error). A select queues its
// waiters under all its channel locks after finding nothing ready, so a
// close either comes before that scan, which then sees it, or after the
// waiter is queued, which the close then wakes: no wakeup is lost.
//
// The poller is a thread started on first use. It sleeps in epoll_wait
// (kevent on macOS, poll(2) elsewhere) until a waited-for fd is readable or writable, or
// the earliest timer is due, and wakes those tasks. Tasks waiting on
// I/O or timers are not counted as blocked, so the deadlock check (every
// live task is blocked on a channel, read from one atomic word) does
// not fire while they wait. stdin (read_int, read_byte) and stdout
// (print) go through it: output is buffered, and the task that writes
// the buffer out parks while the pipe or terminal is full.
const runtimeC = `
/* ---- tygin green-thread runtime (TYGIN_RUNTIME) ---- */
#include <pthread.h>
#ifndef _WIN32
#include <ucontext.h>
#include <sys/mman.h>
#include <poll.h>
#endif
#include <string.h>
#include <stdatomic.h>
#include <unistd.h>
#include <time.h>
#include <sched.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#ifdef _WIN32
#undef TLRT_POLL_FALLBACK` + winPoll + `#ifndef PIPE_BUF
#define PIPE_BUF 4096
#endif
#elif !defined(TLRT_POLL_FALLBACK)
#if defined(__APPLE__)
#include <sys/types.h>
#include <sys/event.h>
#include <sys/select.h>
#define TLRT_KQUEUE 1
#elif defined(__linux__)
#include <sys/epoll.h>
#define TLRT_EPOLL 1
#endif
#endif

/* Under -fsanitize=thread, tell TSan about each switch between stacks.
   Without it TSan crashes. Not every clang defines __SANITIZE_THREAD__. */
#if defined(__SANITIZE_THREAD__)
#define TL_TSAN 1
#elif defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define TL_TSAN 1
#endif
#endif
#ifdef TL_TSAN
void *__tsan_get_current_fiber(void);
void *__tsan_create_fiber(unsigned flags);
void __tsan_destroy_fiber(void *fiber);
void __tsan_switch_to_fiber(void *fiber, unsigned flags);
#define TLRT_FIBER(x) x
#else
#define TLRT_FIBER(x)
#endif

/* Runtime locks are spinlocks: a task may take one and the scheduler
   release it after switching out (on the same thread), which pthread
   mutexes leave to the implementation. Critical sections are tiny. */
typedef atomic_int tlrt_lock;
static void tlrt_lock_take(tlrt_lock *l) {
	while (atomic_exchange_explicit(l, 1, memory_order_acquire))
		while (atomic_load_explicit(l, memory_order_relaxed)) sched_yield();
}
static void tlrt_lock_give(tlrt_lock *l) { atomic_store_explicit(l, 0, memory_order_release); }

/* Stack sizes (stackC): main's task gets TYGIN_STACK, others
   TYGIN_TASK_STACK; reserved per task, committed as used. */
static size_t tlrt_task_stack;

typedef struct tlrt_task {
	ucontext_t ctx;
	void (*fn)(void *);
	void *arg;
	char *stack;
	size_t stack_size;
	int done;
	int is_main;   /* runs on the process's first thread only */
	int chan_wait; /* blocked on channels only (counted by the deadlock check) */
	void *fiber;   /* TSan only */
	void *afake;   /* ASan only: the task's fake stack while switched out */
} tlrt_task;

typedef struct {
	pthread_mutex_t mu;
	tlrt_task **items;
	long head, len, cap;
} tlrt_deque;

typedef struct tlrt_worker {
	ucontext_t sched;
	tlrt_task *cur;
	tlrt_lock **unlock; /* released once the task is switched out */
	int nunlock;
	struct tlrt_task *requeue; /* a task that yielded: queued once it is switched out */
	tlrt_deque q;
	pthread_t th;
	uint64_t rng; /* xorshift state for select's choice among ready arms */
	void *fiber;  /* TSan only */
	void *afake;  /* ASan only: the worker's fake stack while a task runs */
	const void *abot; /* ASan only: the worker's own stack, to switch back to */
	size_t asize;
} tlrt_worker;

static tlrt_worker *tlrt_workers;
static int tlrt_nworkers;
/* Live tasks (high 32 bits) and tasks blocked on channels (low 32 bits),
   in one word so that the deadlock check reads both at one instant. */
static atomic_llong tlrt_counts;
#define TLRT_LIVE ((long long)1 << 32)
static atomic_uint tlrt_rr;
static pthread_mutex_t tlrt_idle_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t tlrt_idle_cv = PTHREAD_COND_INITIALIZER;
static atomic_long tlrt_queued;   /* tasks in the deques */
static atomic_int tlrt_sleepers;  /* workers waiting on tlrt_idle_cv */
/* Main's thread, when it is not a worker (more than one worker). */
static struct {
	int own;                   /* main's thread runs only main's task */
	_Atomic(tlrt_task *) ready; /* main's task, to be resumed */
	atomic_int asleep;
	pthread_mutex_t mu;
	pthread_cond_t cv;
} tlrt_main = { .mu = PTHREAD_MUTEX_INITIALIZER, .cv = PTHREAD_COND_INITIALIZER };
static __thread tlrt_worker *tlrt_self;
/* Set once something outside the tasks can send on a channel (a signal
   watcher, process.go): it tells whether that may still happen, and the
   deadlock check then waits. */
static int (*_Atomic tlrt_hold)(void);
static void tlrt_out_final(void);

/* Stops the program on a runtime error (deadlock, recv with no senders,
   bad input, a failed check, out of memory: tl_stop). Only the first caller goes on: two workers can see the same
   deadlock at once, and exit must not run twice concurrently; later
   callers wait for the exit. The stopped program's stuck tasks still own
   their values, so under ASan it ends with _exit: a leak check of an
   interrupted program would only report them. */
static atomic_int tlrt_dying;
static _Noreturn void tlrt_fatal(int code, const char *msg) {
	if (atomic_exchange(&tlrt_dying, 1)) for (;;) pause();
	tlrt_out_final();
	fputs(msg, stderr);
	tl_trace(code, msg);
	TL_ASAN_DO(_exit(code);)
	tl_exit(code);
}

/* A task may resume on another thread, so thread-locals are read through
   a call the compiler cannot fold across a context switch. */
static __attribute__((noinline)) tlrt_worker *tlrt_me(void) {
	tlrt_worker *w = tlrt_self;
	__asm__ volatile("" : : : "memory");
	return w;
}

/* Queues t on w's deque: at the bottom, where w takes its next task, or
   with front set at the top, behind every task already there (where
   other workers steal from). */
static void tlrt_push_at(tlrt_worker *w, tlrt_task *t, int front) {
	pthread_mutex_lock(&w->q.mu);
	if (w->q.len == w->q.cap) {
		long ncap = w->q.cap ? 2 * w->q.cap : 64;
		tlrt_task **items = malloc(sizeof(tlrt_task *) * (size_t)ncap);
		if (!items) tl_oom();
		for (long i = 0; i < w->q.len; i++) items[i] = w->q.items[(w->q.head + i) % w->q.cap];
		free(w->q.items);
		w->q.items = items, w->q.head = 0, w->q.cap = ncap;
	}
	if (front) {
		w->q.head = (w->q.head + w->q.cap - 1) % w->q.cap;
		w->q.items[w->q.head] = t;
	} else {
		w->q.items[(w->q.head + w->q.len) % w->q.cap] = t;
	}
	w->q.len++;
	atomic_fetch_add(&tlrt_queued, 1);
	pthread_mutex_unlock(&w->q.mu);
	if (atomic_load(&tlrt_sleepers)) {
		pthread_mutex_lock(&tlrt_idle_mu);
		pthread_cond_signal(&tlrt_idle_cv);
		pthread_mutex_unlock(&tlrt_idle_mu);
	}
}

static void tlrt_push(tlrt_worker *w, tlrt_task *t) { tlrt_push_at(w, t, 0); }

/* Main's thread looks this often for its task before it sleeps (tens of
   microseconds). Without it every answer from a task costs a thread
   wake-up: a ping-pong with main took 4 times as long. */
#ifndef TLRT_MAIN_SPIN
#define TLRT_MAIN_SPIN 3000
#endif
static inline void tlrt_relax(void) {
#if defined(__x86_64__) || defined(__i386__)
	__builtin_ia32_pause();
#elif defined(__aarch64__)
	__asm__ volatile("isb"); /* yield does nothing on most cores */
#endif
}

static tlrt_task *tlrt_pop(tlrt_worker *w) { /* own work: newest first */
	tlrt_task *t = NULL;
	pthread_mutex_lock(&w->q.mu);
	if (w->q.len > 0) {
		t = w->q.items[(w->q.head + --w->q.len) % w->q.cap];
		atomic_fetch_sub(&tlrt_queued, 1);
	}
	pthread_mutex_unlock(&w->q.mu);
	return t;
}

static tlrt_task *tlrt_steal(tlrt_worker *self) { /* someone else's: oldest first */
	int start = (int)(atomic_fetch_add(&tlrt_rr, 1) % (unsigned)tlrt_nworkers);
	for (int k = 0; k < tlrt_nworkers; k++) {
		tlrt_worker *w = &tlrt_workers[(start + k) % tlrt_nworkers];
		if (w == self) continue;
		tlrt_task *t = NULL;
		pthread_mutex_lock(&w->q.mu);
		if (w->q.len > 0) {
			t = w->q.items[w->q.head];
			w->q.head = (w->q.head + 1) % w->q.cap;
			w->q.len--;
			atomic_fetch_sub(&tlrt_queued, 1);
		}
		pthread_mutex_unlock(&w->q.mu);
		if (t) return t;
	}
	return NULL;
}

static void tlrt_task_entry(void) {
	tlrt_task *t = tlrt_me()->cur;
	TL_ASAN_DO(tlrt_worker *aw = tlrt_me(); __sanitizer_finish_switch_fiber(NULL, &aw->abot, &aw->asize);)
	t->fn(t->arg);
	t->done = 1;
	TLRT_FIBER(__tsan_switch_to_fiber(tlrt_me()->fiber, 0));
	TL_ASAN_DO(aw = tlrt_me(); __sanitizer_start_switch_fiber(NULL, aw->abot, aw->asize);) /* NULL: this stack is done */
	swapcontext(&t->ctx, &tlrt_me()->sched);
}

static tlrt_task *tlrt_task_new(void (*fn)(void *), void *arg, size_t stack) {
	tlrt_task *t = calloc(1, sizeof *t);
	if (!t) tl_oom();
	t->stack = tl_stack_alloc(stack);
	if (!t->stack) tl_oom();
	t->stack_size = stack;
#ifdef MADV_NOHUGEPAGE
	/* Most tasks touch a few pages of their stack; a transparent huge page
	   would zero and hold 2 MiB for each. */
	if (stack == tlrt_task_stack) madvise(t->stack, stack, MADV_NOHUGEPAGE);
#endif
	t->fn = fn, t->arg = arg;
	getcontext(&t->ctx);
	tl_ctx_stack(&t->ctx, t->stack, stack);
	t->ctx.uc_link = NULL;
	makecontext(&t->ctx, tlrt_task_entry, 0);
	TLRT_FIBER(t->fiber = __tsan_create_fiber(0));
	atomic_fetch_add(&tlrt_counts, TLRT_LIVE);
	return t;
}

static void tlrt_spawn(void (*fn)(void *), void *arg) { tlrt_push(tlrt_me(), tlrt_task_new(fn, arg, tlrt_task_stack)); }

/* Called by the current task holding the n locks in ls, which guard
   everything that can wake it; returns, with them released, once it was
   woken. chan_wait: only channel peers can wake it (no timer, no fd). */
static void tlrt_block(tlrt_lock **ls, int n, int chan_wait) {
	tlrt_worker *w = tlrt_me();
	tlrt_task *t = w->cur;
	t->chan_wait = chan_wait;
	if (chan_wait) atomic_fetch_add(&tlrt_counts, 1);
	w->unlock = ls, w->nunlock = n;
	TLRT_FIBER(__tsan_switch_to_fiber(w->fiber, 0));
	TL_ASAN_DO(__sanitizer_start_switch_fiber(&t->afake, w->abot, w->asize);)
	swapcontext(&t->ctx, &w->sched);
	/* Possibly resumed by another worker: look it up again. */
	TL_ASAN_DO(tlrt_worker *aw = tlrt_me(); __sanitizer_finish_switch_fiber(t->afake, &aw->abot, &aw->asize);)
}

/* Makes a blocked task runnable; called with a lock it blocked under. */
static void tlrt_wake(tlrt_task *t) {
	if (t->chan_wait) atomic_fetch_sub(&tlrt_counts, 1);
	if (t->is_main && tlrt_main.own) {
		atomic_store(&tlrt_main.ready, t);
		if (atomic_load(&tlrt_main.asleep)) {
			pthread_mutex_lock(&tlrt_main.mu);
			pthread_cond_signal(&tlrt_main.cv);
			pthread_mutex_unlock(&tlrt_main.mu);
		}
		return;
	}
	tlrt_worker *w = tlrt_me(); /* NULL on the poller thread */
	if (!w) w = &tlrt_workers[atomic_fetch_add(&tlrt_rr, 1) % (unsigned)tlrt_nworkers];
	tlrt_push(w, t);
}

/* A pseudo-random number from the current worker's generator (only
   that worker's thread touches it). */
static uint32_t tlrt_rand(void) {
	tlrt_worker *w = tlrt_me();
	uint64_t x = w->rng;
	x ^= x << 13, x ^= x >> 7, x ^= x << 17;
	w->rng = x;
	return (uint32_t)(x >> 32);
}

/* Runs t on this thread until it waits or ends; tells whether it ended. */
static int tlrt_resume(tlrt_worker *w, tlrt_task *t) {
	w->cur = t;
	TLRT_FIBER(__tsan_switch_to_fiber(t->fiber, 0));
	TL_ASAN_DO(__sanitizer_start_switch_fiber(&w->afake, t->stack, t->stack_size);)
	swapcontext(&w->sched, &t->ctx);
	TL_ASAN_DO(__sanitizer_finish_switch_fiber(w->afake, NULL, NULL);)
	w->cur = NULL;
	int done = t->done; /* read before giving the locks: then t may run, or end, elsewhere */
	if (w->nunlock) {
		/* Copy first: once a lock is given, the task may run elsewhere. */
		int n = w->nunlock;
		tlrt_lock *ls[n];
		memcpy(ls, w->unlock, sizeof ls);
		w->nunlock = 0;
		for (int i = 0; i < n; i++) tlrt_lock_give(ls[i]);
	}
	if (w->requeue) { /* switched out by yield_now: now another worker may take it */
		tlrt_task *r = w->requeue;
		w->requeue = NULL;
		tlrt_push_at(w, r, 1);
	}
	if (done) {
		TLRT_FIBER(__tsan_destroy_fiber(t->fiber));
		tl_stack_free(&t->ctx, t->stack, t->stack_size);
		free(t);
		if (atomic_fetch_sub(&tlrt_counts, TLRT_LIVE) >> 32 == 1) {
			pthread_mutex_lock(&tlrt_idle_mu);
			pthread_cond_broadcast(&tlrt_idle_cv);
			pthread_mutex_unlock(&tlrt_idle_mu);
		}
	}
	return done;
}

#ifndef _WIN32
/* A fault in the guard page of a task's stack (or just below it) says so
   before the program dies of the signal, as in a program without tasks
   (mainPlain). A handler needs a stack of its own, for each thread. ASan
   has its own handler and report. */
#include <signal.h>
static void tlrt_on_segv(int sig, siginfo_t *si, void *uc) {
	(void)uc;
	tlrt_worker *w = tlrt_self;
	uintptr_t a = (uintptr_t)si->si_addr, lo = (uintptr_t)(tl_helper_stack ? tl_helper_stack : w && w->cur ? w->cur->stack : NULL);
	if (lo && a + ((uintptr_t)1 << 20) >= lo && a < lo + TL_GUARD) {
		static const char msg[] = "tygin: stack overflow (set TYGIN_STACK or, for tasks, TYGIN_TASK_STACK to a larger size, e.g. TYGIN_STACK=4G)\n";
		if (write(2, msg, sizeof msg - 1) < 0) {}
		tl_trace_overflow(sig);
	}
	signal(sig, SIG_DFL); /* returning re-runs the access, which now kills the program */
}
static void tlrt_guard(void) {
#ifndef TL_ASAN
	char *alt = tl_stack_alloc(65536 + TL_GUARD);
	if (!alt) return;
	stack_t ss = { .ss_sp = alt + TL_GUARD, .ss_size = 65536 };
	if (sigaltstack(&ss, NULL) != 0) return;
	struct sigaction sa = { .sa_sigaction = tlrt_on_segv, .sa_flags = SA_SIGINFO | SA_ONSTACK };
	sigaction(SIGSEGV, &sa, NULL);
#ifdef __APPLE__
	sigaction(SIGBUS, &sa, NULL); /* what a guard page raises there */
#endif
#endif
}
#endif

/* How long a worker without a task sleeps, in ns: from 1 ms, doubled up to
   128 ms. With 1 ms always, 32 workers took 14% of a CPU to do nothing. */
#define TLRT_NAP_MIN 1000000L
#define TLRT_NAP_MAX 128000000L

static void *tlrt_worker_main(void *p) {
	tlrt_worker *w = p;
	tlrt_self = w;
#ifndef _WIN32
	tlrt_guard();
#endif
	TLRT_FIBER(w->fiber = __tsan_get_current_fiber());
	long nap = TLRT_NAP_MIN;
	for (;;) {
		tlrt_task *t = tlrt_pop(w);
		if (!t) t = tlrt_steal(w);
		if (t) {
			tlrt_resume(w, t);
			nap = TLRT_NAP_MIN;
			continue;
		}
		long long c = atomic_load(&tlrt_counts);
		long long live = c >> 32, blocked = c & 0xffffffff;
		if (live == 0) break;
		if (live == blocked) {
			/* With a signal watcher, c may be old by the time hold says
			   that nobody watches any more: look again. */
			int (*hold)(void) = atomic_load(&tlrt_hold);
			if (!hold || (!hold() && atomic_load(&tlrt_counts) == c))
				tlrt_fatal(3, "tygin: deadlock: every task is waiting on a channel\n");
		}
		/* A new task wakes a sleeper, and the worker whose task was the last
		   to end or to block has just made the two checks above. The timeout
		   is for the deadlocks that no worker sees at once: where main was
		   the last to block (it has its own thread), or a signal watcher
		   held. They can wait, so it grows while there is nothing to do. */
		struct timespec ts;
		clock_gettime(CLOCK_REALTIME, &ts);
		ts.tv_nsec += nap;
		if (nap < TLRT_NAP_MAX) nap *= 2;
		if (ts.tv_nsec >= 1000000000) ts.tv_sec++, ts.tv_nsec -= 1000000000;
		pthread_mutex_lock(&tlrt_idle_mu);
		atomic_fetch_add(&tlrt_sleepers, 1);
		if (atomic_load(&tlrt_queued) == 0) pthread_cond_timedwait(&tlrt_idle_cv, &tlrt_idle_mu, &ts);
		atomic_fetch_sub(&tlrt_sleepers, 1);
		pthread_mutex_unlock(&tlrt_idle_mu);
	}
	return NULL;
}

/* The process's first thread when there are other workers: runs main's
   task t and nothing else. Tasks that main spawns or wakes go to this
   worker's deque, where the others steal them. */
static void tlrt_main_thread(tlrt_worker *w, tlrt_task *t) {
	tlrt_self = w;
#ifndef _WIN32
	tlrt_guard();
#endif
	TLRT_FIBER(w->fiber = __tsan_get_current_fiber());
	while (!tlrt_resume(w, t)) {
		for (int i = 0; i < TLRT_MAIN_SPIN && !atomic_load_explicit(&tlrt_main.ready, memory_order_relaxed); i++) tlrt_relax();
		if (!atomic_load(&tlrt_main.ready)) {
			pthread_mutex_lock(&tlrt_main.mu);
			atomic_store(&tlrt_main.asleep, 1);
			while (!atomic_load(&tlrt_main.ready)) pthread_cond_wait(&tlrt_main.cv, &tlrt_main.mu);
			atomic_store(&tlrt_main.asleep, 0);
			pthread_mutex_unlock(&tlrt_main.mu);
		}
		atomic_store(&tlrt_main.ready, NULL);
	}
}

/* ---- select state, timers and the poller ---- */

typedef struct tlrt_sel {
	atomic_int fired; /* -1 while waiting; then the index of the operation done */
	tlrt_task *task;
} tlrt_sel;

/* The fired word is claimed once: by a channel peer that did operation
   idx for the task, by the timer (idx = number of operations), or by the
   closer of a channel (TLRT_DEAD for a plain recv that cannot get one). */
static int tlrt_claim(tlrt_sel *s, int idx) {
	int none = -1;
	return atomic_compare_exchange_strong(&s->fired, &none, idx);
}

typedef struct tlrt_timer {
	int64_t at; /* CLOCK_MONOTONIC, ns */
	tlrt_sel *sel;
	int idx;
	long heap; /* position in the heap, -1 once out of it */
} tlrt_timer;

/* A task waiting until fd is ready for events (POLLIN, POLLOUT). */
typedef struct tlrt_fdwait {
	int fd;
	short events;
	tlrt_task *task;
	struct tlrt_fdwait *next;
	tlrt_sel *sel; /* with a deadline: the wait is one select of the fd (idx 0) and the timer (idx 1) */
#ifdef TLRT_KQUEUE
	int selected; /* kqueue refused fd: the poller watches it with select */
#endif
} tlrt_fdwait;

/* Guarded by mu: the timer heap and the tasks waiting on fds. Lock order:
   channel locks (by address), then mu. With epoll, an fd's registered
   events are always the union of its waiters' events. With kqueue a
   registration is for one event (EV_ONESHOT), one per direction, and
   every wait adds it again. */
static struct {
	tlrt_lock mu;
	tlrt_timer **heap;
	long nheap, capheap;
	tlrt_fdwait *fds;
	int started, stop;
	pthread_t th;
#ifdef _WIN32
	HANDLE wake; /* interrupts the poller's wait */
#else
	int pipe[2]; /* a byte on it interrupts the poller's wait */
#endif
#ifdef TLRT_EPOLL
	int ep;
#elif defined(TLRT_KQUEUE)
	int kq;
#endif
} tlrt_io;

static int64_t tlrt_now(void) {
	struct timespec ts;
	clock_gettime(CLOCK_MONOTONIC, &ts);
	return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

static void tlrt_heap_set(long i, tlrt_timer *t) { tlrt_io.heap[i] = t, t->heap = i; }

static void tlrt_heap_fix(long i) { /* restores the min-heap around position i */
	tlrt_timer **h = tlrt_io.heap;
	while (i > 0 && h[(i - 1) / 2]->at > h[i]->at) {
		tlrt_timer *p = h[(i - 1) / 2];
		tlrt_heap_set((i - 1) / 2, h[i]);
		tlrt_heap_set(i, p);
		i = (i - 1) / 2;
	}
	for (;;) {
		long l = 2 * i + 1, r = l + 1, m = i;
		if (l < tlrt_io.nheap && h[l]->at < h[m]->at) m = l;
		if (r < tlrt_io.nheap && h[r]->at < h[m]->at) m = r;
		if (m == i) return;
		tlrt_timer *x = h[m];
		tlrt_heap_set(m, h[i]);
		tlrt_heap_set(i, x);
		i = m;
	}
}

static void tlrt_heap_remove(tlrt_timer *t) {
	long i = t->heap;
	tlrt_io.nheap--;
	if (i != tlrt_io.nheap) {
		tlrt_heap_set(i, tlrt_io.heap[tlrt_io.nheap]);
		tlrt_heap_fix(i);
	}
	t->heap = -1;
}

static void tlrt_poke(void) { /* with mu held */
#ifdef _WIN32
	SetEvent(tlrt_io.wake);
#else
	char b = 1;
	if (write(tlrt_io.pipe[1], &b, 1) < 0) { /* full: a wakeup is pending anyway */ }
#endif
}

static void tlrt_heap_add(tlrt_timer *t) {
	if (tlrt_io.nheap == tlrt_io.capheap) {
		tlrt_io.capheap = tlrt_io.capheap ? 2 * tlrt_io.capheap : 64;
		tlrt_io.heap = realloc(tlrt_io.heap, sizeof(tlrt_timer *) * (size_t)tlrt_io.capheap);
		if (!tlrt_io.heap) tl_oom();
	}
	tlrt_heap_set(tlrt_io.nheap++, t);
	tlrt_heap_fix(t->heap);
	if (t->heap == 0) tlrt_poke(); /* the poller may be sleeping past it */
}

/* The events the tasks waiting on fd want (with mu held). */
static short tlrt_fd_mask(int fd) {
	short m = 0;
	for (tlrt_fdwait *w = tlrt_io.fds; w; w = w->next)
		if (w->fd == fd) m |= w->events;
	return m;
}

/* Unlinks the tasks waiting on fd for one of the events in rev (with mu
   held) and returns them as a list for tlrt_fd_wake_all. An error or
   hangup takes them all: their next read or write will see it. */
static tlrt_fdwait *tlrt_fd_take(int fd, short rev) {
	if (rev & (POLLERR | POLLHUP | POLLNVAL)) rev |= POLLIN | POLLOUT;
	tlrt_fdwait *got = NULL;
	for (tlrt_fdwait **p = &tlrt_io.fds; *p;) {
		tlrt_fdwait *w = *p;
		if (w->fd != fd || !(w->events & rev)) { p = &w->next; continue; }
		*p = w->next;
		w->next = got;
		got = w;
	}
	return got;
}
static void tlrt_fd_wake_all(tlrt_fdwait *w) {
	while (w) {
		tlrt_fdwait *next = w->next;
		/* A timed wait wakes once: the timer may have claimed it first. */
		if (!w->sel || tlrt_claim(w->sel, 0)) tlrt_wake(w->task); /* last: the node lives on the task's stack */
		w = next;
	}
}

#ifdef TLRT_EPOLL
static unsigned tlrt_ep_events(short m) { return (m & POLLIN ? EPOLLIN : 0) | (m & POLLOUT ? EPOLLOUT : 0); }
#endif

#ifdef TLRT_EPOLL
/* Registers fd for the events m with epoll, given that the waiters
   wanted old. A timed wait that timed out leaves its registration
   behind (the poller drops it at the next event), so with no waiters
   the fd may already be registered: modify it then. */
static int tlrt_ep_set(int fd, short old, short m) {
	struct epoll_event ev = { .events = tlrt_ep_events(m), .data.fd = fd };
	int r = epoll_ctl(tlrt_io.ep, old ? EPOLL_CTL_MOD : EPOLL_CTL_ADD, fd, &ev);
	if (r != 0 && errno == EEXIST) r = epoll_ctl(tlrt_io.ep, EPOLL_CTL_MOD, fd, &ev);
	else if (r != 0 && errno == ENOENT) r = epoll_ctl(tlrt_io.ep, EPOLL_CTL_ADD, fd, &ev);
	return r == 0;
}
#endif

#ifdef TLRT_KQUEUE
/* Registers fd for one report of events. 1: done. 0: take fd as ready,
   and let the read or write say why (a pipe without a reader). -1:
   kqueue does not take this kind of fd (a device such as /dev/tty), so
   the poller selects on it instead. */
static int tlrt_kq_add(int fd, short events) {
	struct kevent ev[2];
	int n = 0;
	if (events & POLLIN) {
		EV_SET(&ev[n], fd, EVFILT_READ, EV_ADD | EV_ONESHOT, 0, 0, NULL); /* a statement, not an expression */
		n++;
	}
	if (events & POLLOUT) {
		EV_SET(&ev[n], fd, EVFILT_WRITE, EV_ADD | EV_ONESHOT, 0, 0, NULL); /* a statement, not an expression */
		n++;
	}
	if (kevent(tlrt_io.kq, ev, n, NULL, 0, NULL) == 0) return 1;
	int refused = errno == EINVAL || errno == ENOTSUP || errno == ENODEV;
	return refused && fd < FD_SETSIZE && tlrt_io.kq < FD_SETSIZE ? -1 : 0;
}
#endif

static void *tlrt_poller(void *arg) {
	(void)arg;
#if !defined(TLRT_EPOLL) && !defined(TLRT_KQUEUE) && !defined(_WIN32)
	struct pollfd *pfd = NULL;
	long cap = 0;
#endif
	for (;;) {
		tlrt_lock_take(&tlrt_io.mu);
		if (tlrt_io.stop) {
			tlrt_lock_give(&tlrt_io.mu);
			break;
		}
		int64_t now = tlrt_now();
		while (tlrt_io.nheap > 0 && tlrt_io.heap[0]->at <= now) {
			tlrt_timer *t = tlrt_io.heap[0];
			tlrt_heap_remove(t);
			if (tlrt_claim(t->sel, t->idx)) tlrt_wake(t->sel->task);
		}
		int timeout = -1;
		if (tlrt_io.nheap > 0) {
			int64_t ms = (tlrt_io.heap[0]->at - now + 999999) / 1000000;
			timeout = ms > 1000000 ? 1000000 : (int)ms;
		}
#ifdef _WIN32 /* the thread that reads stdin wakes its waiters itself */
		int64_t ns = timeout < 0 ? -1 : tlrt_io.heap[0]->at - now;
		tlrt_lock_give(&tlrt_io.mu);
		tl_win_wait(tlrt_io.wake, ns);
#elif defined(TLRT_EPOLL)
		tlrt_lock_give(&tlrt_io.mu);
		struct epoll_event ev[64];
		int k = epoll_wait(tlrt_io.ep, ev, 64, timeout);
		tlrt_lock_take(&tlrt_io.mu);
		for (int i = 0; i < k; i++) {
			int fd = ev[i].data.fd;
			if (fd == tlrt_io.pipe[0]) {
				char buf[64];
				while (read(fd, buf, sizeof buf) > 0) {}
				continue;
			}
			/* Nobody waits on fd any more (a timed wait gave up after the
			   event was harvested): it may be closed already, so leave it alone. */
			if (!tlrt_fd_mask(fd)) continue;
			unsigned e = ev[i].events;
			tlrt_fdwait *woken = tlrt_fd_take(fd, (short)((e & EPOLLIN ? POLLIN : 0) | (e & EPOLLOUT ? POLLOUT : 0) | (e & EPOLLERR ? POLLERR : 0) | (e & EPOLLHUP ? POLLHUP : 0)));
			/* Update the registration before waking anyone: a woken task
			   may close fd at once (and its number be reused). */
			short m = tlrt_fd_mask(fd); /* what the remaining waiters want */
			struct epoll_event re = { .events = tlrt_ep_events(m), .data.fd = fd };
			epoll_ctl(tlrt_io.ep, m ? EPOLL_CTL_MOD : EPOLL_CTL_DEL, fd, &re);
			tlrt_fd_wake_all(woken);
		}
		tlrt_lock_give(&tlrt_io.mu);
#elif defined(TLRT_KQUEUE)
		fd_set rd, wr;
		FD_ZERO(&rd);
		FD_ZERO(&wr);
		int nsel = 0;
		for (tlrt_fdwait *w = tlrt_io.fds; w; w = w->next) {
			if (!w->selected) continue;
			if (w->events & POLLIN) FD_SET(w->fd, &rd);
			if (w->events & POLLOUT) FD_SET(w->fd, &wr);
			if (w->fd >= nsel) nsel = w->fd + 1;
		}
		tlrt_lock_give(&tlrt_io.mu);
		struct timespec ts = { timeout / 1000, (long)(timeout % 1000) * 1000000 };
		int nfds = nsel;
		if (nfds) { /* sleep in select, on those and on the kqueue itself */
			struct timeval tv = { timeout / 1000, (timeout % 1000) * 1000 };
			FD_SET(tlrt_io.kq, &rd);
			if (tlrt_io.kq >= nfds) nfds = tlrt_io.kq + 1;
			if (select(nfds, &rd, &wr, NULL, timeout < 0 ? NULL : &tv) < 0) {
				FD_ZERO(&rd); /* a given-up wait's fd was closed: build the sets again */
				FD_ZERO(&wr);
			}
			ts.tv_sec = 0, ts.tv_nsec = 0;
		}
		struct kevent ev[64];
		int k = kevent(tlrt_io.kq, NULL, 0, ev, 64, timeout < 0 && !nsel ? NULL : &ts);
		tlrt_lock_take(&tlrt_io.mu);
		for (int fd = 0; fd < nsel; fd++) {
			short rev = (short)((FD_ISSET(fd, &rd) ? POLLIN : 0) | (FD_ISSET(fd, &wr) ? POLLOUT : 0));
			if (rev) tlrt_fd_wake_all(tlrt_fd_take(fd, rev));
		}
		for (int i = 0; i < k; i++) {
			int fd = (int)ev[i].ident;
			if (fd == tlrt_io.pipe[0]) {
				char buf[64];
				while (read(fd, buf, sizeof buf) > 0) {}
				continue;
			}
			/* An event left from a wait that gave up finds nobody, or
			   wakes a later waiter early, which checks again. */
			tlrt_fd_wake_all(tlrt_fd_take(fd, ev[i].filter == EVFILT_READ ? POLLIN : POLLOUT));
		}
		tlrt_lock_give(&tlrt_io.mu);
#else
		long n = 1;
		for (tlrt_fdwait *w = tlrt_io.fds; w; w = w->next) n++;
		if (n > cap) {
			cap = 2 * n;
			pfd = realloc(pfd, sizeof *pfd * (size_t)cap);
			if (!pfd) tl_oom();
		}
		pfd[0] = (struct pollfd){ tlrt_io.pipe[0], POLLIN, 0 };
		n = 1;
		for (tlrt_fdwait *w = tlrt_io.fds; w; w = w->next) pfd[n++] = (struct pollfd){ w->fd, w->events, 0 };
		tlrt_lock_give(&tlrt_io.mu);
		poll(pfd, (nfds_t)n, timeout);
		tlrt_lock_take(&tlrt_io.mu);
		if (pfd[0].revents) {
			char buf[64];
			while (read(pfd[0].fd, buf, sizeof buf) > 0) {}
		}
		for (long i = 1; i < n; i++)
			if (pfd[i].revents) tlrt_fd_wake_all(tlrt_fd_take(pfd[i].fd, pfd[i].revents));
		tlrt_lock_give(&tlrt_io.mu);
#endif
	}
#if !defined(TLRT_EPOLL) && !defined(TLRT_KQUEUE) && !defined(_WIN32)
	free(pfd);
#endif
	return NULL;
}

static void tlrt_io_start(void) { /* with mu held */
	if (tlrt_io.started) return;
	tlrt_io.started = 1;
#ifdef _WIN32
	tlrt_io.wake = CreateEventW(NULL, FALSE, FALSE, NULL);
	if (!tlrt_io.wake) tl_oom();
#else
	if (pipe(tlrt_io.pipe) != 0) tl_oom();
	for (int i = 0; i < 2; i++) {
		fcntl(tlrt_io.pipe[i], F_SETFL, fcntl(tlrt_io.pipe[i], F_GETFL) | O_NONBLOCK);
		fcntl(tlrt_io.pipe[i], F_SETFD, FD_CLOEXEC);
	}
#endif
#ifdef TLRT_EPOLL
	tlrt_io.ep = epoll_create1(EPOLL_CLOEXEC);
	if (tlrt_io.ep < 0) tl_oom();
	struct epoll_event ev = { .events = EPOLLIN, .data.fd = tlrt_io.pipe[0] };
	epoll_ctl(tlrt_io.ep, EPOLL_CTL_ADD, tlrt_io.pipe[0], &ev);
#elif defined(TLRT_KQUEUE)
	tlrt_io.kq = kqueue();
	if (tlrt_io.kq < 0) tl_oom();
	fcntl(tlrt_io.kq, F_SETFD, FD_CLOEXEC);
	struct kevent ev;
	EV_SET(&ev, tlrt_io.pipe[0], EVFILT_READ, EV_ADD, 0, 0, NULL);
	kevent(tlrt_io.kq, &ev, 1, NULL, 0, NULL);
#endif
	if (pthread_create(&tlrt_io.th, NULL, tlrt_poller, NULL) != 0) tl_oom();
}

/* Parks the current task until fd may be read (POLLIN) or written
   (POLLOUT) without blocking. It may return early (the caller checks
   again); a level-triggered poll set reports readiness that came before
   the registration, so none is missed. */
static void tlrt_wait_fd_unlock(int fd, short events, tlrt_lock *held) {
	tlrt_lock_take(&tlrt_io.mu);
	tlrt_io_start();
	/* register: runtime_test.go puts its check here */
#ifdef _WIN32
	if (fd != 0 || atomic_load(&tlrt_typed.st) != 1) { /* the bytes have come since */
		tlrt_lock_give(&tlrt_io.mu);
		if (held) tlrt_lock_give(held);
		return;
	}
#elif defined(TLRT_KQUEUE)
	int how = tlrt_kq_add(fd, events);
	if (!how) {
		tlrt_lock_give(&tlrt_io.mu);
		if (held) tlrt_lock_give(held);
		return;
	}
	if (how < 0) tlrt_poke(); /* the poller rebuilds its sets */
#else
	short old = tlrt_fd_mask(fd);
	if ((old | events) != old) {
#ifdef TLRT_EPOLL
		if (!tlrt_ep_set(fd, old, old | events)) {
			tlrt_lock_give(&tlrt_io.mu); /* not pollable (a regular file): always ready */
			if (held) tlrt_lock_give(held);
			return;
		}
#else
		tlrt_poke(); /* the poller rebuilds its set */
#endif
	}
#endif
	tlrt_fdwait me = { fd, events, tlrt_me()->cur, tlrt_io.fds };
#ifdef TLRT_KQUEUE
	me.selected = how < 0;
#endif
	tlrt_io.fds = &me;
	/* Keep the input buffer locked from the empty check through
	   registration. Otherwise another reader can drain the fd before
	   this task parks, leaving unread bytes in the shared buffer. */
	tlrt_lock *ls[2] = { &tlrt_io.mu, held };
	tlrt_block(ls, held ? 2 : 1, 0);
}

static void tlrt_wait_fd(int fd, short events) {
	tlrt_wait_fd_unlock(fd, events, NULL);
}

#ifdef _WIN32
static int __attribute__((unused)) tlrt_wait_fd_until(int fd, short events, int64_t at) { return 0; } /* for conns */
#else
/* tlrt_wait_fd with a deadline: also wakes at at (CLOCK_MONOTONIC, ns).
   Returns 1 if the deadline passed, else 0 (fd ready, or woken early:
   the caller checks again). The fd and the timer share one fired word,
   claimed by one CAS, so the task is woken exactly once, by whichever
   comes first; afterwards it takes the node and the timer out of the
   poller's lists (both are on its stack) under mu. */
static int tlrt_wait_fd_until(int fd, short events, int64_t at) {
	if (tlrt_now() >= at) return 1;
	tlrt_lock_take(&tlrt_io.mu);
	tlrt_io_start();
#ifdef TLRT_KQUEUE
	int how = tlrt_kq_add(fd, events);
	if (!how) {
		tlrt_lock_give(&tlrt_io.mu);
		return tlrt_now() >= at;
	}
	if (how < 0) tlrt_poke();
#else
	short old = tlrt_fd_mask(fd);
	if ((old | events) != old) {
#ifdef TLRT_EPOLL
		if (!tlrt_ep_set(fd, old, old | events)) {
			tlrt_lock_give(&tlrt_io.mu); /* not pollable: always ready */
			return tlrt_now() >= at;
		}
#else
		tlrt_poke();
#endif
	}
#endif
	tlrt_sel sel;
	atomic_init(&sel.fired, -1);
	sel.task = tlrt_me()->cur;
	tlrt_fdwait me = { fd, events, sel.task, tlrt_io.fds, &sel };
#ifdef TLRT_KQUEUE
	me.selected = how < 0;
#endif
	tlrt_io.fds = &me;
	tlrt_timer tm = { .at = at, .sel = &sel, .idx = 1 };
	tlrt_heap_add(&tm);
	tlrt_lock *ls[1] = { &tlrt_io.mu };
	tlrt_block(ls, 1, 0);
	tlrt_lock_take(&tlrt_io.mu);
	if (tm.heap >= 0) tlrt_heap_remove(&tm);
	for (tlrt_fdwait **p = &tlrt_io.fds; *p; p = &(*p)->next)
		if (*p == &me) {
			*p = me.next;
			break;
		}
	int timed_out = atomic_load(&sel.fired) == 1;
#ifdef TLRT_EPOLL
	/* The timer won, so the poller has not updated the registration:
	   drop it now if nobody else waits on fd, before the caller can
	   close fd and its number be reused. */
	if (timed_out && !tlrt_fd_mask(fd)) epoll_ctl(tlrt_io.ep, EPOLL_CTL_DEL, fd, NULL);
#endif
	tlrt_lock_give(&tlrt_io.mu);
	return timed_out;
}
#endif

#ifdef _WIN32` + winRead + `#else
/* Whether fd is ready for events now (or has an error to report). */
static int tlrt_ready(int fd, short events) {
	struct pollfd p = { fd, events, 0 };
	int r;
	while ((r = poll(&p, 1, 0)) < 0 && errno == EINTR) {}
#ifdef TLRT_KQUEUE
	/* macOS's poll does not take devices; select does. */
	if (r > 0 && (p.revents & POLLNVAL) && fd < FD_SETSIZE) {
		fd_set set;
		FD_ZERO(&set);
		FD_SET(fd, &set);
		struct timeval now = { 0, 0 };
		r = select(fd + 1, events & POLLIN ? &set : NULL, events & POLLOUT ? &set : NULL, NULL, &now);
	}
#endif
	return r != 0;
}
#endif

/* ---- stdout ---- */

/* print appends to one of two buffers. A task that fills the current
   one past TLRT_OUTFLUSH (or ends a line on a terminal) becomes the
   flusher: it swaps the buffers and writes the full one out with
   tlrt_write_all, parking while the pipe has no room, as other tasks go
   on printing into the other buffer. A task that finds that buffer full
   too waits for the flusher. Programs without tasks use stdio. */
#define TLRT_OUTCAP 16384
#define TLRT_OUTFLUSH 4096

typedef struct tlrt_outwait {
	tlrt_task *task;
	struct tlrt_outwait *next;
} tlrt_outwait;

static struct {
	tlrt_lock mu;
	char buf[2][TLRT_OUTCAP];
	int cur;  /* the buffer being filled */
	long len; /* bytes in it */
	int busy; /* a task is writing the other one out */
	int tty;  /* stdout is a terminal: flush at the end of each line */
	tlrt_outwait *waiters;
} tlrt_out;

/* Writes all of p to fd from a task: while fd has no room, the task
   parks on the poller instead of blocking its worker. A pipe that polls
   writable takes a write of PIPE_BUF bytes without blocking. */
static void tlrt_write_all(int fd, const char *p, int64_t n) {
	while (n > 0) {
		if (!tlrt_ready(fd, POLLOUT)) {
			tlrt_wait_fd(fd, POLLOUT);
			continue;
		}
		ssize_t r = write(fd, p, (size_t)(n < PIPE_BUF ? n : PIPE_BUF));
		if (r > 0) p += r, n -= r;
		else if (r < 0 && errno != EINTR && errno != EAGAIN) return; /* nowhere to write: drop it */
	}
}

/* Called with mu held and busy just set; returns with mu held and busy
   clear, having woken the tasks that waited for room. */
static void tlrt_out_flush(void) {
	for (int round = 0; round < 4 && tlrt_out.len > 0; round++) {
		const char *p = tlrt_out.buf[tlrt_out.cur];
		long n = tlrt_out.len;
		tlrt_out.cur ^= 1, tlrt_out.len = 0;
		tlrt_lock_give(&tlrt_out.mu);
		tlrt_write_all(1, p, n);
		tlrt_lock_take(&tlrt_out.mu);
		if (tlrt_out.len < TLRT_OUTFLUSH && !tlrt_out.tty) break;
	}
	tlrt_out.busy = 0;
	tlrt_outwait *w = tlrt_out.waiters;
	tlrt_out.waiters = NULL;
	while (w) {
		tlrt_outwait *next = w->next;
		tlrt_wake(w->task); /* last: the node lives on the task's stack */
		w = next;
	}
}

/* Prints n bytes of p, and a newline if nl, as one piece (if it fits a
   buffer), so that lines of different tasks do not mix. */
static void tlrt_out_put(const char *p, int64_t n, int nl) {
	while (n > 0 || nl) {
		long k = n < TLRT_OUTCAP - 1 ? (long)n : TLRT_OUTCAP - 1;
		int last = k == n && nl;
		tlrt_lock_take(&tlrt_out.mu);
		if (tlrt_out.len + k + last > TLRT_OUTCAP) {
			if (tlrt_out.busy) { /* both buffers are full: wait for the flusher */
				tlrt_outwait me = { tlrt_me()->cur, tlrt_out.waiters };
				tlrt_out.waiters = &me;
				tlrt_lock *ls[1] = { &tlrt_out.mu };
				tlrt_block(ls, 1, 0);
			} else {
				tlrt_out.busy = 1;
				tlrt_out_flush();
				tlrt_lock_give(&tlrt_out.mu);
			}
			continue;
		}
		char *b = tlrt_out.buf[tlrt_out.cur] + tlrt_out.len;
		memcpy(b, p, (size_t)k);
		if (last) b[k] = '\n';
		tlrt_out.len += k + last;
		int line = last || memchr(p, '\n', (size_t)k) != NULL;
		p += k, n -= k;
		if (last) nl = 0;
		if (!tlrt_out.busy && (tlrt_out.len >= TLRT_OUTFLUSH || (tlrt_out.tty && line))) {
			tlrt_out.busy = 1;
			tlrt_out_flush();
		}
		tlrt_lock_give(&tlrt_out.mu);
	}
}

/* Writes what is buffered, blocking: at the end of the program, or
   before it stops with an error. A flush in progress keeps its part. */
static void tlrt_out_final(void) {
	tlrt_lock_take(&tlrt_out.mu);
	if (!tlrt_out.busy) {
		const char *p = tlrt_out.buf[tlrt_out.cur];
		long n = tlrt_out.len;
		while (n > 0) {
			ssize_t r = write(1, p, (size_t)n);
			if (r > 0) p += r, n -= r;
#ifndef _WIN32
			else if (r < 0 && errno == EAGAIN) {
				struct pollfd q = { 1, POLLOUT, 0 };
				poll(&q, 1, -1);
			}
#endif
			else if (r < 0 && errno != EINTR) break;
		}
		tlrt_out.len = 0;
	}
	tlrt_lock_give(&tlrt_out.mu);
	fflush(stdout);
}

static tl_unit tl_print_str(const char *s) { tlrt_out_put(s, (int64_t)strlen(s), 0); return 0; }
static tl_unit tl_println_str(const char *s) { tlrt_out_put(s, (int64_t)strlen(s), 1); return 0; }
static tl_unit tl_print_bool(bool x) { return tl_print_str(x ? "true" : "false"); }
static tl_unit tl_println_bool(bool x) { return tl_println_str(x ? "true" : "false"); }
static tl_unit tl_print_int(int64_t x) {
	char b[24];
	tlrt_out_put(b, snprintf(b, sizeof b, "%" PRId64, x), 0);
	return 0;
}
static tl_unit tl_println_int(int64_t x) {
	char b[24];
	tlrt_out_put(b, snprintf(b, sizeof b, "%" PRId64, x), 1);
	return 0;
}
static tl_unit tl_newline(void) { tlrt_out_put("", 0, 1); return 0; }

/* ---- channels ---- */

/* Operation kinds. A 'closed' arm is ready once the other side is gone
   for good: closed(rx) when no sender is left and the buffer is empty,
   closed(tx) when the receiver was closed. TLRT_PLAIN marks a plain send
   or recv (not a select arm): a plain send with no receiver drops its
   message, and a plain recv with no sender and no message stops the
   program. In a select such operations are never ready. */
#define TLRT_RECV 0
#define TLRT_SEND 1
#define TLRT_RCLOSED 2
#define TLRT_SCLOSED 3
#define TLRT_PLAIN 4
#define TLRT_DEAD (1 << 30) /* fired: a plain recv that can never get a message */

typedef struct tlrt_waiter {
	tlrt_sel *sel;
	int idx;
	int kind;
	void *buf; /* the message to send, or where the received one goes */
	struct tlrt_waiter *prev, *next;
	int queued;
} tlrt_waiter;

typedef struct { tlrt_waiter *head, *tail; } tlrt_wq;

typedef struct {
	tlrt_lock mu;
	size_t esz;
	int64_t cap, head, len;
	unsigned char *buf;
	tlrt_wq recvq, sendq; /* live waiters on recvq: the buffer is empty; on sendq: full */
	tlrt_wq closeq[2];    /* waiting closed(rx) arms, waiting closed(tx) arms */
	long senders;
	int receiver;
	/* For messages that own memory (arrays, texts, records, linear enums):
	   frees one that nobody can receive any more. NULL for scalars. */
	void (*drop)(void *msg);
} tlrt_chan;

typedef struct { int64_t len; void *data; } tlrt_anyarr; /* the { len, data } prefix of every tl_arr_* (cap follows) */

static void __attribute__((unused)) tlrt_drop_arr(void *m) { free(((tlrt_anyarr *)m)->data); }

static tlrt_chan *tlrt_chan_new(int64_t cap, size_t esz, void (*drop)(void *)) {
	tlrt_chan *c = calloc(1, sizeof *c);
	if (!c) tl_oom();
	c->buf = malloc(tl_bytes(esz, cap));
	if (!c->buf) tl_oom();
	c->esz = esz, c->cap = cap, c->senders = 1, c->receiver = 1, c->drop = drop;
	return c;
}

static tlrt_wq *tlrt_queue(tlrt_chan *c, int kind) {
	switch (kind & 3) {
	case TLRT_RECV: return &c->recvq;
	case TLRT_SEND: return &c->sendq;
	case TLRT_RCLOSED: return &c->closeq[0];
	default: return &c->closeq[1];
	}
}

static void tlrt_wq_push(tlrt_wq *q, tlrt_waiter *w) {
	w->next = NULL, w->prev = q->tail;
	if (q->tail) q->tail->next = w; else q->head = w;
	q->tail = w;
	w->queued = 1;
}

static void tlrt_wq_remove(tlrt_wq *q, tlrt_waiter *w) {
	if (w->prev) w->prev->next = w->next; else q->head = w->next;
	if (w->next) w->next->prev = w->prev; else q->tail = w->prev;
	w->queued = 0;
}

/* Unlinks and claims the first waiter whose select has not fired yet;
   waiters that lost to another operation are dropped on the way. */
static tlrt_waiter *tlrt_wq_claim(tlrt_wq *q) {
	tlrt_waiter *w;
	while ((w = q->head)) {
		tlrt_wq_remove(q, w);
		if (tlrt_claim(w->sel, w->idx)) return w;
	}
	return NULL;
}

/* The operations below run with c->mu held. A claimed waiter's task is
   woken last: after that its node may be gone. */
static int tlrt_try_send(tlrt_chan *c, void *v) {
	tlrt_waiter *r = tlrt_wq_claim(&c->recvq);
	if (r) { /* a receiver waits, so the buffer is empty: hand over */
		tlrt_task *t = r->sel->task;
		memcpy(r->buf, v, c->esz);
		tlrt_wake(t);
		return 1;
	}
	if (c->len == c->cap) return 0;
	memcpy(c->buf + c->esz * (size_t)((c->head + c->len) % c->cap), v, c->esz);
	c->len++;
	return 1;
}

static int tlrt_try_recv(tlrt_chan *c, void *out) {
	if (c->len == 0) return 0;
	memcpy(out, c->buf + c->esz * (size_t)c->head, c->esz);
	c->head = (c->head + 1) % c->cap;
	c->len--;
	tlrt_waiter *s = tlrt_wq_claim(&c->sendq);
	if (s) { /* a sender waited on the full buffer: take its message */
		tlrt_task *t = s->sel->task;
		memcpy(c->buf + c->esz * (size_t)((c->head + c->len) % c->cap), s->buf, c->esz);
		c->len++;
		tlrt_wake(t);
	}
	return 1;
}

static void tlrt_recv_dead(void) {
	tlrt_fatal(3, "tygin: recv on a channel with no senders left (use a 'closed(rx)' arm in a select to stop)\n");
}

typedef struct { tlrt_chan *c; int kind; void *buf; } tlrt_selop;

/* Does op if it can go ahead now (with its channel's lock held). */
static int tlrt_try_op(tlrt_selop *op) {
	tlrt_chan *c = op->c;
	switch (op->kind & 3) {
	case TLRT_RECV:
		if (tlrt_try_recv(c, op->buf)) return 1;
		if ((op->kind & TLRT_PLAIN) && c->senders == 0) tlrt_recv_dead();
		return 0;
	case TLRT_SEND:
		if (c->receiver) return tlrt_try_send(c, op->buf);
		if (!(op->kind & TLRT_PLAIN)) return 0;
		if (c->drop) c->drop(op->buf); /* nobody can receive it: drop it */
		return 1;
	case TLRT_RCLOSED:
		return c->senders == 0 && c->len == 0;
	default:
		return !c->receiver;
	}
}

/* Wakes the waiters on q that a close lets go (with c->mu held): every
   'closed' arm, and plain sends and recvs. A send's message is dropped
   (c->drop frees what it owns); a recv fires TLRT_DEAD and stops the program. Select arms that
   can no longer go ahead stay queued: they just never fire. */
static void tlrt_wq_release(tlrt_chan *c, tlrt_wq *q) {
	for (tlrt_waiter *w = q->head, *next; w; w = next) {
		next = w->next;
		int k = w->kind & 3;
		if ((k == TLRT_RECV || k == TLRT_SEND) && !(w->kind & TLRT_PLAIN)) continue;
		tlrt_wq_remove(q, w);
		if (!tlrt_claim(w->sel, k == TLRT_RECV ? TLRT_DEAD : w->idx)) continue;
		if (k == TLRT_SEND && c->drop) c->drop(w->buf);
		tlrt_wake(w->sel->task); /* last: the node lives on the task's stack */
	}
}

static void tlrt_take_all(tlrt_lock **ls, int n) { for (int i = 0; i < n; i++) tlrt_lock_take(ls[i]); }
static void tlrt_give_all(tlrt_lock **ls, int n) { for (int i = 0; i < n; i++) tlrt_lock_give(ls[i]); }

/* Does one of the n operations that can proceed, picked from a random
   starting point so that each ready one gets its turn, and returns its
   index. If none can, waits until a peer does one for us, or until
   timeout_ms (if >= 0) passes, which returns n. */
static int tlrt_select(tlrt_selop *ops, int n, int64_t timeout_ms) {
	tlrt_lock *ls[n + 1];
	int nl = 0;
	for (int i = 0; i < n; i++) { /* distinct channel locks, by address */
		tlrt_lock *l = &ops[i].c->mu;
		int j = nl;
		while (j > 0 && ls[j - 1] > l) j--;
		if (j > 0 && ls[j - 1] == l) continue;
		memmove(ls + j + 1, ls + j, sizeof *ls * (size_t)(nl - j));
		ls[j] = l, nl++;
	}
	tlrt_take_all(ls, nl);
	int start = n > 1 ? (int)(tlrt_rand() % (unsigned)n) : 0;
	for (int k = 0; k < n; k++) {
		int i = start + k < n ? start + k : start + k - n;
		if (tlrt_try_op(&ops[i])) {
			tlrt_give_all(ls, nl);
			return i;
		}
	}
	if (timeout_ms == 0) {
		tlrt_give_all(ls, nl);
		return n;
	}
	tlrt_sel sel;
	atomic_init(&sel.fired, -1);
	sel.task = tlrt_me()->cur;
	tlrt_waiter ws[n > 0 ? n : 1];
	for (int i = 0; i < n; i++) {
		ws[i] = (tlrt_waiter){ .sel = &sel, .idx = i, .kind = ops[i].kind, .buf = ops[i].buf };
		tlrt_wq_push(tlrt_queue(ops[i].c, ops[i].kind), &ws[i]);
	}
	int timed = timeout_ms > 0;
	tlrt_timer tm;
	if (timed) {
		if (timeout_ms > (int64_t)1 << 40) timeout_ms = (int64_t)1 << 40;
		tlrt_lock_take(&tlrt_io.mu);
		tlrt_io_start();
		ls[nl++] = &tlrt_io.mu;
		tm = (tlrt_timer){ .at = tlrt_now() + timeout_ms * 1000000, .sel = &sel, .idx = n };
		tlrt_heap_add(&tm);
	}
	tlrt_block(ls, nl, !timed);
	int won = atomic_load(&sel.fired);
	if (n > 1 || timed) { /* unlink what nobody claimed */
		tlrt_take_all(ls, nl);
		for (int i = 0; i < n; i++)
			if (ws[i].queued) tlrt_wq_remove(tlrt_queue(ops[i].c, ops[i].kind), &ws[i]);
		if (timed && tm.heap >= 0) tlrt_heap_remove(&tm);
		tlrt_give_all(ls, nl);
	}
	return won;
}

static void tlrt_chan_send(tlrt_chan *c, void *v) {
	tlrt_selop op = { c, TLRT_SEND | TLRT_PLAIN, v };
	tlrt_select(&op, 1, -1);
}

static void tlrt_chan_recv(tlrt_chan *c, void *out) {
	tlrt_selop op = { c, TLRT_RECV | TLRT_PLAIN, out };
	if (tlrt_select(&op, 1, -1) != 0) tlrt_recv_dead();
}

static tlrt_chan *tlrt_chan_clone(tlrt_chan *c) {
	tlrt_lock_take(&c->mu);
	c->senders++;
	tlrt_lock_give(&c->mu);
	return c;
}

static void tlrt_chan_close(tlrt_chan *c, int sender) {
	tlrt_lock_take(&c->mu);
	if (sender) {
		if (--c->senders == 0 && c->receiver) {
			if (c->len == 0) tlrt_wq_release(c, &c->recvq); /* plain recvs: nothing can come */
			tlrt_wq_release(c, &c->closeq[0]);
		}
	} else {
		c->receiver = 0;
		tlrt_wq_release(c, &c->sendq); /* plain sends: their messages are dropped */
		tlrt_wq_release(c, &c->closeq[1]);
	}
	int gone = c->senders == 0 && !c->receiver;
	tlrt_lock_give(&c->mu);
	if (gone) {
		if (c->drop)
			for (int64_t i = 0; i < c->len; i++) c->drop(c->buf + c->esz * (size_t)((c->head + i) % c->cap));
		free(c->buf);
		free(c);
	}
}

/* yield_now(): the current task goes behind the other tasks waiting on
   its worker and runs again when their turn is over (or when an idle
   worker steals it). It is queued only after it is switched out, so no
   other worker can resume it before its context is saved. Main's task,
   on a thread of its own, has nobody to give way to. */
static tl_unit __attribute__((unused)) tl_yield_now(void) {
	tlrt_worker *w = tlrt_me();
	tlrt_task *t = w ? w->cur : NULL;
	if (!t || (t->is_main && tlrt_main.own)) return 0;
	w->requeue = t;
	TLRT_FIBER(__tsan_switch_to_fiber(w->fiber, 0));
	TL_ASAN_DO(__sanitizer_start_switch_fiber(&t->afake, w->abot, w->asize);)
	swapcontext(&t->ctx, &w->sched);
	TL_ASAN_DO(tlrt_worker *aw = tlrt_me(); __sanitizer_finish_switch_fiber(t->afake, &aw->abot, &aw->asize);)
	return 0;
}

static tl_unit tl_sleep_ms(int64_t ms) {
	if (ms > 0) tlrt_select(NULL, 0, ms);
	return 0;
}

/* ---- stdin, read by tasks: a task that would block parks on the poller ---- */

static struct {
	tlrt_lock mu;
	char buf[4096];
	int start, end, eof;
} tlrt_in;

/* With tlrt_in.mu held: moves the unread bytes to the front and reads
   what stdin has. Returns 0 if nothing has arrived yet (the caller
   hands the lock to the scheduler and waits for POLLIN). */
static int tlrt_in_fill(void) {
	char *b = tlrt_in.buf;
	memmove(b, b + tlrt_in.start, (size_t)(tlrt_in.end - tlrt_in.start));
	tlrt_in.end -= tlrt_in.start, tlrt_in.start = 0;
	if (!tlrt_ready(0, POLLIN)) return 0;
#ifdef _WIN32
	ssize_t r = tlrt_typed_read(b + tlrt_in.end, sizeof tlrt_in.buf - (size_t)tlrt_in.end);
#else
	ssize_t r = read(0, b + tlrt_in.end, sizeof tlrt_in.buf - (size_t)tlrt_in.end);
#endif
	if (r > 0) tlrt_in.end += (int)r;
	else if (r == 0 || (errno != EINTR && errno != EAGAIN)) tlrt_in.eof = 1;
	return 1;
}

static int64_t tl_read_int(void) {
	for (;;) {
		tlrt_lock_take(&tlrt_in.mu);
		char *b = tlrt_in.buf;
		while (tlrt_in.start < tlrt_in.end && (b[tlrt_in.start] == ' ' || (b[tlrt_in.start] >= '\t' && b[tlrt_in.start] <= '\r'))) tlrt_in.start++;
		int i = tlrt_in.start;
		if (i < tlrt_in.end && (b[i] == '-' || b[i] == '+')) i++;
		int digits = i;
		while (i < tlrt_in.end && b[i] >= '0' && b[i] <= '9') i++;
		if (i < tlrt_in.end || tlrt_in.eof) { /* the token is complete */
			if (i == digits) break;
			char tok[64];
			int n = i - tlrt_in.start < 63 ? i - tlrt_in.start : 63;
			memcpy(tok, b + tlrt_in.start, (size_t)n);
			tok[n] = 0;
			tlrt_in.start = i;
			tlrt_lock_give(&tlrt_in.mu);
			return strtoll(tok, NULL, 10);
		}
		if (tlrt_in.start == 0 && tlrt_in.end == (int)sizeof tlrt_in.buf) break; /* no room for the token */
		if (tlrt_in_fill()) {
			tlrt_lock_give(&tlrt_in.mu);
			continue;
		}
		tlrt_wait_fd_unlock(0, POLLIN, &tlrt_in.mu);
	}
	tlrt_fatal(1, "tygin: expected an integer on stdin\n");
}

static int64_t tl_read_byte(void) {
	for (;;) {
		tlrt_lock_take(&tlrt_in.mu);
		if (tlrt_in.start < tlrt_in.end) {
			int64_t ch = (unsigned char)tlrt_in.buf[tlrt_in.start++];
			tlrt_lock_give(&tlrt_in.mu);
			return ch;
		}
		if (tlrt_in.eof) {
			tlrt_lock_give(&tlrt_in.mu);
			return -1;
		}
		int got = tlrt_in_fill();
		if (got) tlrt_lock_give(&tlrt_in.mu);
		else tlrt_wait_fd_unlock(0, POLLIN, &tlrt_in.mu);
	}
}

/* ---- startup and shutdown ---- */

static void tlrt_run(void (*entry)(void *)) {
#ifdef _WIN32
	long n = tl_win_cpus();
#else
	long n = sysconf(_SC_NPROCESSORS_ONLN);
#endif
	const char *env = getenv("TYGIN_WORKERS");
	if (env && atoi(env) > 0) n = atoi(env);
	if (n < 1) n = 1;
	tlrt_main.own = n > 1;
	if (tlrt_main.own) n++; /* worker 0 is then main's thread */
	tlrt_nworkers = (int)n;
	tlrt_workers = calloc((size_t)n, sizeof *tlrt_workers);
	if (!tlrt_workers) tl_oom();
	for (int i = 0; i < n; i++) {
		pthread_mutex_init(&tlrt_workers[i].q.mu, NULL);
		tlrt_workers[i].rng = 0x9e3779b97f4a7c15ull * (uint64_t)(i + 1);
	}
	tlrt_out.tty = isatty(1);
	tlrt_task_stack = tl_stack_size("TYGIN_TASK_STACK", TL_TASK_STACK);
	if (!tlrt_task_stack) tlrt_task_stack = TL_TASK_STACK;
	size_t main_stack = tl_stack_size("TYGIN_STACK", TL_MAIN_STACK);
	tlrt_task *t = tlrt_task_new(entry, NULL, main_stack ? main_stack : TL_TASK_STACK);
	t->is_main = 1;
	if (!tlrt_main.own) tlrt_push(&tlrt_workers[0], t);
	for (int i = 1; i < n; i++) {
		if (pthread_create(&tlrt_workers[i].th, NULL, tlrt_worker_main, &tlrt_workers[i]) != 0)
			tlrt_fatal(2, "tygin: cannot start worker thread (try reducing TYGIN_WORKERS)\n");
	}
	if (tlrt_main.own) tlrt_main_thread(&tlrt_workers[0], t);
	else tlrt_worker_main(&tlrt_workers[0]);
	for (int i = 1; i < n; i++) pthread_join(tlrt_workers[i].th, NULL);
	tlrt_lock_take(&tlrt_io.mu); /* every task is done: stop the poller */
	int started = tlrt_io.started;
	tlrt_io.stop = 1;
	if (started) tlrt_poke();
	tlrt_lock_give(&tlrt_io.mu);
	if (started) pthread_join(tlrt_io.th, NULL);
	tlrt_out_final();
}
`

// ioPlain holds the I/O built-ins of programs without the runtime:
// blocking stdio.
const ioPlain = `
static tl_unit tl_print_int(int64_t x) { printf("%" PRId64, x); return 0; }
static tl_unit tl_print_bool(bool x) { fputs(x ? "true" : "false", stdout); return 0; }
static tl_unit tl_print_str(const char *s) { fputs(s, stdout); return 0; }
static tl_unit tl_println_int(int64_t x) { printf("%" PRId64 "\n", x); return 0; }
static tl_unit tl_println_bool(bool x) { puts(x ? "true" : "false"); return 0; }
static tl_unit tl_println_str(const char *s) { fputs(s, stdout); putchar('\n'); return 0; }
static tl_unit tl_newline(void) { putchar('\n'); return 0; }
#ifdef _WIN32` + winInput + `#define TL_GETC() tl_win_getc()
#else
#define TL_GETC() getc_unlocked(stdin)
static int64_t tl_read_int(void) {
	int64_t x;
	if (scanf("%" SCNd64, &x) != 1) { fputs("tygin: expected an integer on stdin\n", stderr); tl_exit(1); }
	return x;
}
static int64_t tl_read_byte(void) {
	int c = getchar();
	return c == EOF ? -1 : c;
}
#endif
static tl_unit tl_sleep_ms(int64_t ms) {
	struct timespec ts = { (time_t)(ms / 1000), (long)(ms % 1000) * 1000000 };
#ifdef _WIN32
	(void)ts;
	if (ms > 0) tl_win_wait(NULL, ms < INT64_MAX / 1000000 ? ms * 1000000 : -1);
#else
	while (nanosleep(&ts, &ts) != 0) {}
#endif
	return 0;
}
`
