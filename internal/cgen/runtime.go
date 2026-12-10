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
// Blocking. A task that must wait registers itself while holding the
// locks that guard what it waits for, then switches to its worker's
// scheduler, which releases those locks only after the switch. A waker
// needs one of the locks to find the task, so it always finds the
// task's context fully saved, and no wakeup can slip in between the
// task's last check and its sleep.
//
// Channels are bounded buffers, and every wait is a select: plain send
// and recv are a select of one operation. A waiting operation is a
// waiter node on the channel's send or receive queue, pointing at the
// task's select state, whose 'fired' word is claimed with one CAS by
// whoever completes an operation for it (a channel peer or the timer).
// The claimer does the operation on the waiter's behalf (hands the
// message over), so a woken select never retries and never loses a
// wakeup that another waiter needed. Nodes that lost the race are
// skipped and unlinked by later peers, or by the task itself, which
// takes all its locks again after waking to unlink what is left.
//
// The poller is a thread started on first use. It sleeps in epoll_wait
// (poll(2) elsewhere) until a waited-for fd is readable or the earliest
// timer is due, and wakes those tasks. Tasks waiting on I/O or timers
// are not counted as blocked, so the deadlock check (every live task is
// blocked on a channel, read from one atomic word) does not fire while
// they wait.
const runtimeC = `
/* ---- tygin green-thread runtime (TYGIN_RUNTIME) ---- */
#include <pthread.h>
#include <ucontext.h>
#include <sys/mman.h>
#include <string.h>
#include <stdatomic.h>
#include <unistd.h>
#include <time.h>
#include <sched.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#if defined(__linux__) && !defined(TLRT_POLL_FALLBACK)
#include <sys/epoll.h>
#define TLRT_EPOLL 1
#endif

/* Under -fsanitize=thread, tell TSan about each switch between stacks. */
#if defined(__SANITIZE_THREAD__)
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
	int chan_wait; /* blocked on channels only (counted by the deadlock check) */
	void *fiber;   /* TSan only */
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
	tlrt_deque q;
	pthread_t th;
	void *fiber; /* TSan only */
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
static __thread tlrt_worker *tlrt_self;

/* A task may resume on another thread, so thread-locals are read through
   a call the compiler cannot fold across a context switch. */
static __attribute__((noinline)) tlrt_worker *tlrt_me(void) {
	tlrt_worker *w = tlrt_self;
	__asm__ volatile("" : : : "memory");
	return w;
}

static void tlrt_push(tlrt_worker *w, tlrt_task *t) {
	pthread_mutex_lock(&w->q.mu);
	if (w->q.len == w->q.cap) {
		long ncap = w->q.cap ? 2 * w->q.cap : 64;
		tlrt_task **items = malloc(sizeof(tlrt_task *) * (size_t)ncap);
		if (!items) tl_oom();
		for (long i = 0; i < w->q.len; i++) items[i] = w->q.items[(w->q.head + i) % w->q.cap];
		free(w->q.items);
		w->q.items = items, w->q.head = 0, w->q.cap = ncap;
	}
	w->q.items[(w->q.head + w->q.len) % w->q.cap] = t;
	w->q.len++;
	pthread_mutex_unlock(&w->q.mu);
	pthread_mutex_lock(&tlrt_idle_mu);
	pthread_cond_signal(&tlrt_idle_cv);
	pthread_mutex_unlock(&tlrt_idle_mu);
}

static tlrt_task *tlrt_pop(tlrt_worker *w) { /* own work: newest first */
	tlrt_task *t = NULL;
	pthread_mutex_lock(&w->q.mu);
	if (w->q.len > 0) t = w->q.items[(w->q.head + --w->q.len) % w->q.cap];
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
		}
		pthread_mutex_unlock(&w->q.mu);
		if (t) return t;
	}
	return NULL;
}

static void tlrt_task_entry(void) {
	tlrt_task *t = tlrt_me()->cur;
	t->fn(t->arg);
	t->done = 1;
	TLRT_FIBER(__tsan_switch_to_fiber(tlrt_me()->fiber, 0));
	swapcontext(&t->ctx, &tlrt_me()->sched);
}

static void tlrt_spawn_on(void (*fn)(void *), void *arg, size_t stack) {
	tlrt_task *t = calloc(1, sizeof *t);
	if (!t) tl_oom();
	t->stack = tl_stack_alloc(stack);
	if (!t->stack) tl_oom();
	t->stack_size = stack;
	t->fn = fn, t->arg = arg;
	getcontext(&t->ctx);
	t->ctx.uc_stack.ss_sp = t->stack;
	t->ctx.uc_stack.ss_size = stack;
	t->ctx.uc_link = NULL;
	makecontext(&t->ctx, tlrt_task_entry, 0);
	TLRT_FIBER(t->fiber = __tsan_create_fiber(0));
	atomic_fetch_add(&tlrt_counts, TLRT_LIVE);
	tlrt_worker *w = tlrt_me();
	tlrt_push(w ? w : &tlrt_workers[0], t);
}

static void tlrt_spawn(void (*fn)(void *), void *arg) { tlrt_spawn_on(fn, arg, tlrt_task_stack); }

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
	swapcontext(&t->ctx, &w->sched);
}

/* Makes a blocked task runnable; called with a lock it blocked under. */
static void tlrt_wake(tlrt_task *t) {
	if (t->chan_wait) atomic_fetch_sub(&tlrt_counts, 1);
	tlrt_worker *w = tlrt_me(); /* NULL on the poller thread */
	if (!w) w = &tlrt_workers[atomic_fetch_add(&tlrt_rr, 1) % (unsigned)tlrt_nworkers];
	tlrt_push(w, t);
}

static void *tlrt_worker_main(void *p) {
	tlrt_worker *w = p;
	tlrt_self = w;
	TLRT_FIBER(w->fiber = __tsan_get_current_fiber());
	for (;;) {
		tlrt_task *t = tlrt_pop(w);
		if (!t) t = tlrt_steal(w);
		if (!t) {
			long long c = atomic_load(&tlrt_counts);
			long long live = c >> 32, blocked = c & 0xffffffff;
			if (live == 0) break;
			if (live == blocked) {
				fflush(stdout);
				fputs("tygin: deadlock: every task is waiting on a channel\n", stderr);
				exit(3);
			}
			struct timespec ts;
			clock_gettime(CLOCK_REALTIME, &ts);
			ts.tv_nsec += 1000000;
			if (ts.tv_nsec >= 1000000000) ts.tv_sec++, ts.tv_nsec -= 1000000000;
			pthread_mutex_lock(&tlrt_idle_mu);
			pthread_cond_timedwait(&tlrt_idle_cv, &tlrt_idle_mu, &ts);
			pthread_mutex_unlock(&tlrt_idle_mu);
			continue;
		}
		w->cur = t;
		TLRT_FIBER(__tsan_switch_to_fiber(t->fiber, 0));
		swapcontext(&w->sched, &t->ctx);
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
		if (done) {
			TLRT_FIBER(__tsan_destroy_fiber(t->fiber));
			munmap(t->stack, t->stack_size);
			free(t);
			if (atomic_fetch_sub(&tlrt_counts, TLRT_LIVE) >> 32 == 1) {
				pthread_mutex_lock(&tlrt_idle_mu);
				pthread_cond_broadcast(&tlrt_idle_cv);
				pthread_mutex_unlock(&tlrt_idle_mu);
			}
		}
	}
	return NULL;
}

static void tlrt_run(void (*entry)(void *)) {
	long n = sysconf(_SC_NPROCESSORS_ONLN);
	const char *env = getenv("TYGIN_WORKERS");
	if (env && atoi(env) > 0) n = atoi(env);
	if (n < 1) n = 1;
	tlrt_nworkers = (int)n;
	tlrt_workers = calloc((size_t)n, sizeof *tlrt_workers);
	if (!tlrt_workers) tl_oom();
	for (int i = 0; i < n; i++) pthread_mutex_init(&tlrt_workers[i].q.mu, NULL);
	tlrt_task_stack = tl_stack_size("TYGIN_TASK_STACK", TL_TASK_STACK);
	if (!tlrt_task_stack) tlrt_task_stack = TL_TASK_STACK;
	size_t main_stack = tl_stack_size("TYGIN_STACK", TL_MAIN_STACK);
	tlrt_spawn_on(entry, NULL, main_stack ? main_stack : TL_TASK_STACK);
	for (int i = 1; i < n; i++) pthread_create(&tlrt_workers[i].th, NULL, tlrt_worker_main, &tlrt_workers[i]);
	tlrt_worker_main(&tlrt_workers[0]);
	for (int i = 1; i < n; i++) pthread_join(tlrt_workers[i].th, NULL);
	fflush(stdout);
}

/* ---- select state, timers and the poller ---- */

typedef struct tlrt_sel {
	atomic_int fired; /* -1 while waiting; then the index of the operation done */
	tlrt_task *task;
} tlrt_sel;

/* The fired word is claimed once: by a channel peer that did operation
   idx for the task, or by the timer (idx = number of operations). */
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

typedef struct tlrt_fdwait {
	int fd;
	tlrt_task *task;
	struct tlrt_fdwait *next;
} tlrt_fdwait;

/* Guarded by mu: the timer heap and the tasks waiting on fds. Lock order:
   channel locks (by address), then mu. */
static struct {
	tlrt_lock mu;
	tlrt_timer **heap;
	long nheap, capheap;
	tlrt_fdwait *fds;
	int started;
	int pipe[2]; /* a byte on it interrupts the poller's wait */
#ifdef TLRT_EPOLL
	int ep;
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
	char b = 1;
	if (write(tlrt_io.pipe[1], &b, 1) < 0) { /* full: a wakeup is pending anyway */ }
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

/* Wakes every task waiting on fd (with mu held). */
static void tlrt_fd_wake(int fd) {
	for (tlrt_fdwait **p = &tlrt_io.fds; *p;) {
		tlrt_fdwait *w = *p;
		if (w->fd != fd) { p = &w->next; continue; }
		*p = w->next;
		tlrt_wake(w->task);
	}
}

static void *tlrt_poller(void *arg) {
	(void)arg;
#ifndef TLRT_EPOLL
	struct pollfd *pfd = NULL;
	long cap = 0;
#endif
	for (;;) {
		tlrt_lock_take(&tlrt_io.mu);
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
#ifdef TLRT_EPOLL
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
			epoll_ctl(tlrt_io.ep, EPOLL_CTL_DEL, fd, NULL);
			tlrt_fd_wake(fd);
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
		for (tlrt_fdwait *w = tlrt_io.fds; w; w = w->next) pfd[n++] = (struct pollfd){ w->fd, POLLIN, 0 };
		tlrt_lock_give(&tlrt_io.mu);
		poll(pfd, (nfds_t)n, timeout);
		tlrt_lock_take(&tlrt_io.mu);
		if (pfd[0].revents) {
			char buf[64];
			while (read(pfd[0].fd, buf, sizeof buf) > 0) {}
		}
		for (long i = 1; i < n; i++)
			if (pfd[i].revents) tlrt_fd_wake(pfd[i].fd);
		tlrt_lock_give(&tlrt_io.mu);
#endif
	}
	return NULL;
}

static void tlrt_io_start(void) { /* with mu held */
	if (tlrt_io.started) return;
	tlrt_io.started = 1;
	if (pipe(tlrt_io.pipe) != 0) tl_oom();
	for (int i = 0; i < 2; i++) {
		fcntl(tlrt_io.pipe[i], F_SETFL, fcntl(tlrt_io.pipe[i], F_GETFL) | O_NONBLOCK);
		fcntl(tlrt_io.pipe[i], F_SETFD, FD_CLOEXEC);
	}
#ifdef TLRT_EPOLL
	tlrt_io.ep = epoll_create1(EPOLL_CLOEXEC);
	if (tlrt_io.ep < 0) tl_oom();
	struct epoll_event ev = { .events = EPOLLIN, .data.fd = tlrt_io.pipe[0] };
	epoll_ctl(tlrt_io.ep, EPOLL_CTL_ADD, tlrt_io.pipe[0], &ev);
#endif
	pthread_t th;
	pthread_attr_t at;
	pthread_attr_init(&at);
	pthread_attr_setdetachstate(&at, PTHREAD_CREATE_DETACHED);
	if (pthread_create(&th, &at, tlrt_poller, NULL) != 0) tl_oom();
	pthread_attr_destroy(&at);
}

/* Parks the current task until fd may be read without blocking. It may
   return early (the caller checks again); a level-triggered poll set
   reports data that arrived before the registration, so none is missed. */
static void tlrt_wait_readable(int fd) {
	tlrt_lock_take(&tlrt_io.mu);
	tlrt_io_start();
	int armed = 0;
	for (tlrt_fdwait *w = tlrt_io.fds; w; w = w->next) armed |= w->fd == fd;
#ifdef TLRT_EPOLL
	if (!armed) {
		struct epoll_event ev = { .events = EPOLLIN, .data.fd = fd };
		if (epoll_ctl(tlrt_io.ep, EPOLL_CTL_ADD, fd, &ev) != 0) {
			tlrt_lock_give(&tlrt_io.mu); /* not pollable (a regular file): always ready */
			return;
		}
	}
#else
	if (!armed) tlrt_poke(); /* the poller rebuilds its set */
#endif
	tlrt_fdwait me = { fd, tlrt_me()->cur, tlrt_io.fds };
	tlrt_io.fds = &me;
	tlrt_lock *ls[1] = { &tlrt_io.mu };
	tlrt_block(ls, 1, 0);
}

/* ---- channels ---- */

typedef struct tlrt_waiter {
	tlrt_sel *sel;
	int idx;
	void *buf; /* the message to send, or where the received one goes */
	struct tlrt_waiter *prev, *next;
	int queued;
} tlrt_waiter;

typedef struct { tlrt_waiter *head, *tail; } tlrt_wq;

typedef struct {
	tlrt_lock mu;
	size_t esz;
	long cap, head, len;
	unsigned char *buf;
	tlrt_wq recvq, sendq; /* live waiters on recvq: the buffer is empty; on sendq: full */
	long senders;
	int receiver;
	int arrays; /* messages are arrays: free the ones left when the channel goes */
} tlrt_chan;

static tlrt_chan *tlrt_chan_new(int64_t cap, size_t esz, int arrays) {
	tlrt_chan *c = calloc(1, sizeof *c);
	if (!c) tl_oom();
	c->buf = malloc(esz * (size_t)cap);
	if (!c->buf) tl_oom();
	c->esz = esz, c->cap = cap, c->senders = 1, c->receiver = 1, c->arrays = arrays;
	return c;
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

typedef struct { tlrt_chan *c; int send; void *buf; } tlrt_selop;

static void tlrt_take_all(tlrt_lock **ls, int n) { for (int i = 0; i < n; i++) tlrt_lock_take(ls[i]); }
static void tlrt_give_all(tlrt_lock **ls, int n) { for (int i = 0; i < n; i++) tlrt_lock_give(ls[i]); }

/* Does the first of the n operations that can proceed and returns its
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
	for (int i = 0; i < n; i++) {
		if (ops[i].send ? tlrt_try_send(ops[i].c, ops[i].buf) : tlrt_try_recv(ops[i].c, ops[i].buf)) {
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
		ws[i] = (tlrt_waiter){ .sel = &sel, .idx = i, .buf = ops[i].buf };
		tlrt_wq_push(ops[i].send ? &ops[i].c->sendq : &ops[i].c->recvq, &ws[i]);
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
			if (ws[i].queued) tlrt_wq_remove(ops[i].send ? &ops[i].c->sendq : &ops[i].c->recvq, &ws[i]);
		if (timed && tm.heap >= 0) tlrt_heap_remove(&tm);
		tlrt_give_all(ls, nl);
	}
	return won;
}

static void tlrt_chan_send(tlrt_chan *c, void *v) {
	tlrt_selop op = { c, 1, v };
	tlrt_select(&op, 1, -1);
}

static void tlrt_chan_recv(tlrt_chan *c, void *out) {
	tlrt_selop op = { c, 0, out };
	tlrt_select(&op, 1, -1);
}

static tlrt_chan *tlrt_chan_clone(tlrt_chan *c) {
	tlrt_lock_take(&c->mu);
	c->senders++;
	tlrt_lock_give(&c->mu);
	return c;
}

typedef struct { int64_t len; void *data; } tlrt_anyarr; /* the layout of every tl_arr_* */

static void tlrt_chan_close(tlrt_chan *c, int sender) {
	tlrt_lock_take(&c->mu);
	if (sender) c->senders--; else c->receiver = 0;
	int gone = c->senders == 0 && !c->receiver;
	tlrt_lock_give(&c->mu);
	if (gone) {
		if (c->arrays)
			for (long i = 0; i < c->len; i++) free(((tlrt_anyarr *)(c->buf + c->esz * (size_t)((c->head + i) % c->cap)))->data);
		free(c->buf);
		free(c);
	}
}

static tl_unit tl_sleep_ms(int64_t ms) {
	if (ms > 0) tlrt_select(NULL, 0, ms);
	return 0;
}

/* stdin, read by tasks: a task that would block parks on the poller. */
static struct {
	tlrt_lock mu;
	char buf[4096];
	int start, end, eof;
} tlrt_in;

static int tlrt_readable(int fd) {
	struct pollfd p = { fd, POLLIN, 0 };
	int r;
	while ((r = poll(&p, 1, 0)) < 0 && errno == EINTR) {}
	return r != 0;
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
		memmove(b, b + tlrt_in.start, (size_t)(tlrt_in.end - tlrt_in.start));
		tlrt_in.end -= tlrt_in.start, tlrt_in.start = 0;
		if (tlrt_in.end == (int)sizeof tlrt_in.buf) break;
		if (tlrt_readable(0)) {
			ssize_t r = read(0, b + tlrt_in.end, sizeof tlrt_in.buf - (size_t)tlrt_in.end);
			if (r > 0) tlrt_in.end += (int)r;
			else if (r == 0 || (errno != EINTR && errno != EAGAIN)) tlrt_in.eof = 1;
			tlrt_lock_give(&tlrt_in.mu);
			continue;
		}
		tlrt_lock_give(&tlrt_in.mu);
		tlrt_wait_readable(0);
	}
	fflush(stdout);
	fputs("tygin: expected an integer on stdin\n", stderr);
	exit(1);
}
`

// ioPlain holds the blocking I/O built-ins of programs without the
// runtime.
const ioPlain = `
static int64_t tl_read_int(void) {
	int64_t x;
	if (scanf("%" SCNd64, &x) != 1) { fputs("tygin: expected an integer on stdin\n", stderr); exit(1); }
	return x;
}
static tl_unit tl_sleep_ms(int64_t ms) {
	struct timespec ts = { (time_t)(ms / 1000), (long)(ms % 1000) * 1000000 };
	while (nanosleep(&ts, &ts) != 0) {}
	return 0;
}
`
