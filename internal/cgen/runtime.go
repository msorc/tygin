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
// Channels are bounded buffers. A task that must wait queues itself on
// the channel and switches to its worker's scheduler; the worker
// releases the channel lock only after the switch, so a waker (which
// needs the lock) always finds the task's context fully saved.
//
// The program ends when every task has finished. If every live task is
// waiting on a channel, nothing can ever wake them, and the runtime
// reports a deadlock.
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

/* Channel locks are spinlocks: a task may take one and the scheduler
   release it after switching out (on the same thread), which pthread
   mutexes leave to the implementation. Critical sections are tiny. */
typedef atomic_int tlrt_lock;
static void tlrt_lock_take(tlrt_lock *l) {
	while (atomic_exchange_explicit(l, 1, memory_order_acquire))
		while (atomic_load_explicit(l, memory_order_relaxed)) sched_yield();
}
static void tlrt_lock_give(tlrt_lock *l) { atomic_store_explicit(l, 0, memory_order_release); }

#define TL_STACK ((size_t)4 << 20) /* reserved per task, committed as used */

typedef struct tlrt_task {
	ucontext_t ctx;
	void (*fn)(void *);
	void *arg;
	char *stack;
	struct tlrt_task *next; /* in a channel's wait queue */
	int done;
	void *fiber; /* TSan only */
} tlrt_task;

typedef struct {
	pthread_mutex_t mu;
	tlrt_task **items;
	long head, len, cap;
} tlrt_deque;

typedef struct tlrt_worker {
	ucontext_t sched;
	tlrt_task *cur;
	tlrt_lock *unlock_after; /* released once the task is switched out */
	tlrt_deque q;
	pthread_t th;
	void *fiber; /* TSan only */
} tlrt_worker;

static tlrt_worker *tlrt_workers;
static int tlrt_nworkers;
static atomic_long tlrt_live, tlrt_blocked;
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

static void tlrt_spawn(void (*fn)(void *), void *arg) {
	tlrt_task *t = calloc(1, sizeof *t);
	if (!t) tl_oom();
	t->stack = mmap(NULL, TL_STACK, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
	if (t->stack == MAP_FAILED) tl_oom();
	mprotect(t->stack, 4096, PROT_NONE); /* guard page: overflow faults instead of corrupting */
	t->fn = fn, t->arg = arg;
	getcontext(&t->ctx);
	t->ctx.uc_stack.ss_sp = t->stack;
	t->ctx.uc_stack.ss_size = TL_STACK;
	t->ctx.uc_link = NULL;
	makecontext(&t->ctx, tlrt_task_entry, 0);
	TLRT_FIBER(t->fiber = __tsan_create_fiber(0));
	atomic_fetch_add(&tlrt_live, 1);
	tlrt_worker *w = tlrt_me();
	tlrt_push(w ? w : &tlrt_workers[0], t);
}

/* Called with *mu held by the current task; returns with it released. */
static void tlrt_block(tlrt_lock *mu) {
	tlrt_worker *w = tlrt_me();
	tlrt_task *t = w->cur;
	atomic_fetch_add(&tlrt_blocked, 1);
	w->unlock_after = mu;
	TLRT_FIBER(__tsan_switch_to_fiber(w->fiber, 0));
	swapcontext(&t->ctx, &w->sched);
}

static void tlrt_wake(tlrt_task *t) { /* called with the channel lock held */
	atomic_fetch_sub(&tlrt_blocked, 1);
	tlrt_push(tlrt_me(), t);
}

static void *tlrt_worker_main(void *p) {
	tlrt_worker *w = p;
	tlrt_self = w;
	TLRT_FIBER(w->fiber = __tsan_get_current_fiber());
	for (;;) {
		tlrt_task *t = tlrt_pop(w);
		if (!t) t = tlrt_steal(w);
		if (!t) {
			long live = atomic_load(&tlrt_live);
			if (live == 0) break;
			if (live == atomic_load(&tlrt_blocked)) {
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
		if (w->unlock_after) {
			tlrt_lock *mu = w->unlock_after;
			w->unlock_after = NULL;
			tlrt_lock_give(mu);
		}
		if (t->done) {
			TLRT_FIBER(__tsan_destroy_fiber(t->fiber));
			munmap(t->stack, TL_STACK);
			free(t);
			if (atomic_fetch_sub(&tlrt_live, 1) == 1) {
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
	tlrt_spawn(entry, NULL);
	for (int i = 1; i < n; i++) pthread_create(&tlrt_workers[i].th, NULL, tlrt_worker_main, &tlrt_workers[i]);
	tlrt_worker_main(&tlrt_workers[0]);
	for (int i = 1; i < n; i++) pthread_join(tlrt_workers[i].th, NULL);
	fflush(stdout);
}

/* ---- channels ---- */

typedef struct {
	tlrt_lock mu;
	size_t esz;
	long cap, head, len;
	unsigned char *buf;
	tlrt_task *recvq, *recvq_tail, *sendq, *sendq_tail;
	long senders;
	int receiver;
} tlrt_chan;

static tlrt_chan *tlrt_chan_new(int64_t cap, size_t esz) {
	tlrt_chan *c = calloc(1, sizeof *c);
	if (!c) tl_oom();
	c->buf = malloc(esz * (size_t)cap);
	if (!c->buf) tl_oom();
	c->esz = esz, c->cap = cap, c->senders = 1, c->receiver = 1;
	return c;
}

static void tlrt_enqueue(tlrt_task **head, tlrt_task **tail, tlrt_task *t) {
	t->next = NULL;
	if (*tail) (*tail)->next = t; else *head = t;
	*tail = t;
}

static tlrt_task *tlrt_dequeue(tlrt_task **head, tlrt_task **tail) {
	tlrt_task *t = *head;
	if (t) {
		*head = t->next;
		if (!*head) *tail = NULL;
	}
	return t;
}

static void tlrt_chan_send(tlrt_chan *c, const void *v) {
	tlrt_lock_take(&c->mu);
	while (c->len == c->cap) {
		tlrt_enqueue(&c->sendq, &c->sendq_tail, tlrt_me()->cur);
		tlrt_block(&c->mu);
		tlrt_lock_take(&c->mu);
	}
	memcpy(c->buf + c->esz * (size_t)((c->head + c->len) % c->cap), v, c->esz);
	c->len++;
	tlrt_task *r = tlrt_dequeue(&c->recvq, &c->recvq_tail);
	if (r) tlrt_wake(r);
	tlrt_lock_give(&c->mu);
}

static void tlrt_chan_recv(tlrt_chan *c, void *out) {
	tlrt_lock_take(&c->mu);
	while (c->len == 0) {
		tlrt_enqueue(&c->recvq, &c->recvq_tail, tlrt_me()->cur);
		tlrt_block(&c->mu);
		tlrt_lock_take(&c->mu);
	}
	memcpy(out, c->buf + c->esz * (size_t)c->head, c->esz);
	c->head = (c->head + 1) % c->cap;
	c->len--;
	tlrt_task *s = tlrt_dequeue(&c->sendq, &c->sendq_tail);
	if (s) tlrt_wake(s);
	tlrt_lock_give(&c->mu);
}

static tlrt_chan *tlrt_chan_clone(tlrt_chan *c) {
	tlrt_lock_take(&c->mu);
	c->senders++;
	tlrt_lock_give(&c->mu);
	return c;
}

static void tlrt_chan_close(tlrt_chan *c, int sender) {
	tlrt_lock_take(&c->mu);
	if (sender) c->senders--; else c->receiver = 0;
	int gone = c->senders == 0 && !c->receiver;
	tlrt_lock_give(&c->mu);
	if (gone) {
		free(c->buf);
		free(c);
	}
}
`
