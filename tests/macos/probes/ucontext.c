/* The task switch of the green-thread runtime: ucontext coroutines on
   mmap'd stacks that are resumed by different threads. Without
   _XOPEN_SOURCE macOS refuses the header. */
#include <pthread.h>
#include <ucontext.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>

#define STACK (64 << 20)
static ucontext_t task;
static _Thread_local ucontext_t sched;
static ucontext_t *volatile back;
static int steps;

static void body(void) {
	char big[1 << 20];
	for (;;) {
		big[steps * 4096 % sizeof big] = 1;
		steps++;
		swapcontext(&task, back);
	}
}

/* Does makecontext write to the stack below its top? */
static void zeroes(void) {
	char *p = mmap(NULL, STACK, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
	if (p == MAP_FAILED) return;
	memset(p, 1, 4096);
	ucontext_t c;
	getcontext(&c);
	c.uc_stack.ss_sp = p;
	c.uc_stack.ss_size = STACK;
	c.uc_link = NULL;
	makecontext(&c, body, 0);
	printf("makecontext zeroes the stack: %s\n", p[0] ? "no" : "yes");
	munmap(p, STACK);
}

static __attribute__((noinline)) void resume(void) {
	back = &sched;
	swapcontext(&sched, &task);
}

static void *worker(void *arg) {
	for (int i = 0; i < 1000; i++) resume();
	return arg;
}

int main(void) {
	setvbuf(stdout, NULL, _IONBF, 0); /* keep the output if it crashes */
	printf("sizeof(ucontext_t) = %zu\n", sizeof(ucontext_t));
	zeroes();
	char *p = mmap(NULL, STACK, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
	if (p == MAP_FAILED) return perror("mmap"), 1;
	printf("mprotect guard of 16384: %d\n", mprotect(p, 16384, PROT_NONE));
	if (getcontext(&task) != 0) return perror("getcontext"), 1;
	/* As the runtime does: on macOS only the top of the stack is named. */
#ifdef __APPLE__
	task.uc_stack.ss_sp = p + STACK - 32768;
	task.uc_stack.ss_size = 32768;
#else
	task.uc_stack.ss_sp = p;
	task.uc_stack.ss_size = STACK;
#endif
	task.uc_link = NULL;
	makecontext(&task, body, 0);
	resume();
	for (int i = 0; i < 4; i++) {
		pthread_t t;
		pthread_create(&t, NULL, worker, NULL);
		pthread_join(t, NULL);
	}
	resume();
	printf("steps = %d (want 4002)\n", steps);
	return steps != 4002;
}
