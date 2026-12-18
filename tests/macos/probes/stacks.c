/* How many task stacks fit? Each task reserves 64M (main's: 1G) with
   mmap and MAP_NORESERVE and touches a few pages. */
#include <stdio.h>
#include <errno.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>

static void *reserve(size_t n) {
	return mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
}

int main(void) {
	void *m = reserve((size_t)1 << 30);
	printf("1G main stack: %s\n", m == MAP_FAILED ? strerror(errno) : "ok");
	int n = 0;
	for (; n < 4096; n++) {
		char *p = reserve((size_t)64 << 20);
		if (p == MAP_FAILED) break;
		p[((size_t)64 << 20) - 1] = 1;
	}
	printf("64M stacks: %d%s%s\n", n, n < 4096 ? ", then " : " (stopped)", n < 4096 ? strerror(errno) : "");
	struct rusage u;
	getrusage(RUSAGE_SELF, &u);
	printf("max rss: %ld (bytes on macOS, KiB on Linux)\n", (long)u.ru_maxrss);
	return 0;
}
