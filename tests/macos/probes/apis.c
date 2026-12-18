/* Which of the constants and calls that the runtime uses, or guards with
   #ifdef, are there? */
#include <stdio.h>
#include <stdlib.h>
#include <fcntl.h>
#include <signal.h>
#include <spawn.h>
#include <stdint.h>
#include <unistd.h>
#include <poll.h>
#include <time.h>
#include <sys/socket.h>
#include <sys/mman.h>
#include <sys/file.h>
#include <sys/stat.h>

#define HAS(x) printf("%-20s yes\n", #x)
#define NO(x) printf("%-20s no\n", #x)

int main(void) {
#ifdef MSG_NOSIGNAL
	HAS(MSG_NOSIGNAL);
#else
	NO(MSG_NOSIGNAL);
#endif
#ifdef SO_NOSIGPIPE
	HAS(SO_NOSIGPIPE);
#else
	NO(SO_NOSIGPIPE);
#endif
#ifdef F_SETNOSIGPIPE
	HAS(F_SETNOSIGPIPE);
#else
	NO(F_SETNOSIGPIPE);
#endif
#ifdef SOCK_CLOEXEC
	HAS(SOCK_CLOEXEC);
#else
	NO(SOCK_CLOEXEC);
#endif
#ifdef MAP_NORESERVE
	HAS(MAP_NORESERVE);
#else
	NO(MAP_NORESERVE);
#endif
#ifdef MADV_NOHUGEPAGE
	HAS(MADV_NOHUGEPAGE);
#else
	NO(MADV_NOHUGEPAGE);
#endif
#ifdef __SIZEOF_INT128__
	HAS(__int128);
#else
	NO(__int128);
#endif
#ifdef __APPLE__
	HAS(__APPLE__);
#else
	NO(__APPLE__);
#endif
	struct timespec a, b;
	clock_getres(CLOCK_MONOTONIC, &a);
	clock_gettime(CLOCK_MONOTONIC, &b);
	printf("CLOCK_MONOTONIC resolution %ld ns\n", a.tv_nsec);
	printf("online CPUs %ld\n", sysconf(_SC_NPROCESSORS_ONLN));
	/* posix_spawn with a working directory (macOS 10.15+). */
	posix_spawn_file_actions_t fa;
	posix_spawn_file_actions_init(&fa);
	printf("addchdir_np: %d\n", posix_spawn_file_actions_addchdir_np(&fa, "/"));
	/* flock, and poll on what macOS's poll is known to refuse. */
	int null = open("/dev/null", O_RDONLY);
	struct pollfd p = { null, POLLIN, 0 };
	int r = poll(&p, 1, 0);
	printf("poll /dev/null: r=%d revents=0x%x (POLLNVAL=0x%x)\n", r, p.revents, POLLNVAL);
	FILE *f = tmpfile();
	printf("flock: %d\n", flock(fileno(f), LOCK_EX | LOCK_NB));
	return 0;
}
