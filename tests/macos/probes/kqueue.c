/* For a kqueue poller (ROADMAP "Platform"): what kqueue accepts and
   reports for each kind of descriptor, a wakeup from another thread and
   child exit (which would replace the polling in wait_process). */
#include <stdio.h>
#if !defined(__APPLE__) && !defined(__FreeBSD__)
int main(void) { puts("skipped: no kqueue here"); return 0; }
#else
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <spawn.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/types.h>
#include <sys/event.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/wait.h>

extern char **environ;
static int kq;

static void add(const char *what, int fd, short filter) {
	struct kevent ev;
	EV_SET(&ev, fd, filter, EV_ADD | EV_ONESHOT, 0, 0, NULL);
	int r = kevent(kq, &ev, 1, NULL, 0, NULL);
	printf("%s: add %s: %s\n", what, filter == EVFILT_READ ? "read" : "write", r == 0 ? "ok" : strerror(errno));
}

static void drain(const char *what) {
	struct kevent ev[8];
	struct timespec ts = { 0, 200000000 };
	int n = kevent(kq, NULL, 0, ev, 8, &ts);
	printf("%s: %d events", what, n);
	for (int i = 0; i < n; i++)
		printf(" [ident=%lu filter=%d flags=0x%x fflags=0x%x data=%ld]", (unsigned long)ev[i].ident, ev[i].filter,
		       ev[i].flags, ev[i].fflags, (long)ev[i].data);
	puts("");
}

static void *trigger(void *arg) {
	usleep(50000);
	struct kevent ev;
	EV_SET(&ev, 1, EVFILT_USER, 0, NOTE_TRIGGER, 0, NULL);
	printf("EVFILT_USER trigger: %d\n", kevent(kq, &ev, 1, NULL, 0, NULL));
	return arg;
}

int main(void) {
	kq = kqueue();
	if (kq < 0) return perror("kqueue"), 1;

	int p[2];
	pipe(p);
	add("pipe", p[0], EVFILT_READ);
	add("pipe", p[1], EVFILT_WRITE);
	drain("pipe writable only");
	write(p[1], "x", 1);
	add("pipe", p[0], EVFILT_READ);
	drain("pipe readable");
	add("pipe", p[0], EVFILT_READ);
	close(p[1]);
	drain("pipe writer closed (EV_EOF=0x8000)");
	close(p[0]);

	int s[2];
	socketpair(AF_UNIX, SOCK_STREAM, 0, s);
	add("socket", s[0], EVFILT_READ);
	add("socket", s[0], EVFILT_WRITE);
	drain("socket writable only");
	/* Closing a descriptor drops its registrations. */
	close(s[0]);
	close(s[1]);
	drain("after close");

	int null = open("/dev/null", O_RDWR);
	add("/dev/null", null, EVFILT_READ);
	drain("/dev/null");

	FILE *f = tmpfile();
	add("regular file", fileno(f), EVFILT_READ);
	drain("empty regular file (epoll refuses files)");

	int tty = open("/dev/tty", O_RDWR | O_NONBLOCK);
	if (tty < 0) printf("/dev/tty: %s\n", strerror(errno));
	else add("/dev/tty", tty, EVFILT_READ), drain("tty");

	char fifo[64];
	snprintf(fifo, sizeof fifo, "/tmp/tygin_probe_%d", (int)getpid());
	if (mkfifo(fifo, 0600) == 0) {
		int r = open(fifo, O_RDONLY | O_NONBLOCK);
		add("fifo with no writer", r, EVFILT_READ);
		drain("fifo with no writer");
		close(r);
		unlink(fifo);
	}

	struct kevent ev;
	EV_SET(&ev, 1, EVFILT_USER, EV_ADD | EV_CLEAR, 0, 0, NULL);
	printf("EVFILT_USER add: %d\n", kevent(kq, &ev, 1, NULL, 0, NULL));
	pthread_t t;
	pthread_create(&t, NULL, trigger, NULL);
	drain("woken by another thread");
	pthread_join(t, NULL);

	char *argv[] = { "sh", "-c", "sleep 0.05; exit 7", NULL };
	for (int exited = 0; exited < 2; exited++) {
		pid_t pid;
		posix_spawnp(&pid, "sh", NULL, NULL, argv, environ);
		if (exited) usleep(300000); /* registered after the child has exited */
		EV_SET(&ev, pid, EVFILT_PROC, EV_ADD | EV_ONESHOT, NOTE_EXIT, 0, NULL);
		int r = kevent(kq, &ev, 1, NULL, 0, NULL);
		printf("EVFILT_PROC (%s): %s\n", exited ? "exited child" : "running child", r == 0 ? "ok" : strerror(errno));
		drain("child exit");
		int st;
		waitpid(pid, &st, 0);
		printf("status %d\n", WEXITSTATUS(st));
	}
	return 0;
}
#endif
