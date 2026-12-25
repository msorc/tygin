package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Child processes and signals. A process is a tl_file of kind
// TL_PROCESS: its fd is a pidfd (Linux) or a kqueue watching the child
// (macOS), with tasks, or -1, and pid is
// the child's. Its pipes are tl_files of kind TL_PIPE: file reads and
// writes work on them, and writes are not buffered and never raise
// SIGPIPE. With tasks a wait parks the task on the poller (pidfd) or
// sleeps in short steps; without tasks it blocks in waitpid.
//
// watch_signals (tasks only: it returns a channel endpoint) installs a
// handler that writes the signal's tag to a pipe; a thread of its own
// reads the pipe and sends the tag, without waiting, to each watcher.

// procBuiltins are the built-ins compiled by procCall.
var procBuiltins = map[string]bool{
	"spawn_process": true, "spawn_process_with": true, "wait_process": true, "kill_process": true,
	"watch_signals": true,
}

// procSupport is the C code for processes and signals, or "" if the
// program uses none (it follows netC).
func (g *gen) procSupport() string {
	if !g.proc {
		return ""
	}
	if g.threads {
		return "\n#ifndef _WIN32" + procC + sigC + "#endif\n"
	}
	return "\n#ifndef _WIN32" + procC + "#endif\n"
}

// argvC is a NULL-terminated char ** made from an array of strs or texts.
func argvC(e syntax.Expr, c string, n int) string {
	if rt := e.Info().RT; rt != nil && rt.Elem != nil && rt.Elem.Kind == syntax.RStr {
		return fmt.Sprintf("({ __auto_type x_%d = %s; tl_argv_strs(x_%d.len, x_%d.data); })", n, c, n, n)
	}
	return fmt.Sprintf("({ __auto_type x_%d = %s; tl_argv_texts(x_%d.len, x_%d.data); })", n, c, n, n)
}

func (g *gen) procCall(e *syntax.CallE, args []string) string {
	g.text = true
	g.proc = true
	g.counter++
	n := g.counter
	switch e.Name {
	case "spawn_process", "spawn_process_with":
		env, dir, modes := "NULL", `""`, args[1:]
		if e.Name == "spawn_process_with" {
			g.counter++
			env = argvC(e.Args[1], args[1], g.counter)
			dir = g.cstr(e.Args[2], args[2])
			modes = args[3:]
		}
		g.counter++
		argv := argvC(e.Args[0], args[0], g.counter)
		pipe := func(i int) string {
			return fmt.Sprintf("m_%d[%d] == 2 ? %s : %s", n, i,
				g.variant("pipe_end", "PipeEnd", fmt.Sprintf("io_%d[%d]", n, i)), g.variant("pipe_end", "NoPipe"))
		}
		return fmt.Sprintf("({ int m_%d[3] = { (%s).tag, (%s).tag, (%s).tag }; const char **a_%d = %s; const char **v_%d = %s; "+
			"tl_file *p_%d, *io_%d[3]; int e_%d = tl_spawn(a_%d, v_%d, %s, m_%d, &p_%d, io_%d); free(a_%d); free(v_%d); "+
			"e_%d ? %s : %s; })",
			n, modes[0], modes[1], modes[2], n, argv, n, env,
			n, n, n, n, n, dir, n, n, n, n, n,
			n, g.variant("spawned", "SpawnFailed", fmt.Sprintf("(int64_t)e_%d", n)),
			g.variant("spawned", "Spawned", fmt.Sprintf("p_%d", n), "("+pipe(0)+")", "("+pipe(1)+")", "("+pipe(2)+")"))
	case "wait_process":
		return fmt.Sprintf("tl_wait_process(%s)", args[0])
	case "kill_process":
		return fmt.Sprintf("tl_kill_process(%s, (%s).tag)", args[0], args[1])
	case "watch_signals":
		g.threads = true
		var mask []string
		for _, a := range args {
			mask = append(mask, fmt.Sprintf("(1u << (%s).tag)", a))
		}
		return fmt.Sprintf("tlrt_watch_signals(%s)", strings.Join(mask, " | "))
	}
	panic("cgen: unknown process built-in " + e.Name)
}

const procC = `
/* ---- child processes (TYGIN_PROC) ---- */
#include <spawn.h>
#include <signal.h>
#include <sys/wait.h>
#ifdef __linux__
#include <sys/syscall.h>
extern int pipe2(int fd[2], int flags);
#endif
extern char **environ;

/* The prelude enum signal's tags: SigHup, SigInt, SigQuit, SigKill,
   SigTerm, SigUsr1, SigUsr2. */
static const int tl_signos[] = { SIGHUP, SIGINT, SIGQUIT, SIGKILL, SIGTERM, SIGUSR1, SIGUSR2 };
#define TL_NSIGS 7

/* NULL-terminated copies of the pointers of an argv or environment
   (the strings stay where they are). */
static const char **tl_argv_texts(int64_t n, const tl_text *d) {
	const char **v = malloc(tl_bytes(sizeof *v, n + 1));
	if (!v) tl_oom();
	for (int64_t i = 0; i < n; i++) v[i] = (const char *)d[i].data;
	v[n] = NULL;
	return v;
}
static const char **tl_argv_strs(int64_t n, const char *const *d) {
	const char **v = malloc(tl_bytes(sizeof *v, n + 1));
	if (!v) tl_oom();
	for (int64_t i = 0; i < n; i++) v[i] = d[i];
	v[n] = NULL;
	return v;
}

/* A pipe whose ends close on exec, so that no other child inherits them. */
static int tl_pipe_cloexec(int fd[2]) {
#ifdef __linux__
	return pipe2(fd, O_CLOEXEC);
#else
	if (pipe(fd) != 0) return -1;
	fcntl(fd[0], F_SETFD, FD_CLOEXEC);
	fcntl(fd[1], F_SETFD, FD_CLOEXEC);
	return 0;
#endif
}

/* Writes what print has buffered, so that it comes out before what the
   child writes to an inherited stdout. */
static void tl_flush_stdout(void) {
#ifdef TL_TASKS
	tlrt_out_final();
#else
	fflush(stdout);
#endif
}

/* Starts argv[0] (looked up in PATH) with the environment envp (NULL:
   this one's) in the directory dir ("": this one's). mode[i] is the
   stdio tag of stream i: 0 inherit, 1 /dev/null, 2 a pipe, whose
   other end comes back in io[i] (NULL otherwise). 0 with *proc, or an
   errno (2, ENOENT, when there is no such program). */
static int tl_spawn(const char **argv, const char **envp, const char *dir, const int mode[3], tl_file **proc, tl_file *io[3]) {
	int fds[3][2] = { { -1, -1 }, { -1, -1 }, { -1, -1 } };
	posix_spawn_file_actions_t fa;
	posix_spawnattr_t at;
	int e = posix_spawn_file_actions_init(&fa);
	if (e) return e;
	e = posix_spawnattr_init(&at);
	if (e) {
		posix_spawn_file_actions_destroy(&fa);
		return e;
	}
	for (int i = 0; i < 3 && !e; i++) {
		if (mode[i] == 2) {
			if (tl_pipe_cloexec(fds[i]) != 0) e = errno ? errno : EMFILE;
			else e = posix_spawn_file_actions_adddup2(&fa, fds[i][i == 0 ? 0 : 1], i);
		} else if (mode[i] == 1) {
			e = posix_spawn_file_actions_addopen(&fa, i, "/dev/null", i == 0 ? O_RDONLY : O_WRONLY, 0);
		}
	}
	if (!e && *dir) e = posix_spawn_file_actions_addchdir_np(&fa, dir);
	/* The child starts with no signal blocked; exec resets handlers. */
	sigset_t none;
	sigemptyset(&none);
	if (!e) e = posix_spawnattr_setsigmask(&at, &none);
	if (!e) e = posix_spawnattr_setflags(&at, POSIX_SPAWN_SETSIGMASK);
	pid_t pid = 0;
	if (!e) {
		tl_flush_stdout();
		e = posix_spawnp(&pid, argv[0], &fa, &at, (char *const *)argv, (char *const *)(envp ? envp : (const char **)environ));
	}
	posix_spawn_file_actions_destroy(&fa);
	posix_spawnattr_destroy(&at);
	for (int i = 0; i < 3; i++) {
		int child = i == 0 ? 0 : 1, mine = fds[i][1 - child];
		if (fds[i][child] >= 0) close(fds[i][child]);
		io[i] = NULL;
		if (mine < 0) continue;
		if (e) {
			close(mine);
			continue;
		}
		if (TL_OPEN_NONBLOCK) fcntl(mine, F_SETFL, fcntl(mine, F_GETFL) | O_NONBLOCK);
#ifdef F_SETNOSIGPIPE
		if (i == 0) fcntl(mine, F_SETNOSIGPIPE, 1);
#endif
		io[i] = tl_file_new(mine, TL_PIPE);
	}
	if (e) return e;
	int pfd = -1;
#ifdef TLRT_KQUEUE
	/* A kqueue of the child's own, readable once it has exited: the wait
	   parks on it as on a pidfd. A child that has exited already is not
	   taken (ESRCH), and waitpid finds that at once. */
	if ((pfd = kqueue()) >= 0) {
		struct kevent ev;
		EV_SET(&ev, pid, EVFILT_PROC, EV_ADD, NOTE_EXIT, 0, NULL);
		if (kevent(pfd, &ev, 1, NULL, 0, NULL) != 0) {
			close(pfd);
			pfd = -1;
		} else {
			fcntl(pfd, F_SETFD, FD_CLOEXEC);
		}
	}
#elif defined(__linux__) && defined(SYS_pidfd_open)
	/* With tasks a wait parks on the poller until the pidfd is readable
	   (Linux 5.3 and later; ENOSYS before: then it polls). */
	if (TL_OPEN_NONBLOCK) pfd = (int)syscall(SYS_pidfd_open, pid, 0);
#endif
	tl_file *p = tl_file_new(pfd, TL_PROCESS);
	p->pid = pid;
	*proc = p;
	return 0;
}

/* Waits for p to end and frees it: the exit status 0..255, or -s after
   death by signal s (-128 if the status is lost: SIGCHLD ignored). The
   child is a zombie until then, so its pid is never reused while p
   lives. */
static int64_t tl_wait_process(tl_file *p) {
	int st = 0;
	pid_t r;
#ifdef TL_TASKS
	int64_t ms = 1;
	for (;;) {
		r = waitpid(p->pid, &st, WNOHANG);
		if (r < 0 && errno == EINTR) continue;
		if (r != 0) break;
		if (p->fd >= 0) TL_WAIT_FD(p->fd, POLLIN);
		else {
			tl_sleep_ms(ms); /* no pidfd: look again soon, then less often */
			if (ms < 32) ms *= 2;
		}
	}
#else
	while ((r = waitpid(p->pid, &st, 0)) < 0 && errno == EINTR) {}
#endif
	if (p->fd >= 0) close(p->fd);
	free(p);
	if (r < 0) return -128;
	if (WIFEXITED(st)) return WEXITSTATUS(st);
	if (WIFSIGNALED(st)) return -(int64_t)WTERMSIG(st);
	return -128;
}

static bool tl_kill_process(tl_file *p, int32_t sig) { return kill(p->pid, tl_signos[sig]) == 0; }

/* write(2) to a pipe whose reader may be gone: EPIPE, never SIGPIPE. */
static ssize_t tl_pipe_write(int fd, const void *p, size_t n) {
#ifdef F_SETNOSIGPIPE
	return write(fd, p, n); /* the pipe has F_SETNOSIGPIPE */
#else
	/* Block SIGPIPE in this thread for the write, and take away the one
	   it raised (it is pending for this thread only). */
#ifdef TL_TASKS
#define TL_SIGMASK pthread_sigmask
#else
#define TL_SIGMASK sigprocmask
#endif
	sigset_t pipe, old, pending;
	sigemptyset(&pipe);
	sigaddset(&pipe, SIGPIPE);
	sigpending(&pending);
	int had = sigismember(&pending, SIGPIPE);
	TL_SIGMASK(SIG_BLOCK, &pipe, &old);
	ssize_t r = write(fd, p, n);
	int e = errno;
	if (r < 0 && e == EPIPE && !had) {
		struct timespec z = { 0, 0 };
		while (sigtimedwait(&pipe, NULL, &z) < 0 && errno == EINTR) {}
	}
	TL_SIGMASK(SIG_SETMASK, &old, NULL);
	errno = e;
	return r;
#endif
}
`

// sigC is watch_signals, with tasks only (procC precedes it).
const sigC = `
/* ---- signals (TYGIN_SIGNALS) ---- */
/* A watcher: the channel its receiver reads, and the tags it watches.
   The runtime keeps the sender: the channel lives until the receiver
   is closed and the next signal finds that out. */
typedef struct tlrt_sigsub { tlrt_chan *c; unsigned mask; struct tlrt_sigsub *next; } tlrt_sigsub;
static struct {
	tlrt_lock mu; /* before any channel lock */
	tlrt_sigsub *subs;
	unsigned installed; /* tags whose signal has our handler */
	int pipe[2];
	int started;
} tlrt_sig;

/* The handler: only write(2), which is async-signal-safe. */
static void tlrt_sig_handler(int s) {
	int saved = errno;
	for (unsigned char t = 0; t < TL_NSIGS; t++)
		if (tl_signos[t] == s) {
			if (write(tlrt_sig.pipe[1], &t, 1) < 0) { /* full: signals are being dropped anyway */ }
			break;
		}
	errno = saved;
}

/* Whether a watcher's receiver is still open: then a task blocked on it
   may yet be woken, so that is no deadlock (tlrt_hold). */
static int tlrt_sig_open(void) {
	int any = 0;
	tlrt_lock_take(&tlrt_sig.mu);
	for (tlrt_sigsub *s = tlrt_sig.subs; s && !any; s = s->next) {
		tlrt_lock_take(&s->c->mu);
		any = s->c->receiver;
		tlrt_lock_give(&s->c->mu);
	}
	tlrt_lock_give(&tlrt_sig.mu);
	return any;
}

/* Hands each signal to the watchers of it, without waiting: one whose
   buffer is full misses it. Watchers whose receiver was closed are
   dropped; a signal that nobody watches any more gets its default
   action back and is raised again, as if it had never been watched. */
static void *tlrt_sig_main(void *arg) {
	(void)arg;
	for (;;) {
		unsigned char t;
		ssize_t r = read(tlrt_sig.pipe[0], &t, 1);
		if (r < 0 && errno == EINTR) continue;
		if (r <= 0 || t >= TL_NSIGS) return NULL;
		int32_t msg = t; /* a tl_enum_signal is { int32_t tag } */
		int got = 0;
		tlrt_lock_take(&tlrt_sig.mu);
		for (tlrt_sigsub **p = &tlrt_sig.subs; *p;) {
			tlrt_sigsub *s = *p;
			tlrt_lock_take(&s->c->mu);
			int open = s->c->receiver;
			if (open && (s->mask >> t & 1)) {
				tlrt_try_send(s->c, &msg);
				got = 1;
			}
			tlrt_lock_give(&s->c->mu);
			if (open) {
				p = &s->next;
				continue;
			}
			*p = s->next;
			tlrt_chan_close(s->c, 1);
			free(s);
		}
		if (!got) {
			signal(tl_signos[t], SIG_DFL);
			tlrt_sig.installed &= ~(1u << t);
		}
		tlrt_lock_give(&tlrt_sig.mu);
		if (!got) kill(getpid(), tl_signos[t]);
	}
}

/* A receiver of the signals whose tags are in mask (16 buffered). */
static tlrt_chan *tlrt_watch_signals(unsigned mask) {
	tlrt_chan *c = tlrt_chan_new(16, sizeof(int32_t), NULL);
	tlrt_sigsub *s = malloc(sizeof *s);
	if (!s) tl_oom();
	s->c = c, s->mask = mask;
	tlrt_lock_take(&tlrt_sig.mu);
	if (!tlrt_sig.started) {
		tlrt_sig.started = 1;
		if (tl_pipe_cloexec(tlrt_sig.pipe) != 0) tl_oom();
		fcntl(tlrt_sig.pipe[1], F_SETFL, fcntl(tlrt_sig.pipe[1], F_GETFL) | O_NONBLOCK);
		pthread_t th;
		if (pthread_create(&th, NULL, tlrt_sig_main, NULL) != 0) tl_oom();
		pthread_detach(th);
		atomic_store(&tlrt_hold, tlrt_sig_open);
	}
	s->next = tlrt_sig.subs;
	tlrt_sig.subs = s;
	for (unsigned t = 0; t < TL_NSIGS; t++)
		if ((mask >> t & 1) && !(tlrt_sig.installed >> t & 1)) {
			struct sigaction sa;
			memset(&sa, 0, sizeof sa);
			sa.sa_handler = tlrt_sig_handler;
			sa.sa_flags = SA_RESTART;
			sigemptyset(&sa.sa_mask);
			sigaction(tl_signos[t], &sa, NULL);
			tlrt_sig.installed |= 1u << t;
		}
	tlrt_lock_give(&tlrt_sig.mu);
	return c;
}
`
