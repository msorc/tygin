package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// Windows. The generated C is the same for every platform; under _WIN32
// the code here stands in for the Unix calls that the runtime makes. It
// needs a compiler with the mingw-w64 headers and libraries (zig cc,
// llvm-mingw). The parts:
//
//	winBase   in the prelude: headers, UTF-8, errors, waiting
//	winStack  in stackC: stacks are fibers, behind the names of ucontext
//	winInput  in ioPlain: stdin of programs without tasks
//	winFiles  in textC: files, directories, locks
//	winPoll   in runtimeC: stdin read by a thread of its own
//
// Sockets, TLS, child processes, signals and permission bits are not
// there. A program whose main can reach one of them is refused
// (Unsupported); where only dead code of an imported module names them,
// winNone keeps the C compiling.

// winMissing says what Windows lacks for a built-in, by its name. What
// works on a conn or listener needs no entry: only these make one.
var winMissing = map[string]string{
	"listen_tcp": "sockets", "connect_tcp": "sockets", "connect_tcp_within": "sockets", "bind_udp": "sockets",
	"listen_unix": "Unix sockets", "connect_unix": "Unix sockets", "listen_inherited": "sockets",
	"listen_tls": "TLS", "listen_tls_with": "TLS", "connect_tls": "TLS", "connect_tls_ca": "TLS", "connect_tls_with": "TLS",
	"spawn_process": "child processes", "spawn_process_with": "child processes", "watch_signals": "signals",
	"file_perms": "permission bits and owners of files", "chmod": "permission bits and owners of files",
}

// Unsupported lists the uses of built-ins that the runtime does not have
// on the system os (a GOOS name) and that main, or the functions named in
// from (tests, benchmarks), may reach. A use inside the standard library is
// reported where the program calls into it.
func Unsupported(prog *syntax.Program, os string, from ...string) []*diag.Error {
	if os != "windows" {
		return nil
	}
	if len(from) == 0 {
		from = []string{"main"}
	}
	g := &gen{fdecls: declsByName(prog)}
	return g.unsupported(from...)
}

func (g *gen) unsupported(from ...string) []*diag.Error {
	type visit struct {
		d  *syntax.FnDecl
		at diag.Pos // the last call on the way here outside std
	}
	own := func(p diag.Pos) bool { return !strings.HasPrefix(p.File, "std/") }
	var errs []*diag.Error
	seen := map[*syntax.FnDecl]bool{}
	told := map[string]bool{}
	var todo []visit
	for _, name := range from {
		if d := g.fdecls[name]; d != nil {
			seen[d] = true
			todo = append(todo, visit{d, d.Pos})
		}
	}
	for len(todo) > 0 {
		v := todo[0]
		todo = todo[1:]
		at := v.at
		reach := func(d *syntax.FnDecl) {
			if d != nil && !seen[d] {
				seen[d] = true
				todo = append(todo, visit{d, at})
			}
		}
		var use func(e syntax.Expr)
		use = func(e syntax.Expr) {
			if p := e.Info().Pos; p.Line > 0 && own(p) {
				at = p
			}
			switch e := e.(type) {
			case *syntax.VarE:
				reach(g.fdecls[e.Fn])
			case *syntax.UnE:
				if e.Call != nil {
					syntax.Walk(e.Call, use)
				}
			case *syntax.BinE:
				if e.Call != nil {
					syntax.Walk(e.Call, use)
				}
			case *syntax.CallE:
				switch {
				case e.FnValue:
					reach(g.fdecls[e.CName])
				case e.DynPack != nil:
					for _, name := range e.DynPack.Fns {
						reach(g.fdecls[name])
					}
				case e.Ctor != nil || e.Erased:
				case g.fnCallee(e) != nil:
					reach(g.fnCallee(e))
				case e.Indirect == nil && e.Dyn == nil && winMissing[e.Name] != "":
					key := at.String() + e.Name
					if told[key] {
						break
					}
					told[key] = true
					err := diag.Errorf(at, "%s: programs for Windows have no %s", e.Name, winMissing[e.Name])
					if !own(e.Pos) {
						err.Note("%s is called in %s:%d", e.Name, e.Pos.File, e.Pos.Line)
					}
					errs = append(errs, err)
				}
			}
			at = v.at
		}
		if v.d.Body != nil {
			syntax.Walk(v.d.Body, use)
		}
	}
	return errs
}

// winError stops the C compiler for Windows at the first thing that
// Unsupported finds: for those who compile the C of 'emit-c' themselves.
func (g *gen) winError() string {
	errs := g.unsupported("main")
	if len(errs) == 0 {
		return ""
	}
	e := errs[0]
	if e.Pos.File == "" {
		e.Pos.File = g.root
	}
	return fmt.Sprintf("#ifdef _WIN32\n#error %s\n#endif\n", cstring(fmt.Sprintf("%s:%d: %s", e.Pos.File, e.Pos.Line, e.Msg)))
}

// winBase opens the prelude: some of it must precede every header.
const winBase = `#ifdef _WIN32
#ifndef __MINGW32__
#error "tygin: for Windows, use a C compiler with the mingw-w64 libraries: zig cc -target x86_64-windows-gnu, or llvm-mingw"
#endif
#define _CRT_RAND_S
#ifndef _FILE_OFFSET_BITS
#define _FILE_OFFSET_BITS 64
#endif
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0A00
#endif
#define WIN32_LEAN_AND_MEAN
#define NOGDI
#define NOUSER
#define NOMINMAX
#include <windows.h>
/* Words that windows.h takes, and a field of a record may be named. */
#undef near
#undef far
#undef pascal
#undef cdecl
#undef small
#undef interface
#endif
`

// winExit gives tl_exit, which every exit of a program goes through. On
// Windows other threads (workers, helpers of parallel loops) run on while
// exit cleans up, and winpthreads, in the version of llvm-mingw, frees its
// thread-local slot there: a thread that calls a pthread function after
// that aborts the program. So the process ends before that cleanup, which
// is the last of the atexit handlers.
const winExit = `
#ifdef _WIN32
#include <stdio.h>
#include <stdlib.h>
static int tl_win_code = -1; /* the status of tl_exit; -1: C code called exit itself */
static void tl_win_end(void) {
	if (tl_win_code < 0) return;
	fflush(NULL);
	TerminateProcess(GetCurrentProcess(), (UINT)tl_win_code);
}
static _Noreturn void tl_exit(int code) {
	tl_win_code = code & 255; /* as on Unix */
	exit(tl_win_code);
}
#else
#define tl_exit exit
#endif
`

// winHelp follows the headers of the prelude and tl_stop.
const winHelp = `
#ifdef _WIN32
/* ---- Windows: texts are UTF-8 here and UTF-16 there ---- */
#include <errno.h>
#include <fcntl.h>
#include <io.h>
#include <string.h>
/* Both results are from malloc. What is no Unicode becomes U+FFFD. */
static wchar_t *tl_wide(const char *s) {
	int n = MultiByteToWideChar(CP_UTF8, 0, s, -1, NULL, 0);
	wchar_t *w = malloc(sizeof *w * (size_t)(n > 0 ? n : 1));
	if (!w) tl_oom();
	w[0] = 0;
	MultiByteToWideChar(CP_UTF8, 0, s, -1, w, n);
	return w;
}
static char *tl_utf8(const wchar_t *w) {
	int n = WideCharToMultiByte(CP_UTF8, 0, w, -1, NULL, 0, NULL, NULL);
	char *s = malloc((size_t)(n > 0 ? n : 1));
	if (!s) tl_oom();
	s[0] = 0;
	WideCharToMultiByte(CP_UTF8, 0, w, -1, s, n, NULL, NULL);
	return s;
}
/* path for a Windows call, from malloc. A long one needs the prefix \\?\,
   which takes only whole paths with backslashes. */
static wchar_t __attribute__((unused)) *tl_win_path(const char *path) {
	wchar_t *w = tl_wide(path), *part;
	if (wcslen(w) < 240 || !wcsncmp(w, L"\\\\?\\", 4)) return w;
	DWORD n = GetFullPathNameW(w, 0, NULL, NULL);
	wchar_t *full = malloc(sizeof *full * ((size_t)n + 8));
	if (!full) tl_oom();
	bool net = (w[0] == '\\' || w[0] == '/') && (w[1] == '\\' || w[1] == '/');
	wcscpy(full, net ? L"\\\\?\\UNC" : L"\\\\?\\");
	n = GetFullPathNameW(w, n + 1, full + (net ? 6 : 4), &part); /* \\host\x: the prefix takes one of the two */
	if (net) full[6] = 'C', full[7] = '\\';
	free(w);
	return full;
}
/* A variable of the environment, valid until this thread asks again. */
static char __attribute__((unused)) *tl_getenv(const char *name) {
	static __thread char *last;
	wchar_t *w = tl_wide(name), *v = NULL;
	DWORD cap = 0, n;
	SetLastError(0);
	while ((n = GetEnvironmentVariableW(w, v, cap)) > cap || (n == cap && n > 0)) {
		free(v);
		if (!(v = malloc(sizeof *v * (size_t)(cap = n + 1)))) tl_oom();
	}
	bool set = n > 0 || GetLastError() != ERROR_ENVVAR_NOT_FOUND;
	free(last);
	last = set ? tl_utf8(v ? v : L"") : NULL;
	free(w);
	free(v);
	return last;
}
/* The errno for the last error of a Windows call. */
static int tl_win_errno(void) {
	switch (GetLastError()) {
	case ERROR_FILE_NOT_FOUND: case ERROR_PATH_NOT_FOUND: case ERROR_INVALID_NAME: case ERROR_BAD_PATHNAME:
	case ERROR_BAD_NETPATH: case ERROR_BAD_NET_NAME: case ERROR_INVALID_DRIVE: return ENOENT;
	case ERROR_ACCESS_DENIED: case ERROR_SHARING_VIOLATION: case ERROR_LOCK_VIOLATION: return EACCES;
	case ERROR_FILE_EXISTS: case ERROR_ALREADY_EXISTS: return EEXIST;
	case ERROR_TOO_MANY_OPEN_FILES: return EMFILE;
	case ERROR_NOT_ENOUGH_MEMORY: case ERROR_OUTOFMEMORY: return ENOMEM;
	case ERROR_DISK_FULL: case ERROR_HANDLE_DISK_FULL: return ENOSPC;
	case ERROR_DIRECTORY: return ENOTDIR;
	case ERROR_DIR_NOT_EMPTY: return ENOTEMPTY;
	case ERROR_FILENAME_EXCED_RANGE: return ENAMETOOLONG;
	case ERROR_BROKEN_PIPE: case ERROR_NO_DATA: return EPIPE;
	case ERROR_WRITE_PROTECT: return EROFS;
	case ERROR_INVALID_HANDLE: return EBADF;
	}
	return EIO;
}
static HANDLE tl_win_handle(int fd) { return (HANDLE)_get_osfhandle(fd); }
static bool tl_win_console(int fd) {
	DWORD mode;
	return GetConsoleMode(tl_win_handle(fd), &mode);
}
/* Waits for ns nanoseconds (< 0: for ever), or until wake is signalled if
   it is not NULL. Sleep counts in ticks of 16 ms; a high-resolution timer
   (Windows 10 1803) does not. */
static void tl_win_wait(HANDLE wake, int64_t ns) {
	static __thread HANDLE timer;
	HANDLE on[2] = { wake };
	DWORD n = wake != NULL;
	if (ns >= 0) {
		if (!timer) timer = CreateWaitableTimerExW(NULL, NULL, 2 /* CREATE_WAITABLE_TIMER_HIGH_RESOLUTION */, TIMER_ALL_ACCESS);
		if (!timer) timer = CreateWaitableTimerExW(NULL, NULL, 0, TIMER_ALL_ACCESS);
		LARGE_INTEGER due = { .QuadPart = -(ns / 100 + 1) };
		if (!timer || !SetWaitableTimer(timer, &due, 0, NULL, NULL, FALSE)) tl_oom();
		on[n++] = timer;
	}
	if (n) WaitForMultipleObjects(n, on, FALSE, INFINITE);
	else Sleep(INFINITE);
}
/* The CPUs that this process may use. */
static long __attribute__((unused)) tl_win_cpus(void) {
	DWORD_PTR mine = 0, all = 0;
	GetProcessAffinityMask(GetCurrentProcess(), &mine, &all);
	return __builtin_popcountll(mine);
}
/* A line typed at a console, as UTF-8 that ends in '\n' alone. Up to n
   bytes of it; 0 at the end (Ctrl-Z). One thread at a time. */
static int __attribute__((unused)) tl_win_typed(char *p, int n) {
	static char buf[4096];
	static int at, end;
	static wchar_t half; /* of a character that the last read cut */
	while (at == end) {
		wchar_t w[1024];
		DWORD k = 0, j = 0, m = 0;
		if (half) w[j++] = half, half = 0;
		SetLastError(0);
		if (!ReadConsoleW(tl_win_handle(0), w + j, 1024 - j, &k, NULL)) return 0;
		if (k == 0 && GetLastError() == ERROR_OPERATION_ABORTED) { /* Ctrl-C: the program is being stopped */
			Sleep(100);
			continue;
		}
		if (k == 0 || w[j] == 26) return 0;
		k += j;
		if (w[k - 1] >= 0xD800 && w[k - 1] < 0xDC00) half = w[--k];
		for (DWORD i = 0; i < k; i++)
			if (w[i] != '\r' || (i + 1 < k && w[i + 1] != '\n')) w[m++] = w[i];
		at = 0, end = WideCharToMultiByte(CP_UTF8, 0, w, (int)m, buf, sizeof buf, NULL, NULL);
	}
	if (n > end - at) n = end - at;
	memcpy(p, buf + at, (size_t)n);
	at += n;
	return n;
}
#define pause() Sleep(INFINITE)
#endif
`

// winStack stands in for ucontext and mmap: a context is a fiber, whose
// stack Windows reserves, commits as it is used, and guards. A fiber may
// go on in another thread than the one it stopped in, as a task does.
const winStack = `
/* ---- Windows: contexts are fibers ---- */
typedef struct ucontext_t {
	void *fiber;
	void (*fn)(void);
	size_t size;
	struct ucontext_t *uc_link;
} ucontext_t;
#define getcontext(c) ((void)0)
/* Room below the guard for tl_win_fault to run in. */
static void tl_win_guard(void) {
	ULONG n = 16384;
	SetThreadStackGuarantee(&n);
}
static int swapcontext(ucontext_t *from, ucontext_t *to) {
	if (!IsThreadAFiber() && !ConvertThreadToFiberEx(NULL, FIBER_FLAG_FLOAT_SWITCH)) tl_oom();
	from->fiber = GetCurrentFiber();
	SwitchToFiber(to->fiber);
	return 0;
}
static void CALLBACK tl_win_fiber(void *p) {
	ucontext_t *c = p, self;
	tl_win_guard();
	c->fn();
	swapcontext(&self, c->uc_link); /* a fiber that returned would end the thread */
}
static void makecontext(ucontext_t *c, void (*fn)(void), int n) {
	(void)n;
	c->fn = fn;
	c->fiber = CreateFiberEx(4096, c->size, FIBER_FLAG_FLOAT_SWITCH, tl_win_fiber, c);
	if (!c->fiber) tl_oom();
}
/* The stack comes with the fiber, from makecontext. */
static char *tl_stack_alloc(size_t size) {
	static char none;
	(void)size;
	return &none;
}
static void __attribute__((unused)) tl_stack_free(ucontext_t *c, char *stack, size_t size) {
	(void)stack, (void)size;
	DeleteFiber(c->fiber);
}
static void tl_ctx_stack(ucontext_t *c, char *stack, size_t size) {
	(void)stack;
	c->size = size;
}
static LONG CALLBACK tl_win_fault(EXCEPTION_POINTERS *e) {
	if (e->ExceptionRecord->ExceptionCode != EXCEPTION_STACK_OVERFLOW) return EXCEPTION_CONTINUE_SEARCH;
	static const char msg[] = "tygin: stack overflow (set TYGIN_STACK or, for tasks, TYGIN_TASK_STACK to a larger size, e.g. TYGIN_STACK=4G)\n";
	DWORD n;
	WriteFile(GetStdHandle(STD_ERROR_HANDLE), msg, sizeof msg - 1, &n, NULL);
	TerminateProcess(GetCurrentProcess(), EXCEPTION_STACK_OVERFLOW);
	return EXCEPTION_CONTINUE_SEARCH;
}
static UINT tl_win_codepage;
static void tl_win_restore(void) { SetConsoleOutputCP(tl_win_codepage); }
WINBASEAPI wchar_t **WINAPI CommandLineToArgvW(const wchar_t *line, int *n);
/* The start of C main: bytes go through stdin, stdout and stderr as they
   are, a console shows them as UTF-8, and arguments are UTF-8. */
static void tl_win_start(void) {
	atexit(tl_win_end); /* first, so it runs after every handler of the program */
	for (int fd = 0; fd < 3; fd++) _setmode(fd, _O_BINARY);
	if ((tl_win_console(1) || tl_win_console(2)) && (tl_win_codepage = GetConsoleOutputCP()) != CP_UTF8) {
		SetConsoleOutputCP(CP_UTF8);
		atexit(tl_win_restore);
	}
	AddVectoredExceptionHandler(1, tl_win_fault);
	wchar_t **w = CommandLineToArgvW(GetCommandLineW(), &tl_argc);
	if (!w || !(tl_argv = calloc((size_t)tl_argc + 1, sizeof *tl_argv))) tl_oom();
	for (int i = 0; i < tl_argc; i++) tl_argv[i] = tl_utf8(w[i]);
	LocalFree(w);
}
`

// winMain is mainPlain's C main.
const winMain = `
static ucontext_t tl_main_ctx, tl_back_ctx;
static void tl_main_entry(void) { tf_main(); }
int main(void) {
	tl_win_start();
	tl_ctx_stack(&tl_main_ctx, NULL, tl_stack_size("TYGIN_STACK", TL_MAIN_STACK));
	tl_main_ctx.uc_link = &tl_back_ctx;
	makecontext(&tl_main_ctx, tl_main_entry, 0);
	swapcontext(&tl_back_ctx, &tl_main_ctx);
	tl_exit(0);
}
`

// winInput is stdin without tasks: stdio, but for a console, which gives
// letters outside ASCII only to ReadConsoleW.
const winInput = `
static int tl_win_typing = -1; /* stdin is a console; -1: not looked yet */
static int tl_win_back = -1;   /* the byte that tl_win_getc gives next */
static int tl_win_getc(void) {
	int c = tl_win_back;
	if (c >= 0) {
		tl_win_back = -1;
		return c;
	}
	if (tl_win_typing < 0) tl_win_typing = tl_win_console(0);
	if (!tl_win_typing) return _getc_nolock(stdin);
	unsigned char b;
	return tl_win_typed((char *)&b, 1) ? b : EOF;
}
static int64_t tl_read_int(void) {
	int c, n = 0;
	char tok[64];
	do c = tl_win_getc(); while (c == ' ' || (c >= '\t' && c <= '\r'));
	if (c == '-' || c == '+') tok[n++] = (char)c, c = tl_win_getc();
	int digits = n;
	for (; c >= '0' && c <= '9'; c = tl_win_getc())
		if (n < 63) tok[n++] = (char)c;
	tl_win_back = c;
	if (n == digits) { fflush(stdout); fputs("tygin: expected an integer on stdin\n", stderr); tl_exit(1); }
	tok[n] = 0;
	return strtoll(tok, NULL, 10);
}
static int64_t tl_read_byte(void) {
	int c = tl_win_getc();
	return c == EOF ? -1 : c;
}
`

// winFiles has what textC, binC and netC's directories use. A file is
// opened so that others may delete it meanwhile, as Unix allows.
const winFiles = `
/* ---- Windows: files ---- */
#include <process.h>
#define O_CLOEXEC 0 /* handles are not inherited anyway */
#define O_NONBLOCK 0
static bool tl_win_is_dir(const wchar_t *w) {
	DWORD a = GetFileAttributesW(w);
	return a != INVALID_FILE_ATTRIBUTES && (a & FILE_ATTRIBUTE_DIRECTORY);
}
static int tl_win_open(const char *path, int flags) {
	wchar_t *w = tl_win_path(path);
	/* Appending alone (no FILE_WRITE_DATA) writes at the end even while
	   others do; a lock takes FILE_READ_DATA then. */
	DWORD add = FILE_APPEND_DATA | FILE_WRITE_ATTRIBUTES | SYNCHRONIZE;
	DWORD how = flags & O_APPEND ? add | FILE_READ_DATA : flags & O_RDWR ? GENERIC_READ | GENERIC_WRITE : flags & O_WRONLY ? GENERIC_WRITE : GENERIC_READ;
	DWORD share = FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE;
	DWORD make = flags & O_EXCL ? CREATE_NEW : flags & O_CREAT ? OPEN_ALWAYS : OPEN_EXISTING;
	HANDLE h = CreateFileW(w, how, share, NULL, make, FILE_ATTRIBUTE_NORMAL, NULL);
	if (h == INVALID_HANDLE_VALUE && (flags & O_APPEND) && GetLastError() == ERROR_ACCESS_DENIED)
		h = CreateFileW(w, add, share, NULL, make, FILE_ATTRIBUTE_NORMAL, NULL);
	int e = h == INVALID_HANDLE_VALUE ? tl_win_errno() : 0;
	if (e == EACCES && tl_win_is_dir(w)) e = EISDIR;
	free(w);
	if (!e && (flags & O_TRUNC) && GetFileType(h) == FILE_TYPE_DISK && !SetEndOfFile(h)) e = tl_win_errno();
	int fd = e ? -1 : _open_osfhandle((intptr_t)h, _O_BINARY | (flags & (O_APPEND | O_WRONLY | O_RDWR)));
	if (fd < 0) {
		if (!e) e = EMFILE;
		if (h != INVALID_HANDLE_VALUE) CloseHandle(h);
		errno = e;
	}
	return fd;
}
static int64_t tl_win_seek(int fd, int64_t to, int from) {
	if (GetFileType(tl_win_handle(fd)) == FILE_TYPE_DISK) return _lseeki64(fd, to, from);
	errno = ESPIPE;
	return -1;
}
static bool tl_win_on_path(BOOL (WINAPI *f)(const wchar_t *), const char *path) {
	wchar_t *w = tl_win_path(path);
	bool ok = f(w);
	if (!ok) errno = tl_win_errno();
	free(w);
	return ok;
}
/* The name is gone at once, also while the file is open. DeleteFileW, for
   file systems that cannot do that, may keep it until the file is closed. */
static BOOL WINAPI tl_win_unlink(const wchar_t *w) {
	struct { DWORD flags; } how = { 1 | 2 | 16 }; /* FILE_DISPOSITION_DELETE, _POSIX_SEMANTICS, _IGNORE_READONLY_ATTRIBUTE */
	if (tl_win_is_dir(w)) return SetLastError(ERROR_ACCESS_DENIED), FALSE;
	HANDLE h = CreateFileW(w, DELETE, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_FLAG_OPEN_REPARSE_POINT, NULL);
	if (h == INVALID_HANDLE_VALUE) return FALSE;
	BOOL ok = SetFileInformationByHandle(h, (FILE_INFO_BY_HANDLE_CLASS)21 /* FileDispositionInfoEx */, &how, sizeof how);
	CloseHandle(h);
	return ok || DeleteFileW(w);
}
static BOOL WINAPI tl_win_mkdir(const wchar_t *w) { return CreateDirectoryW(w, NULL); }
static BOOL WINAPI tl_win_exists(const wchar_t *w) { return GetFileAttributesW(w) != INVALID_FILE_ATTRIBUTES; }
#define open(path, flags, mode) tl_win_open(path, flags)
#define read(fd, p, n) _read(fd, p, (unsigned)((n) < (1 << 30) ? (n) : (1 << 30)))
#define write(fd, p, n) _write(fd, p, (unsigned)((n) < (1 << 30) ? (n) : (1 << 30)))
#define lseek(fd, to, from) tl_win_seek(fd, to, from)
#define unlink(path) (tl_win_on_path(tl_win_unlink, path) ? 0 : -1)
#define mkdir(path, mode) (tl_win_on_path(tl_win_mkdir, path) ? 0 : -1)
#define rmdir(path) (tl_win_on_path(RemoveDirectoryW, path) ? 0 : -1)
#define access(path, mode) (tl_win_on_path(tl_win_exists, path) ? 0 : -1)
/* flock on one byte far past the end: LockFileEx keeps others from reading
   and writing what it locks, which flock does not. */
#define LOCK_SH 1
#define LOCK_EX 2
#define LOCK_NB 4
#define LOCK_UN 8
static int __attribute__((unused)) flock(int fd, int op) {
	HANDLE h = tl_win_handle(fd);
	OVERLAPPED at = { .OffsetHigh = 0x7fffffff };
	BOOL had = UnlockFileEx(h, 0, 1, 0, &at); /* a lock replaces the one that is held */
	(void)had;
	if (op & LOCK_UN) return 0;
	DWORD how = (op & LOCK_EX ? LOCKFILE_EXCLUSIVE_LOCK : 0) | (op & LOCK_NB ? LOCKFILE_FAIL_IMMEDIATELY : 0);
	if (LockFileEx(h, how, 0, 1, 0, &at)) return 0;
	errno = GetLastError() == ERROR_LOCK_VIOLATION || GetLastError() == ERROR_IO_PENDING ? EWOULDBLOCK : tl_win_errno();
	return -1;
}
/* What only conns wait for, and there are none. */
struct pollfd { int fd; short events, revents; };
#ifndef POLLIN
#define POLLIN 1
#define POLLOUT 4
#endif
#define poll(p, n, ms) 1
`

// winInfo is tl_file_info of stdC.
const winInfo = `
static int tl_file_info(const char *path, int64_t *size, int64_t *kind, int64_t *mtime) {
	wchar_t *w = tl_win_path(path);
	HANDLE h = CreateFileW(w, 0, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
	int e = h == INVALID_HANDLE_VALUE ? tl_win_errno() : 0;
	free(w);
	if (e) return e;
	BY_HANDLE_FILE_INFORMATION i;
	*size = 0, *kind = 2, *mtime = 0;
	if (GetFileType(h) == FILE_TYPE_DISK && GetFileInformationByHandle(h, &i)) {
		*kind = i.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY ? 1 : 0;
		*size = *kind ? 0 : (int64_t)i.nFileSizeHigh << 32 | i.nFileSizeLow;
		/* 100 ns since 1601 */
		*mtime = (((int64_t)i.ftLastWriteTime.dwHighDateTime << 32 | i.ftLastWriteTime.dwLowDateTime) - 116444736000000000) / 10000000;
	}
	CloseHandle(h);
	return 0;
}
`

// winList is the loop of tl_list_dir, netC.
const winList = `
static int tl_list_dir(const char *path, tl_text **out, int64_t *n) {
	tl_text pat = tl_text_of(path);
	pat = tl_append_text(pat, tl_text_lend(pat.len && (pat.data[pat.len - 1] == '/' || pat.data[pat.len - 1] == '\\') ? "*" : "/*"));
	wchar_t *w = *path ? tl_win_path((const char *)pat.data) : tl_wide("");
	free(pat.data);
	WIN32_FIND_DATAW d;
	HANDLE h = FindFirstFileExW(w, FindExInfoBasic, &d, FindExSearchNameMatch, NULL, 0);
	int e = h == INVALID_HANDLE_VALUE ? tl_win_errno() : 0;
	free(w);
	if (e == ENOENT && *path) { /* the directory of a file is "not found" */
		w = tl_win_path(path);
		if (GetFileAttributesW(w) != INVALID_FILE_ATTRIBUTES) e = tl_win_is_dir(w) ? 0 : ENOTDIR;
		free(w);
	}
	if (e) return e;
	tl_text *v = NULL;
	int64_t k = 0, cap = 0;
	for (BOOL more = h != INVALID_HANDLE_VALUE; more; more = FindNextFileW(h, &d)) {
		if (!wcscmp(d.cFileName, L".") || !wcscmp(d.cFileName, L"..")) continue;
		if (k == cap) {
			cap = cap ? 2 * cap : 16;
			v = realloc(v, tl_bytes(sizeof *v, cap));
			if (!v) tl_oom();
		}
		char *name = tl_utf8(d.cFileName);
		v[k++] = tl_text_of(name);
		free(name);
	}
	if (h != INVALID_HANDLE_VALUE) FindClose(h);
	if (k) qsort(v, (size_t)k, sizeof *v, tl_name_cmp);
	*out = v;
	*n = k;
	return 0;
}
`

// winNone stands in for sockets, TLS, processes and signals: only code
// that never runs names them there (Unsupported).
const winNone = `
#define tl_listen_tcp(...) ENOSYS
#define tl_connect_tcp(...) ENOSYS
#define tl_connect_tcp_until(...) ENOSYS
#define tl_connect_unix(...) ENOSYS
#define tl_listen_unix(...) ENOSYS
#define tl_listen_inherited(...) ENOSYS
#define tl_bind_udp(...) ENOSYS
#define tl_accept(...) ENOSYS
#define tl_recv_from(...) ENOSYS
#define tl_send_to(...) false
#define tl_set_sockopt(...) false
#define tl_local_port(...) ((int64_t)0)
#define tl_listen_tls(...) 1
#define tl_listen_tls_with(...) 1
#define tl_connect_tls(...) 1
#define tl_connect_tls_with(...) 1
#define tl_start_tls(...) 1
#define tl_tls_alpn(...) false
#define tl_tls_peer_verified(...) false
#define tl_argv_strs(...) NULL
#define tl_argv_texts(...) NULL
#define tl_spawn(...) ENOSYS
#define tl_wait_process(...) ((int64_t)-128)
#define tl_kill_process(...) false
#define tlrt_watch_signals(...) ((tlrt_chan *)NULL)
`

// winPoll is what the task runtime waits with: an event that wakes the
// poller, and a thread that reads stdin, since a read of a pipe or a
// console can only block. The thread reads when a task asks for more and
// nothing is there; files and arrived bytes are read directly.
const winPoll = `
#define POLLIN 1
#define POLLOUT 4
#define POLLERR 8
#define POLLHUP 16
#define POLLNVAL 32
static struct {
	HANDLE ask;     /* the thread shall read */
	atomic_int st;  /* 0 idle, 1 reading, 2 the bytes at at are to be taken */
	int console, at, n, err;
	char buf[4096];
} tlrt_typed;
`

// winRead follows the poller.
const winRead = `
static void *tlrt_typed_main(void *arg) {
	(void)arg;
	for (;;) {
		WaitForSingleObject(tlrt_typed.ask, INFINITE);
		int n = tlrt_typed.console ? tl_win_typed(tlrt_typed.buf, sizeof tlrt_typed.buf) : _read(0, tlrt_typed.buf, sizeof tlrt_typed.buf);
		tlrt_typed.at = 0, tlrt_typed.n = n, tlrt_typed.err = n < 0 ? errno : 0;
		tlrt_lock_take(&tlrt_io.mu);
		atomic_store(&tlrt_typed.st, 2);
		tlrt_fd_wake_all(tlrt_fd_take(0, POLLIN));
		tlrt_lock_give(&tlrt_io.mu);
	}
	return NULL;
}
/* Whether fd is ready for events now. Only stdin ever is not; its reader
   holds tlrt_in.mu. */
static int tlrt_ready(int fd, short events) {
	if (fd != 0 || !(events & POLLIN)) return 1;
	int st = atomic_load(&tlrt_typed.st);
	if (st) return st == 2;
	HANDLE h = tl_win_handle(0);
	DWORD there = 0;
	DWORD type = GetFileType(h);
	if (type == FILE_TYPE_DISK || (type == FILE_TYPE_PIPE && PeekNamedPipe(h, NULL, 0, NULL, &there, NULL) && there)) return 1;
	tlrt_typed.console = tl_win_console(0);
	if (!tlrt_typed.ask) {
		pthread_t th;
		tlrt_typed.ask = CreateEventW(NULL, FALSE, FALSE, NULL);
		if (!tlrt_typed.ask || pthread_create(&th, NULL, tlrt_typed_main, NULL) != 0) tl_oom();
		pthread_detach(th);
	}
	atomic_store(&tlrt_typed.st, 1);
	SetEvent(tlrt_typed.ask);
	return 0;
}
/* read(0, p, n), after tlrt_ready said yes. */
static int tlrt_typed_read(char *p, size_t n) {
	if (!atomic_load(&tlrt_typed.st)) return _read(0, p, (unsigned)n);
	int k = tlrt_typed.n - tlrt_typed.at;
	if (k > (int)n) k = (int)n;
	if (k > 0) memcpy(p, tlrt_typed.buf + tlrt_typed.at, (size_t)k);
	else k = tlrt_typed.n, errno = tlrt_typed.err;
	tlrt_typed.at += k;
	if (tlrt_typed.at >= tlrt_typed.n) atomic_store(&tlrt_typed.st, 0);
	return k;
}
`
