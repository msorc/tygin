package cgen

import (
	"fmt"

	"github.com/msorc/tygin/internal/syntax"
)

// TCP and Unix domain sockets and directories. A conn or listener is a tl_file (text.go)
// whose kind is TL_CONN, TL_LISTENER or TL_UDP, so read_line_from, write_text,
// close and the drop of a record holding one are the file's. In a
// program with tasks sockets are non-blocking, and accept, connect,
// reads and writes that would block park the task on the poller
// (tlrt_wait_fd); without tasks they block. Name resolution
// (getaddrinfo) always blocks the worker. A TLS conn or listener is a
// tl_file too (tls.go); hooks under TL_TLS route its I/O to OpenSSL.

// netBuiltins are the built-ins compiled by netCall.
var netBuiltins = map[string]bool{
	"flush": true, "listen_tcp": true, "accept": true, "connect_tcp": true, "local_port": true,
	"read_text": true, "close_conn": true, "close_listener": true,
	"list_dir": true, "make_dir": true, "remove_dir": true,
	"read_text_within": true, "wait_readable": true, "write_text_within": true, "connect_tcp_within": true,
	"bind_udp": true, "send_to": true, "recv_from": true, "close_udp": true,
	"connect_tls": true, "connect_tls_ca": true, "listen_tls": true,
	"connect_unix": true, "listen_unix": true, "listen_inherited": true, "set_nodelay": true, "set_keepalive": true,
	"connect_tls_with": true, "start_tls": true, "listen_tls_with": true, "tls_alpn": true, "tls_peer_verified": true,
}

// netSupport is the C code for sockets and directories, or "" if the
// program uses none (it follows textC).
func (g *gen) netSupport() string {
	if !g.net {
		return ""
	}
	return netC
}

func (g *gen) netCall(e *syntax.CallE, args []string) string {
	g.text = true
	g.net = true
	g.counter++
	n := g.counter
	// handle builds an enum value from 'int e = call(..., &out)': the
	// failed variant with e, or the good one with the handle.
	handle := func(enum, bad, good, call string) string {
		return fmt.Sprintf("({ tl_file *h_%d; int e_%d = %s; e_%d ? %s : %s; })", n, n, call, n,
			g.variant(enum, bad, fmt.Sprintf("(int64_t)e_%d", n)), g.variant(enum, good, fmt.Sprintf("h_%d", n)))
	}
	switch e.Name {
	case "flush":
		return fmt.Sprintf("tl_flush(%s)", args[0])
	case "listen_tcp":
		return handle("listened", "ListenFailed", "Listening",
			fmt.Sprintf("tl_listen_tcp(%s, %s, &h_%d)", g.cstr(e.Args[0], args[0]), args[1], n))
	case "connect_tcp":
		return handle("connected", "ConnectFailed", "Connected",
			fmt.Sprintf("tl_connect_tcp(%s, %s, &h_%d)", g.cstr(e.Args[0], args[0]), args[1], n))
	case "connect_tcp_within":
		return handle("connected", "ConnectFailed", "Connected",
			fmt.Sprintf("tl_connect_tcp_until(%s, %s, tl_deadline(%s), &h_%d)", g.cstr(e.Args[0], args[0]), args[1], args[2], n))
	case "listen_tls":
		g.tls = true
		return fmt.Sprintf("({ tl_file *h_%d; int64_t c_%d; tl_text y_%d; int k_%d = tl_listen_tls(%s, %s, %s, %s, &h_%d, &c_%d, &y_%d); k_%d == 0 ? %s : k_%d == 1 ? %s : %s; })",
			n, n, n, n, g.cstr(e.Args[0], args[0]), args[1], g.cstr(e.Args[2], args[2]), g.cstr(e.Args[3], args[3]), n, n, n,
			n, g.variant("listened", "Listening", fmt.Sprintf("h_%d", n)),
			n, g.variant("listened", "ListenFailed", fmt.Sprintf("c_%d", n)), g.variant("listened", "CertFailed", fmt.Sprintf("y_%d", n)))
	case "connect_tls", "connect_tls_ca":
		g.tls = true
		ca := "NULL"
		if e.Name == "connect_tls_ca" {
			ca = g.cstr(e.Args[2], args[2])
		}
		return fmt.Sprintf("({ tl_file *h_%d; int64_t c_%d; tl_text y_%d; int k_%d = tl_connect_tls(%s, %s, %s, &h_%d, &c_%d, &y_%d); k_%d == 0 ? %s : k_%d == 1 ? %s : %s; })",
			n, n, n, n, g.cstr(e.Args[0], args[0]), args[1], ca, n, n, n,
			n, g.variant("connected", "Connected", fmt.Sprintf("h_%d", n)),
			n, g.variant("connected", "ConnectFailed", fmt.Sprintf("c_%d", n)), g.variant("connected", "TlsFailed", fmt.Sprintf("y_%d", n)))
	case "connect_unix":
		return handle("connected", "ConnectFailed", "Connected",
			fmt.Sprintf("tl_connect_unix(%s, &h_%d)", g.cstr(e.Args[0], args[0]), n))
	case "listen_unix":
		return handle("listened", "ListenFailed", "Listening",
			fmt.Sprintf("tl_listen_unix(%s, &h_%d)", g.cstr(e.Args[0], args[0]), n))
	case "listen_inherited":
		return handle("listened", "ListenFailed", "Listening", fmt.Sprintf("tl_listen_inherited(&h_%d)", n))
	case "set_nodelay":
		return fmt.Sprintf("tl_set_sockopt(%s, IPPROTO_TCP, TCP_NODELAY, %s)", args[0], args[1])
	case "set_keepalive":
		return fmt.Sprintf("tl_set_sockopt(%s, SOL_SOCKET, SO_KEEPALIVE, %s)", args[0], args[1])
	case "connect_tls_with":
		g.tls = true
		return fmt.Sprintf("({ tl_file *h_%d; int64_t c_%d; tl_text y_%d; int k_%d = tl_connect_tls_with(%s, %s, %s, %s, %s, %s, %s, &h_%d, &c_%d, &y_%d); k_%d == 0 ? %s : k_%d == 1 ? %s : %s; })",
			n, n, n, n, g.cstr(e.Args[0], args[0]), args[1], g.cstr(e.Args[2], args[2]), g.cstr(e.Args[3], args[3]), g.cstr(e.Args[4], args[4]),
			g.cstr(e.Args[5], args[5]), args[6], n, n, n,
			n, g.variant("connected", "Connected", fmt.Sprintf("h_%d", n)),
			n, g.variant("connected", "ConnectFailed", fmt.Sprintf("c_%d", n)), g.variant("connected", "TlsFailed", fmt.Sprintf("y_%d", n)))
	case "start_tls":
		g.tls = true
		return fmt.Sprintf("({ tl_file *h_%d; int64_t c_%d; tl_text y_%d; int k_%d = tl_start_tls(%s, %s, %s, %s, %s, %s, %s, &h_%d, &c_%d, &y_%d); k_%d == 0 ? %s : k_%d == 1 ? %s : %s; })",
			n, n, n, n, args[0], g.cstr(e.Args[1], args[1]), g.cstr(e.Args[2], args[2]), g.cstr(e.Args[3], args[3]), g.cstr(e.Args[4], args[4]),
			g.cstr(e.Args[5], args[5]), args[6], n, n, n,
			n, g.variant("connected", "Connected", fmt.Sprintf("h_%d", n)),
			n, g.variant("connected", "ConnectFailed", fmt.Sprintf("c_%d", n)), g.variant("connected", "TlsFailed", fmt.Sprintf("y_%d", n)))
	case "listen_tls_with":
		g.tls = true
		return fmt.Sprintf("({ tl_file *h_%d; int64_t c_%d; tl_text y_%d; int k_%d = tl_listen_tls_with(%s, %s, %s, %s, %s, %s, %s, &h_%d, &c_%d, &y_%d); k_%d == 0 ? %s : k_%d == 1 ? %s : %s; })",
			n, n, n, n, g.cstr(e.Args[0], args[0]), args[1], g.cstr(e.Args[2], args[2]), g.cstr(e.Args[3], args[3]), g.cstr(e.Args[4], args[4]),
			args[5], g.cstr(e.Args[6], args[6]), n, n, n,
			n, g.variant("listened", "Listening", fmt.Sprintf("h_%d", n)),
			n, g.variant("listened", "ListenFailed", fmt.Sprintf("c_%d", n)), g.variant("listened", "CertFailed", fmt.Sprintf("y_%d", n)))
	case "tls_alpn":
		g.tls = true
		return fmt.Sprintf("({ tl_text t_%d; tl_tls_alpn(%s, &t_%d) ? %s : %s; })",
			n, args[0], n, g.variant("negotiated", "Protocol", fmt.Sprintf("t_%d", n)), g.variant("negotiated", "NoProtocol"))
	case "tls_peer_verified":
		g.tls = true
		return fmt.Sprintf("tl_tls_peer_verified(%s)", args[0])
	case "accept":
		return handle("accepted", "AcceptFailed", "Accepted", fmt.Sprintf("tl_accept(%s, &h_%d)", args[0], n))
	case "local_port":
		return fmt.Sprintf("tl_local_port(%s)", args[0])
	case "read_text":
		return fmt.Sprintf("({ tl_text t_%d; tl_read_text(%s, %s, &t_%d) ? %s : %s; })",
			n, args[0], args[1], n, g.variant("chunk", "Data", fmt.Sprintf("t_%d", n)), g.variant("chunk", "Closed"))
	case "read_text_within":
		return fmt.Sprintf("({ tl_text t_%d; int r_%d = tl_read_text_within(%s, %s, %s, &t_%d); r_%d == 1 ? %s : r_%d == 0 ? %s : %s; })",
			n, n, args[0], args[1], args[2], n, n, g.variant("timed_chunk", "TimedData", fmt.Sprintf("t_%d", n)), n,
			g.variant("timed_chunk", "TimedClosed"), g.variant("timed_chunk", "TimedOut"))
	case "write_text_within":
		if isTempText(e.Args[1]) { // a temporary: freed after the write
			return fmt.Sprintf("({ tl_text w_%d = %s; bool r_%d = tl_write_within(%s, w_%d.data, w_%d.len, %s); free(w_%d.data); r_%d; })",
				n, args[1], n, args[0], n, n, args[2], n, n)
		}
		if isTextRT(e.Args[1].Info().RT) {
			return fmt.Sprintf("({ tl_text w_%d = %s; tl_write_within(%s, w_%d.data, w_%d.len, %s); })", n, args[1], args[0], n, n, args[2])
		}
		return fmt.Sprintf("({ const char *w_%d = %s; tl_write_within(%s, w_%d, (int64_t)strlen(w_%d), %s); })", n, args[1], args[0], n, n, args[2])
	case "wait_readable":
		return fmt.Sprintf("tl_wait_readable(%s, %s)", args[0], args[1])
	case "bind_udp":
		return handle("bound", "BindFailed", "Bound",
			fmt.Sprintf("tl_bind_udp(%s, %s, &h_%d)", g.cstr(e.Args[0], args[0]), args[1], n))
	case "send_to":
		host := g.cstr(e.Args[1], args[1])
		if isTempText(e.Args[3]) { // a temporary: freed after the send
			return fmt.Sprintf("({ tl_text w_%d = %s; bool r_%d = tl_send_to(%s, %s, %s, w_%d.data, w_%d.len); free(w_%d.data); r_%d; })",
				n, args[3], n, args[0], host, args[2], n, n, n, n)
		}
		if isTextRT(e.Args[3].Info().RT) {
			return fmt.Sprintf("({ tl_text w_%d = %s; tl_send_to(%s, %s, %s, w_%d.data, w_%d.len); })", n, args[3], args[0], host, args[2], n, n)
		}
		return fmt.Sprintf("({ const char *w_%d = %s; tl_send_to(%s, %s, %s, w_%d, (int64_t)strlen(w_%d)); })", n, args[3], args[0], host, args[2], n, n)
	case "recv_from":
		return fmt.Sprintf("({ tl_text t_%d, h_%d; int64_t p_%d; int e_%d = tl_recv_from(%s, %s, &t_%d, &h_%d, &p_%d); e_%d ? %s : %s; })",
			n, n, n, n, args[0], args[1], n, n, n, n,
			g.variant("datagram", "RecvFailed", fmt.Sprintf("(int64_t)e_%d", n)),
			g.variant("datagram", "Datagram", fmt.Sprintf("t_%d", n), fmt.Sprintf("h_%d", n), fmt.Sprintf("p_%d", n)))
	case "close_conn", "close_listener", "close_udp":
		return fmt.Sprintf("tl_close_file(%s)", args[0])
	case "list_dir":
		// The names come sorted in a C array; the list is built from the
		// last one back.
		return fmt.Sprintf("({ tl_text *v_%d; int64_t k_%d; int e_%d = tl_list_dir(%s, &v_%d, &k_%d); tl_enum_%s r_%d; "+
			"if (e_%d) r_%d = %s; else { tl_enum_%s l_%d = %s; for (int64_t i_%d = k_%d; i_%d-- > 0;) l_%d = %s; free(v_%d); r_%d = %s; } r_%d; })",
			n, n, n, g.cstr(e.Args[0], args[0]), n, n, cid("listing"), n,
			n, n, g.variant("listing", "ListFailed", fmt.Sprintf("(int64_t)e_%d", n)),
			cid("entries"), n, g.variant("entries", "NoEntry"), n, n, n, n,
			g.variant("entries", "Entry", fmt.Sprintf("v_%d[i_%d]", n, n), fmt.Sprintf("l_%d", n)),
			n, n, g.variant("listing", "Listed", fmt.Sprintf("l_%d", n)), n)
	case "make_dir":
		return fmt.Sprintf("(mkdir(%s, 0777) == 0)", g.cstr(e.Args[0], args[0]))
	case "remove_dir":
		return fmt.Sprintf("(rmdir(%s) == 0)", g.cstr(e.Args[0], args[0]))
	}
	panic("cgen: unknown net built-in " + e.Name)
}

const netC = `
/* ---- sockets and directories (TYGIN_NET) ---- */
#include <time.h>
#ifdef _WIN32` + winNone + `#else
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/un.h>
#include <stddef.h>
#include <dirent.h>
#include <sys/stat.h>

/* A new socket's flags: close-on-exec, non-blocking with tasks, and no
   SIGPIPE where send cannot say so. */
static void tl_sock_init(int fd) {
	fcntl(fd, F_SETFD, FD_CLOEXEC);
	if (TL_OPEN_NONBLOCK) fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | TL_OPEN_NONBLOCK);
#ifdef SO_NOSIGPIPE
	int one = 1;
	setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
#endif
}
/* The addresses of host:port. 0, an errno, or a negative resolver error
   (EAI_*). An empty host is every local address (listen) or this host. */
static int tl_resolve(const char *host, int64_t port, int passive, int socktype, struct addrinfo **res) {
	char ps[8];
	snprintf(ps, sizeof ps, "%d", (int)port);
	struct addrinfo h;
	memset(&h, 0, sizeof h);
	h.ai_family = AF_UNSPEC;
	h.ai_socktype = socktype;
	h.ai_flags = AI_NUMERICSERV | (passive ? AI_PASSIVE : 0);
	int r = getaddrinfo(*host ? host : NULL, ps, &h, res);
	if (r == 0) return 0;
	if (r == EAI_SYSTEM) return errno ? errno : EIO;
	return r < 0 ? r : -r;
}
static int tl_listen_tcp(const char *host, int64_t port, tl_file **out) {
	struct addrinfo *res;
	int e = tl_resolve(host, port, 1, SOCK_STREAM, &res);
	if (e) return e;
	e = EADDRNOTAVAIL;
	for (struct addrinfo *a = res; a; a = a->ai_next) {
		int fd = socket(a->ai_family, a->ai_socktype, a->ai_protocol);
		if (fd < 0) {
			e = errno;
			continue;
		}
		int one = 1;
		setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
		if (bind(fd, a->ai_addr, a->ai_addrlen) == 0 && listen(fd, 128) == 0) {
			tl_sock_init(fd);
			freeaddrinfo(res);
			*out = tl_file_new(fd, TL_LISTENER);
			return 0;
		}
		e = errno;
		close(fd);
	}
	freeaddrinfo(res);
	return e;
}
static int tl_accept(tl_file *l, tl_file **out) {
	for (;;) {
		int fd = accept(l->fd, NULL, NULL);
		if (fd >= 0) {
			tl_sock_init(fd);
			*out = tl_file_new(fd, TL_CONN);
#ifdef TL_TLS
			/* The handshake runs at the conn's first read or write. */
			if (l->sslctx && tl_tls_accepted(*out, l->sslctx) != 0) {
				tl_close_file(*out);
				return ENOMEM;
			}
#endif
			return 0;
		}
		if (errno == EINTR || errno == ECONNABORTED) continue;
		if (errno == EAGAIN || errno == EWOULDBLOCK) {
			TL_WAIT_FD(l->fd, POLLIN);
			continue;
		}
		return errno ? errno : EIO;
	}
}
/* Connects fd (made by tl_sock_init) to a: 0 or an errno. A connect
   that completes in the background is waited for until at (TL_MONO_NS,
   ns; INT64_MAX: no limit), then ETIMEDOUT. */
static int tl_connect_fd(int fd, const struct sockaddr *a, socklen_t alen, int64_t at) {
	int r = connect(fd, a, alen);
	if (r == 0) return 0;
	if (errno != EINPROGRESS && errno != EINTR) return errno ? errno : ECONNREFUSED;
	/* Completes in the background: wait until writable, then ask. */
	for (;;) {
		struct pollfd p = { fd, POLLOUT, 0 };
		int k = poll(&p, 1, 0);
		if (k > 0 || (k < 0 && errno != EINTR)) break;
		if (at == INT64_MAX) TL_WAIT_FD(fd, POLLOUT);
		else if (TL_WAIT_FD_UNTIL(fd, POLLOUT, at)) return ETIMEDOUT;
	}
	int err = 0;
	socklen_t len = sizeof err;
	if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &len) != 0) err = errno;
	return err;
}
/* connect_tcp, with a deadline (INT64_MAX: none). With one the socket
   is non-blocking even without tasks, so the wait can end (TLS conns
   are non-blocking anyway). Name resolution is not bounded. */
static int tl_connect_tcp_until(const char *host, int64_t port, int64_t at, tl_file **out) {
	struct addrinfo *res;
	int e = tl_resolve(host, port, 0, SOCK_STREAM, &res);
	if (e) return e;
	e = ECONNREFUSED;
	for (struct addrinfo *a = res; a; a = a->ai_next) {
		int fd = socket(a->ai_family, a->ai_socktype, a->ai_protocol);
		if (fd < 0) {
			e = errno;
			continue;
		}
		tl_sock_init(fd);
		if (at != INT64_MAX) fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
		e = tl_connect_fd(fd, a->ai_addr, a->ai_addrlen, at);
		if (e == 0) {
			freeaddrinfo(res);
			*out = tl_file_new(fd, TL_CONN);
			return 0;
		}
		close(fd);
		if (e == ETIMEDOUT && at != INT64_MAX && TL_MONO_NS() >= at) break;
	}
	freeaddrinfo(res);
	return e;
}
static int tl_connect_tcp(const char *host, int64_t port, tl_file **out) { return tl_connect_tcp_until(host, port, INT64_MAX, out); }
/* The address of the Unix socket path: 0, or an errno. */
static int tl_unix_addr(const char *path, struct sockaddr_un *a, socklen_t *len) {
	size_t n = strlen(path);
	if (n == 0) return ENOENT;
	if (n >= sizeof a->sun_path) return ENAMETOOLONG;
	memset(a, 0, sizeof *a);
	a->sun_family = AF_UNIX;
	memcpy(a->sun_path, path, n);
	*len = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + n + 1);
	return 0;
}
/* connect_unix(path): a stream conn to the Unix socket at path. A
   connect that finds the backlog full (EAGAIN on a non-blocking Unix
   socket) waits blocking, holding the worker. */
static int tl_connect_unix(const char *path, tl_file **out) {
	struct sockaddr_un a;
	socklen_t len;
	int e = tl_unix_addr(path, &a, &len);
	if (e) return e;
	int fd = socket(AF_UNIX, SOCK_STREAM, 0);
	if (fd < 0) return errno ? errno : EIO;
	tl_sock_init(fd);
	e = tl_connect_fd(fd, (struct sockaddr *)&a, len, INT64_MAX);
	if (e == EAGAIN || e == EWOULDBLOCK) {
		int fl = fcntl(fd, F_GETFL);
		fcntl(fd, F_SETFL, fl & ~O_NONBLOCK);
		e = connect(fd, (struct sockaddr *)&a, len) == 0 ? 0 : errno ? errno : ECONNREFUSED;
		fcntl(fd, F_SETFL, fl);
	}
	if (e) {
		close(fd);
		return e;
	}
	*out = tl_file_new(fd, TL_CONN);
	return 0;
}
/* Whether path is a socket file nobody listens on (a server that ended
   without removing it): a connect to it is refused. */
static bool tl_unix_stale(const struct sockaddr_un *a, socklen_t len) {
	struct stat st;
	if (lstat(a->sun_path, &st) != 0 || !S_ISSOCK(st.st_mode)) return false;
	int fd = socket(AF_UNIX, SOCK_STREAM, 0);
	if (fd < 0) return false;
	fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
	bool stale = connect(fd, (const struct sockaddr *)a, len) != 0 && errno == ECONNREFUSED;
	close(fd);
	return stale;
}
/* listen_unix(path): binds and listens at path. A stale socket file
   there is replaced; a live one (a connect is accepted) or a file of
   another kind gives EADDRINUSE. close_listener leaves the file. */
static int tl_listen_unix(const char *path, tl_file **out) {
	struct sockaddr_un a;
	socklen_t len;
	int e = tl_unix_addr(path, &a, &len);
	if (e) return e;
	int fd = socket(AF_UNIX, SOCK_STREAM, 0);
	if (fd < 0) return errno ? errno : EIO;
	int r = bind(fd, (struct sockaddr *)&a, len);
	if (r != 0 && errno == EADDRINUSE && tl_unix_stale(&a, len) && unlink(path) == 0) r = bind(fd, (struct sockaddr *)&a, len);
	if (r == 0 && listen(fd, 128) == 0) {
		tl_sock_init(fd);
		*out = tl_file_new(fd, TL_LISTENER);
		return 0;
	}
	e = errno ? errno : EIO;
	close(fd);
	return e;
}
/* The number in the variable name, or -1. */
static long tl_env_num(const char *name) {
	const char *s = getenv(name);
	if (!s || *s < '0' || *s > '9') return -1;
	char *end;
	errno = 0;
	long n = strtol(s, &end, 10);
	return *end || errno ? -1 : n;
}
/* listen_inherited(): the protocol of sd_listen_fds(3). Who started the
   program passed LISTEN_FDS sockets, from descriptor 3 on, if LISTEN_PID
   is this process. Each call takes the next one, so no socket has two
   owners; ENOENT once there is none. The variables stay: a child has
   another pid, so it does not take them for its own. */
static int tl_listen_inherited(tl_file **out) {
	static int64_t taken;
	if (tl_env_num("LISTEN_PID") != (long)getpid()) return ENOENT;
	long n = tl_env_num("LISTEN_FDS");
	if (n < 1 || n > 1 << 20) return ENOENT;
	int64_t i = __atomic_fetch_add(&taken, 1, __ATOMIC_RELAXED);
	if (i >= n) return ENOENT;
	/* Also those that nobody asks for are not for children. */
	for (long k = i; k < n; k++) fcntl(3 + (int)k, F_SETFD, FD_CLOEXEC);
	int fd = 3 + (int)i, v = 0;
	socklen_t len = sizeof v;
	if (getsockopt(fd, SOL_SOCKET, SO_TYPE, &v, &len) != 0) return errno ? errno : ENOTSOCK;
	if (v != SOCK_STREAM) return EPROTOTYPE;
	len = sizeof v;
	if (getsockopt(fd, SOL_SOCKET, SO_ACCEPTCONN, &v, &len) != 0) return errno ? errno : EINVAL;
	if (!v) return EINVAL; /* a connection, as with Accept=yes */
	tl_sock_init(fd);
	*out = tl_file_new(fd, TL_LISTENER);
	return 0;
}
/* set_nodelay, set_keepalive: true if the socket took the option. */
static bool tl_set_sockopt(tl_file *f, int level, int opt, bool on) {
	int v = on ? 1 : 0;
	return setsockopt(f->fd, level, opt, &v, sizeof v) == 0;
}
static int64_t tl_local_port(tl_file *f) {
	struct sockaddr_storage s;
	socklen_t len = sizeof s;
	if (getsockname(f->fd, (struct sockaddr *)&s, &len) != 0) return 0;
	if (s.ss_family == AF_INET) return ntohs(((struct sockaddr_in *)&s)->sin_port);
	if (s.ss_family == AF_INET6) return ntohs(((struct sockaddr_in6 *)&s)->sin6_port);
	return 0;
}
#endif
/* Up to max bytes (at least 1) of what has arrived: bytes buffered by
   read_line_from first. 1 with out set; 0 once the peer has closed (or
   on an error); 2 if the deadline at (TL_MONO_NS, ns; INT64_MAX: none)
   passed first. A read with a deadline polls before it reads, so it
   cannot block even where the socket is blocking. */
static int tl_read_text_until(tl_file *f, int64_t max, int64_t at, tl_text *out) {
	if (f->start < f->end) {
		int64_t k = f->end - f->start;
		if (k > max) k = max;
		*out = tl_text_bytes(f->buf + f->start, k);
		f->start += (long)k;
		return 1;
	}
	if (f->eof) return 0;
	tl_file_reading(f);
	int64_t cap = max < 65536 ? max : 65536;
	tl_text t = tl_text_new(cap);
#ifdef TL_TLS
	if (f->ssl) {
		long r = tl_tls_read(f, t.data, (long)cap, at);
		if (r > 0) {
			t.len = r;
			t.data[r] = 0;
			*out = t;
			return 1;
		}
		free(t.data);
		if (r == -2) return 2;
		f->eof = 1;
		return 0;
	}
#endif
	for (;;) {
		if (at != INT64_MAX) {
			struct pollfd p = { f->fd, POLLIN, 0 };
			if (poll(&p, 1, 0) == 0) {
				if (TL_WAIT_FD_UNTIL(f->fd, POLLIN, at)) {
					free(t.data);
					return 2;
				}
				continue;
			}
		}
		ssize_t r = read(f->fd, t.data, (size_t)cap);
		if (r > 0) {
			t.len = r;
			t.data[r] = 0;
			*out = t;
			return 1;
		}
		if (r < 0 && errno == EINTR) continue;
		if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
			if (at == INT64_MAX) TL_WAIT_FD(f->fd, POLLIN);
			else if (TL_WAIT_FD_UNTIL(f->fd, POLLIN, at)) {
				free(t.data);
				return 2;
			}
			continue;
		}
		if (r < 0) f->rerr = errno ? errno : EIO;
		f->eof = 1;
		free(t.data);
		return 0;
	}
}
static bool tl_read_text(tl_file *f, int64_t max, tl_text *out) { return tl_read_text_until(f, max, INT64_MAX, out) == 1; }
/* The deadline ms from now. */
static int64_t tl_deadline(int64_t ms) {
	if (ms > ((int64_t)1 << 40)) ms = (int64_t)1 << 40;
	return TL_MONO_NS() + ms * 1000000;
}
static int tl_read_text_within(tl_file *f, int64_t max, int64_t ms, tl_text *out) {
	return tl_read_text_until(f, max, tl_deadline(ms), out);
}
/* write_text with ms milliseconds for all of it. One that ran out of time
   (or failed) may have sent a part, so nothing more goes out on f. */
static bool tl_write_within(tl_file *f, const void *p, int64_t n, int64_t ms) {
	f->wat = tl_deadline(ms);
	if (!tl_write_bytes(f, p, n)) f->werr = 1;
	f->wat = 0;
	return !f->werr;
}
/* Whether f can be read (or accepted from) without waiting: bytes
   buffered, an arrived byte or datagram or connection, end of stream or
   an error. false after ms milliseconds. */
static bool tl_wait_readable(tl_file *f, int64_t ms) {
	if (f->start < f->end || f->eof) return true;
	int64_t at = tl_deadline(ms);
#ifdef TL_TLS
	if (f->ssl) return tl_tls_readable(f, at);
#endif
	for (;;) {
		struct pollfd p = { f->fd, POLLIN, 0 };
		if (poll(&p, 1, 0) != 0) return true;
		if (TL_WAIT_FD_UNTIL(f->fd, POLLIN, at)) return false;
	}
}
#ifndef _WIN32
/* A UDP socket bound to host:port (port 0: any free one). */
static int tl_bind_udp(const char *host, int64_t port, tl_file **out) {
	struct addrinfo *res;
	int e = tl_resolve(host, port, 1, SOCK_DGRAM, &res);
	if (e) return e;
	e = EADDRNOTAVAIL;
	for (struct addrinfo *a = res; a; a = a->ai_next) {
		int fd = socket(a->ai_family, a->ai_socktype, a->ai_protocol);
		if (fd < 0) {
			e = errno;
			continue;
		}
		if (bind(fd, a->ai_addr, a->ai_addrlen) == 0) {
			tl_sock_init(fd);
			freeaddrinfo(res);
			*out = tl_file_new(fd, TL_UDP);
			return 0;
		}
		e = errno;
		close(fd);
	}
	freeaddrinfo(res);
	return e;
}
/* One datagram of n bytes to host:port: true if it was sent (to the
   first address of host that takes it). */
static bool tl_send_to(tl_file *f, const char *host, int64_t port, const void *p, int64_t n) {
	struct addrinfo *res;
	if (tl_resolve(host, port, 0, SOCK_DGRAM, &res) != 0) return false;
	bool ok = false;
	for (struct addrinfo *a = res; a && !ok; a = a->ai_next) {
		for (;;) {
			ssize_t r = sendto(f->fd, p, (size_t)n, MSG_NOSIGNAL, a->ai_addr, a->ai_addrlen);
			if (r >= 0) {
				ok = r == n;
				break;
			}
			if (errno == EINTR) continue;
			if (errno == EAGAIN || errno == EWOULDBLOCK) {
				TL_WAIT_FD(f->fd, POLLOUT);
				continue;
			}
			break;
		}
	}
	freeaddrinfo(res);
	return ok;
}
/* The next datagram, at most max bytes of it (the rest is dropped), and
   the sender's numeric address and port. 0, or an errno. */
static int tl_recv_from(tl_file *f, int64_t max, tl_text *out, tl_text *host, int64_t *port) {
	int64_t cap = max < 65535 ? max : 65535;
	tl_text t = tl_text_new(cap);
	struct sockaddr_storage s;
	for (;;) {
		socklen_t sl = sizeof s;
		ssize_t r = recvfrom(f->fd, t.data, (size_t)cap, 0, (struct sockaddr *)&s, &sl);
		if (r >= 0) {
			t.len = r;
			t.data[r] = 0;
			char h[NI_MAXHOST], sv[NI_MAXSERV];
			if (getnameinfo((struct sockaddr *)&s, sl, h, sizeof h, sv, sizeof sv, NI_NUMERICHOST | NI_NUMERICSERV) != 0) h[0] = sv[0] = 0;
			*out = t;
			*host = tl_text_of(h);
			*port = atoi(sv);
			return 0;
		}
		if (errno == EINTR) continue;
		if (errno == EAGAIN || errno == EWOULDBLOCK) {
			TL_WAIT_FD(f->fd, POLLIN);
			continue;
		}
		int e = errno ? errno : EIO;
		free(t.data);
		return e;
	}
}
#endif
static int tl_name_cmp(const void *a, const void *b) { return (int)tl_text_cmp(*(const tl_text *)a, *(const tl_text *)b); }
/* The names in directory path but . and .., sorted bytewise. */
#ifdef _WIN32` + winList + `#else
static int tl_list_dir(const char *path, tl_text **out, int64_t *n) {
	DIR *d = opendir(path);
	if (!d) return errno ? errno : EIO;
	tl_text *v = NULL;
	int64_t k = 0, cap = 0;
	struct dirent *e;
	while ((e = readdir(d)) != NULL) {
		if (strcmp(e->d_name, ".") == 0 || strcmp(e->d_name, "..") == 0) continue;
		if (k == cap) {
			cap = cap ? 2 * cap : 16;
			v = realloc(v, tl_bytes(sizeof *v, cap));
			if (!v) tl_oom();
		}
		v[k++] = tl_text_of(e->d_name);
	}
	closedir(d);
	if (k) qsort(v, (size_t)k, sizeof *v, tl_name_cmp);
	*out = v;
	*n = k;
	return 0;
}
#endif
`
