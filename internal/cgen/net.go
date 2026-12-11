package cgen

import (
	"fmt"

	"github.com/misha/tygin/internal/syntax"
)

// TCP sockets and directories. A conn or listener is a tl_file (text.go)
// whose kind is TL_CONN or TL_LISTENER, so read_line_from, write_text,
// close and the drop of a record holding one are the file's. In a
// program with tasks sockets are non-blocking, and accept, connect,
// reads and writes that would block park the task on the poller
// (tlrt_wait_fd); without tasks they block. Name resolution
// (getaddrinfo) always blocks the worker.

// netBuiltins are the built-ins compiled by netCall.
var netBuiltins = map[string]bool{
	"flush": true, "listen_tcp": true, "accept": true, "connect_tcp": true, "local_port": true,
	"read_text": true, "close_conn": true, "close_listener": true,
	"list_dir": true, "make_dir": true, "remove_dir": true,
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
			fmt.Sprintf("tl_listen_tcp(%s, %s, &h_%d)", cstr(e.Args[0], args[0]), args[1], n))
	case "connect_tcp":
		return handle("connected", "ConnectFailed", "Connected",
			fmt.Sprintf("tl_connect_tcp(%s, %s, &h_%d)", cstr(e.Args[0], args[0]), args[1], n))
	case "accept":
		return handle("accepted", "AcceptFailed", "Accepted", fmt.Sprintf("tl_accept(%s, &h_%d)", args[0], n))
	case "local_port":
		return fmt.Sprintf("tl_local_port(%s)", args[0])
	case "read_text":
		return fmt.Sprintf("({ tl_text t_%d; tl_read_text(%s, %s, &t_%d) ? %s : %s; })",
			n, args[0], args[1], n, g.variant("chunk", "Data", fmt.Sprintf("t_%d", n)), g.variant("chunk", "Closed"))
	case "close_conn", "close_listener":
		return fmt.Sprintf("tl_close_file(%s)", args[0])
	case "list_dir":
		// The names come sorted in a C array; the list is built from the
		// last one back.
		return fmt.Sprintf("({ tl_text *v_%d; int64_t k_%d; int e_%d = tl_list_dir(%s, &v_%d, &k_%d); tl_enum_%s r_%d; "+
			"if (e_%d) r_%d = %s; else { tl_enum_%s l_%d = %s; for (int64_t i_%d = k_%d; i_%d-- > 0;) l_%d = %s; free(v_%d); r_%d = %s; } r_%d; })",
			n, n, n, cstr(e.Args[0], args[0]), n, n, cid("listing"), n,
			n, n, g.variant("listing", "ListFailed", fmt.Sprintf("(int64_t)e_%d", n)),
			cid("entries"), n, g.variant("entries", "NoEntry"), n, n, n, n,
			g.variant("entries", "Entry", fmt.Sprintf("v_%d[i_%d]", n, n), fmt.Sprintf("l_%d", n)),
			n, n, g.variant("listing", "Listed", fmt.Sprintf("l_%d", n)), n)
	case "make_dir":
		return fmt.Sprintf("(mkdir(%s, 0777) == 0)", cstr(e.Args[0], args[0]))
	case "remove_dir":
		return fmt.Sprintf("(rmdir(%s) == 0)", cstr(e.Args[0], args[0]))
	}
	panic("cgen: unknown net built-in " + e.Name)
}

const netC = `
/* ---- sockets and directories (TYGIN_NET) ---- */
#include <netdb.h>
#include <netinet/in.h>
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
static int tl_resolve(const char *host, int64_t port, int passive, struct addrinfo **res) {
	char ps[8];
	snprintf(ps, sizeof ps, "%d", (int)port);
	struct addrinfo h;
	memset(&h, 0, sizeof h);
	h.ai_family = AF_UNSPEC;
	h.ai_socktype = SOCK_STREAM;
	h.ai_flags = AI_NUMERICSERV | (passive ? AI_PASSIVE : 0);
	int r = getaddrinfo(*host ? host : NULL, ps, &h, res);
	if (r == 0) return 0;
	if (r == EAI_SYSTEM) return errno ? errno : EIO;
	return r < 0 ? r : -r;
}
static int tl_listen_tcp(const char *host, int64_t port, tl_file **out) {
	struct addrinfo *res;
	int e = tl_resolve(host, port, 1, &res);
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
static int tl_connect_tcp(const char *host, int64_t port, tl_file **out) {
	struct addrinfo *res;
	int e = tl_resolve(host, port, 0, &res);
	if (e) return e;
	e = ECONNREFUSED;
	for (struct addrinfo *a = res; a; a = a->ai_next) {
		int fd = socket(a->ai_family, a->ai_socktype, a->ai_protocol);
		if (fd < 0) {
			e = errno;
			continue;
		}
		tl_sock_init(fd);
		int r = connect(fd, a->ai_addr, a->ai_addrlen);
		if (r < 0 && (errno == EINPROGRESS || errno == EINTR)) {
			/* Completes in the background: wait until writable, then ask. */
			for (;;) {
				struct pollfd p = { fd, POLLOUT, 0 };
				int k = poll(&p, 1, 0);
				if (k > 0 || (k < 0 && errno != EINTR)) break;
				TL_WAIT_FD(fd, POLLOUT);
			}
			int err = 0;
			socklen_t len = sizeof err;
			if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &len) != 0) err = errno;
			r = err ? -1 : 0;
			errno = err;
		}
		if (r == 0) {
			freeaddrinfo(res);
			*out = tl_file_new(fd, TL_CONN);
			return 0;
		}
		e = errno ? errno : ECONNREFUSED;
		close(fd);
	}
	freeaddrinfo(res);
	return e;
}
static int64_t tl_local_port(tl_file *f) {
	struct sockaddr_storage s;
	socklen_t len = sizeof s;
	if (getsockname(f->fd, (struct sockaddr *)&s, &len) != 0) return 0;
	if (s.ss_family == AF_INET) return ntohs(((struct sockaddr_in *)&s)->sin_port);
	if (s.ss_family == AF_INET6) return ntohs(((struct sockaddr_in6 *)&s)->sin6_port);
	return 0;
}
/* Up to max bytes (at least 1) of what has arrived: bytes buffered by
   read_line_from first. false once the peer has closed (or on an error). */
static bool tl_read_text(tl_file *f, int64_t max, tl_text *out) {
	if (f->start < f->end) {
		long k = f->end - f->start;
		if (k > max) k = (long)max;
		*out = tl_text_bytes(f->buf + f->start, k);
		f->start += k;
		return true;
	}
	if (f->eof) return false;
	int64_t cap = max < 65536 ? max : 65536;
	tl_text t = tl_text_new(cap);
	for (;;) {
		ssize_t r = read(f->fd, t.data, (size_t)cap);
		if (r > 0) {
			t.len = r;
			t.data[r] = 0;
			*out = t;
			return true;
		}
		if (r < 0 && errno == EINTR) continue;
		if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
			TL_WAIT_FD(f->fd, POLLIN);
			continue;
		}
		f->eof = 1;
		free(t.data);
		return false;
	}
}
static int tl_name_cmp(const void *a, const void *b) { return (int)tl_text_cmp(*(const tl_text *)a, *(const tl_text *)b); }
/* The names in directory path but . and .., sorted bytewise. */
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
			v = realloc(v, sizeof *v * (size_t)cap);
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
`
