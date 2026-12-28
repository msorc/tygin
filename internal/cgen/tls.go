package cgen

// TLS on sockets through the system's OpenSSL (libssl, libcrypto). A
// TLS conn is a tl_file of kind TL_CONN whose ssl field holds its SSL,
// so read_text, read_text_within, read_line_from, write_text(_within),
// wait_readable and close_conn work on it unchanged: hooks in textC and
// netC (under TL_TLS, defined only in programs that use TLS) send its
// I/O here. A TLS listener carries its SSL_CTX in sslctx, and accept
// gives each conn an SSL in accept state: the handshake runs at the
// conn's first read or write, in the task that serves it, so a slow
// client cannot hold up the accept loop. connect_tls handshakes before
// it returns and verifies the server's certificate (the system's trust
// store, or the CA file of connect_tls_ca) and its host name.
//
// The socket of a TLS conn is always non-blocking: an OpenSSL call that
// wants the socket readable or writable (SSL_ERROR_WANT_READ/WRITE)
// waits with TL_WAIT_FD, which parks the task on the poller with tasks
// and is poll(2) without them. OpenSSL's error queue is per thread and
// a task may move between workers while it waits, so every call clears
// the queue first and reads it before the task can park again. The
// SSL objects belong to one conn (linear: one task at a time) and the
// SSL_CTXs are shared, which OpenSSL 1.1 and later allow.
//
// The BIO is our own: OpenSSL's socket BIO writes with write(2), which
// raises SIGPIPE when the peer is gone, and Tygin programs keep the
// default SIGPIPE action for stdout. Ours sends with MSG_NOSIGNAL.
//
// connect_tls_with adds a CA file, a client certificate, ALPN and a
// deadline for connect and handshake; start_tls does the same on a TCP
// conn that is there already (protocols that begin in plain text and
// agree on TLS: PostgreSQL, SMTP); listen_tls_with asks for (or
// requires) client certificates and picks an ALPN protocol from its own
// list, kept in the SSL_CTX's ex_data. tls_alpn and tls_peer_verified
// first complete an accepted conn's handshake.
//
// The marker TYGIN_TLS tells the CLI to link with -lssl -lcrypto.

// tlsSupport is the C code for TLS, or "" if the program uses none (it
// follows netC).
func (g *gen) tlsSupport() string {
	if !g.tls {
		return ""
	}
	return "\n#ifndef _WIN32" + tlsC + "#endif\n"
}

const tlsC = `
/* ---- TLS through the system's OpenSSL (TYGIN_TLS) ---- */
#include <openssl/ssl.h>
#include <openssl/err.h>
#include <openssl/x509v3.h>
#include <arpa/inet.h>

static int tl_bio_fd(BIO *b) { return (int)(intptr_t)BIO_get_data(b); }
static int tl_bio_write(BIO *b, const char *p, int n) {
	BIO_clear_retry_flags(b);
	ssize_t r = send(tl_bio_fd(b), p, (size_t)n, MSG_NOSIGNAL);
	if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR)) BIO_set_retry_write(b);
	return (int)r;
}
static int tl_bio_read(BIO *b, char *p, int n) {
	BIO_clear_retry_flags(b);
	ssize_t r = recv(tl_bio_fd(b), p, (size_t)n, 0);
	if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR)) BIO_set_retry_read(b);
	return (int)r;
}
static int tl_bio_puts(BIO *b, const char *s) { return tl_bio_write(b, s, (int)strlen(s)); }
static long tl_bio_ctrl(BIO *b, int cmd, long num, void *ptr) {
	(void)b, (void)num, (void)ptr;
	return cmd == BIO_CTRL_FLUSH;
}
static int tl_bio_create(BIO *b) {
	BIO_set_init(b, 1);
	return 1;
}
static int tl_bio_destroy(BIO *b) { return b != NULL; } /* the fd is the tl_file's */
/* The BIO method, made once (a race makes two; the loser is freed). */
static BIO_METHOD *tl_bio_methods;
static BIO_METHOD *tl_bio_method(void) {
	BIO_METHOD *m = __atomic_load_n(&tl_bio_methods, __ATOMIC_ACQUIRE);
	if (m) return m;
	m = BIO_meth_new(BIO_get_new_index() | BIO_TYPE_SOURCE_SINK, "tygin socket");
	if (!m) return NULL;
	BIO_meth_set_write(m, tl_bio_write);
	BIO_meth_set_read(m, tl_bio_read);
	BIO_meth_set_puts(m, tl_bio_puts);
	BIO_meth_set_ctrl(m, tl_bio_ctrl);
	BIO_meth_set_create(m, tl_bio_create);
	BIO_meth_set_destroy(m, tl_bio_destroy);
	BIO_METHOD *had = NULL;
	if (!__atomic_compare_exchange_n(&tl_bio_methods, &had, m, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
		BIO_meth_free(m);
		m = had;
	}
	return m;
}

/* Why a TLS step failed, as an owned text: what (a printf format with
   one %s, arg) and the certificate check's verdict, else OpenSSL's
   last error, else errno. Clears the error queue. */
static tl_text tl_tls_why(SSL *s, const char *what, const char *arg) {
	char head[256], b[512];
	int en = errno;
	snprintf(head, sizeof head, what, arg);
	long v = s ? SSL_get_verify_result(s) : X509_V_OK;
	/* The queue's first error says most; a system error (a file that
	   cannot be opened) is said by its errno. */
	unsigned long e, first = 0;
	int sys = 0;
	while ((e = ERR_get_error()) != 0) {
		if (ERR_GET_LIB(e) == ERR_LIB_SYS) {
			if (!sys) sys = ERR_GET_REASON(e);
		} else if (!first) {
			first = e;
		}
	}
	if (v != X509_V_OK) {
		snprintf(b, sizeof b, "%s: certificate verify failed: %s", head, X509_verify_cert_error_string(v));
	} else if (sys) {
		snprintf(b, sizeof b, "%s: %s", head, strerror(sys));
	} else if (first) {
		const char *r = ERR_reason_error_string(first);
		char eb[256];
		if (!r) {
			ERR_error_string_n(first, eb, sizeof eb);
			r = eb;
		}
		snprintf(b, sizeof b, "%s: %s", head, r);
	} else {
		snprintf(b, sizeof b, "%s: %s", head, en ? strerror(en) : "the connection was closed");
	}
	ERR_clear_error();
	return tl_text_of(b);
}

/* A new SSL for conn fd (made non-blocking) with our BIO, or NULL. */
static SSL *tl_tls_new(SSL_CTX *c, int fd) {
	fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
	BIO_METHOD *m = tl_bio_method();
	if (!m) return NULL;
	SSL *s = SSL_new(c);
	if (!s) return NULL;
	BIO *b = BIO_new(m);
	if (!b) {
		SSL_free(s);
		return NULL;
	}
	BIO_set_data(b, (void *)(intptr_t)fd);
	SSL_set_bio(s, b, b);
	return s;
}

/* Waits for what the last call on f's SSL wants (e from SSL_get_error):
   0 to call again, 1 if the call failed for good, 2 once the deadline
   at (TL_MONO_NS; INT64_MAX: none) has passed. */
static int tl_tls_wait(tl_file *f, int e, int64_t at) {
	short ev = e == SSL_ERROR_WANT_READ ? POLLIN : e == SSL_ERROR_WANT_WRITE ? POLLOUT : 0;
	if (!ev) return 1;
	if (at == INT64_MAX) {
		TL_WAIT_FD(f->fd, ev);
		return 0;
	}
	return TL_WAIT_FD_UNTIL(f->fd, ev, at) ? 2 : 0;
}

/* A client context: peers must show a certificate that chains to the
   CA file ca, or to the system's trust store when ca is NULL. */
static SSL_CTX *tl_tls_client_ctx(const char *ca, tl_text *why) {
	ERR_clear_error();
	SSL_CTX *c = SSL_CTX_new(TLS_client_method());
	if (!c) {
		*why = tl_tls_why(NULL, "cannot set up TLS%s", "");
		return NULL;
	}
	SSL_CTX_set_min_proto_version(c, TLS1_2_VERSION);
	SSL_CTX_set_verify(c, SSL_VERIFY_PEER, NULL);
	SSL_CTX_set_session_cache_mode(c, SSL_SESS_CACHE_OFF);
	if (ca ? SSL_CTX_load_verify_locations(c, ca, NULL) != 1 : SSL_CTX_set_default_verify_paths(c) != 1) {
		*why = ca ? tl_tls_why(NULL, "cannot load the CA certificates from %s", ca)
			: tl_tls_why(NULL, "cannot load the system's CA certificates%s", "");
		SSL_CTX_free(c);
		return NULL;
	}
	return c;
}
/* The shared context of connect_tls, made on first use. */
static SSL_CTX *tl_tls_system;
static SSL_CTX *tl_tls_system_ctx(tl_text *why) {
	SSL_CTX *c = __atomic_load_n(&tl_tls_system, __ATOMIC_ACQUIRE);
	if (c) return c;
	if (!(c = tl_tls_client_ctx(NULL, why))) return NULL;
	SSL_CTX *had = NULL;
	if (!__atomic_compare_exchange_n(&tl_tls_system, &had, c, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
		SSL_CTX_free(c);
		c = had;
	}
	return c;
}

/* An ALPN protocol list in wire form (each name prefixed by its
   length) from a comma-separated one ("h2,http/1.1"). NULL with *n 0
   for "", NULL with *n -1 for a bad list (an empty name, or one over
   255 bytes). The caller frees it. */
static unsigned char *tl_alpn_wire(const char *list, int *n) {
	size_t k = strlen(list);
	*n = 0;
	if (k == 0) return NULL;
	unsigned char *w = malloc(k + 1);
	if (!w) tl_oom();
	size_t at = 0;
	const char *p = list;
	for (;;) {
		const char *c = strchr(p, ',');
		size_t m = c ? (size_t)(c - p) : strlen(p);
		if (m == 0 || m > 255) {
			free(w);
			*n = -1;
			return NULL;
		}
		w[at++] = (unsigned char)m;
		memcpy(w + at, p, m);
		at += m;
		if (!c) break;
		p = c + 1;
	}
	*n = (int)at;
	return w;
}

static tl_text tl_alpn_bad(const char *alpn) {
	char b[512];
	snprintf(b, sizeof b, "bad ALPN protocol list '%.300s': names are 1 to 255 bytes, separated by commas", alpn);
	return tl_text_of(b);
}

/* The client's handshake on the TCP conn f, which it closes on failure:
   0, 1 with ETIMEDOUT in *code once the deadline at has passed, or 2
   with the reason in *why. c is the context (freed here if own); alpn
   (alpnlen bytes, wire form) is offered if any. SNI names host, and the
   certificate must be valid for it (for an IP address: name that
   address). */
static int tl_tls_client(tl_file *f, const char *host, SSL_CTX *c, int own, const unsigned char *alpn, int alpnlen, int64_t at,
		int64_t *code, tl_text *why) {
	ERR_clear_error();
	SSL *s = tl_tls_new(c, f->fd);
	if (own) SSL_CTX_free(c); /* s holds its own reference */
	if (!s || (alpnlen > 0 && SSL_set_alpn_protos(s, alpn, (unsigned)alpnlen) != 0)) {
		*why = tl_tls_why(NULL, "cannot set up TLS%s", "");
		if (s) SSL_free(s);
		tl_close_file(f);
		return 2;
	}
	const char *name = *host ? host : "localhost"; /* "" is this host; never skip the check */
	unsigned char ip[16];
	int named;
	if (inet_pton(AF_INET, name, ip) == 1 || inet_pton(AF_INET6, name, ip) == 1) {
		named = X509_VERIFY_PARAM_set1_ip_asc(SSL_get0_param(s), name);
	} else {
		SSL_set_tlsext_host_name(s, name);
		named = SSL_set1_host(s, name);
	}
	if (named != 1) { /* never go on without the check */
		*why = tl_tls_why(NULL, "cannot check a certificate for the host name %s", name);
		SSL_free(s);
		tl_close_file(f);
		return 2;
	}
	for (;;) {
		ERR_clear_error();
		errno = 0;
		int r = SSL_connect(s);
		if (r == 1) break;
		int k = tl_tls_wait(f, SSL_get_error(s, r), at);
		if (k == 2) {
			ERR_clear_error();
			SSL_free(s);
			tl_close_file(f);
			*code = ETIMEDOUT;
			return 1;
		}
		if (k) {
			*why = tl_tls_why(s, "TLS handshake with %s failed", name);
			SSL_free(s);
			tl_close_file(f);
			return 2;
		}
	}
	f->ssl = s;
	return 0;
}
/* The client side of connect_tls, connect_tls_ca and connect_tls_with:
   0 with *out set, 1 with an errno in *code (of the TCP connect, or
   ETIMEDOUT once the deadline at has passed, handshake included), 2
   with the reason of a TLS failure in *why. The rest is as for
   tl_tls_client. */
static int tl_tls_dial(const char *host, int64_t port, SSL_CTX *c, int own, const unsigned char *alpn, int alpnlen, int64_t at,
		tl_file **out, int64_t *code, tl_text *why) {
	int e = tl_connect_tcp_until(host, port, at, out);
	if (e) {
		if (own) SSL_CTX_free(c);
		*code = e;
		return 1;
	}
	return tl_tls_client(*out, host, c, own, alpn, alpnlen, at, code, why);
}
/* connect_tls(host, port) (ca NULL) and connect_tls_ca. */
static int tl_connect_tls(const char *host, int64_t port, const char *ca, tl_file **out, int64_t *code, tl_text *why) {
	SSL_CTX *c = ca ? tl_tls_client_ctx(ca, why) : tl_tls_system_ctx(why);
	if (!c) return 2;
	return tl_tls_dial(host, port, c, ca != NULL, NULL, 0, INT64_MAX, out, code, why);
}
/* A client context for the options of connect_tls_with and start_tls,
   with the ALPN list in *w (the caller frees it) and *alpnlen; NULL
   with the reason in *why. *own: the caller frees the context. */
static SSL_CTX *tl_tls_client_opts(const char *ca, const char *cert, const char *key, const char *alpn,
		int *own, unsigned char **w, int *alpnlen, tl_text *why) {
	*w = NULL;
	if (!*cert != !*key) {
		*why = tl_text_of("a client certificate needs both its file and its key file");
		return NULL;
	}
	*w = tl_alpn_wire(alpn, alpnlen);
	if (*alpnlen < 0) {
		*why = tl_alpn_bad(alpn);
		return NULL;
	}
	*own = *ca || *cert;
	SSL_CTX *c = *own ? tl_tls_client_ctx(*ca ? ca : NULL, why) : tl_tls_system_ctx(why);
	if (c && *cert) {
		const char *bad = NULL, *arg = NULL;
		if (SSL_CTX_use_certificate_chain_file(c, cert) != 1) bad = "cannot load the client certificate chain from %s", arg = cert;
		else if (SSL_CTX_use_PrivateKey_file(c, key, SSL_FILETYPE_PEM) != 1) bad = "cannot load the client's private key from %s", arg = key;
		else if (SSL_CTX_check_private_key(c) != 1) bad = "the key in %s does not match the client certificate", arg = key;
		if (bad) {
			*why = tl_tls_why(NULL, bad, arg);
			SSL_CTX_free(c);
			c = NULL;
		}
	}
	return c;
}
/* connect_tls_with(host, port, ca, cert, key, alpn, ms): ca "" is the
   system's trust store; cert and key "" send no client certificate
   (both or neither); alpn is offered when not ""; ms > 0 bounds the
   connect and the handshake. */
static int tl_connect_tls_with(const char *host, int64_t port, const char *ca, const char *cert, const char *key, const char *alpn,
		int64_t ms, tl_file **out, int64_t *code, tl_text *why) {
	int own, alpnlen, r = 2;
	unsigned char *w;
	SSL_CTX *c = tl_tls_client_opts(ca, cert, key, alpn, &own, &w, &alpnlen, why);
	if (c) r = tl_tls_dial(host, port, c, own, w, alpnlen, ms > 0 ? tl_deadline(ms) : INT64_MAX, out, code, why);
	free(w);
	return r;
}
/* start_tls(c, host, ca, cert, key, alpn, ms): the handshake on the conn
   f, which becomes *out or is closed. What f has written goes out
   first. Bytes that were read ahead are refused: they came in plain
   text, and whoever put them there would pass for the server. */
static int tl_start_tls(tl_file *f, const char *host, const char *ca, const char *cert, const char *key, const char *alpn,
		int64_t ms, tl_file **out, int64_t *code, tl_text *why) {
	int own, alpnlen, r = 2;
	unsigned char *w = NULL;
	SSL_CTX *c = NULL;
	*out = f;
	if (f->ssl) *why = tl_text_of("the connection has TLS already");
	else if (f->start < f->end) *why = tl_text_of("bytes in plain text arrived before the TLS handshake");
	else if (!tl_flush(f)) *why = tl_text_of("the connection was closed before the TLS handshake");
	else c = tl_tls_client_opts(ca, cert, key, alpn, &own, &w, &alpnlen, why);
	if (c) r = tl_tls_client(f, host, c, own, w, alpnlen, ms > 0 ? tl_deadline(ms) : INT64_MAX, code, why);
	else tl_close_file(f);
	free(w);
	return r;
}

/* A server's ALPN list (wire form) lives in its SSL_CTX's ex_data and
   is freed with the context, which outlives the listener while
   accepted conns hold it. */
typedef struct tl_alpn_list { unsigned len; unsigned char data[]; } tl_alpn_list;
static void tl_alpn_free(void *parent, void *ptr, CRYPTO_EX_DATA *ad, int idx, long argl, void *argp) {
	(void)parent, (void)ad, (void)idx, (void)argl, (void)argp;
	free(ptr);
}
static int tl_alpn_index = -1;
static int tl_alpn_ex_index(void) {
	int i = __atomic_load_n(&tl_alpn_index, __ATOMIC_ACQUIRE);
	if (i >= 0) return i;
	i = SSL_CTX_get_ex_new_index(0, NULL, NULL, NULL, tl_alpn_free);
	int had = -1;
	if (i >= 0 && !__atomic_compare_exchange_n(&tl_alpn_index, &had, i, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) i = had;
	return i;
}
/* Picks the first of the server's protocols that the client offers;
   with none in common the handshake goes on without ALPN. */
static int tl_alpn_select(SSL *s, const unsigned char **out, unsigned char *outlen, const unsigned char *in, unsigned inlen, void *arg) {
	(void)s;
	tl_alpn_list *w = arg;
	unsigned char *o = NULL;
	if (SSL_select_next_proto(&o, outlen, w->data, w->len, in, inlen) != OPENSSL_NPN_NEGOTIATED) return SSL_TLSEXT_ERR_NOACK;
	*out = o;
	return SSL_TLSEXT_ERR_OK;
}

/* listen_tls_with(host, port, cert, key, client_ca, require, alpn): 0
   with *out set, 1 with the errno of the listen in *code, 2 with the
   reason the certificate chain (PEM, leaf first), the key, the client
   CA file or the ALPN list would not do in *why. client_ca "" asks for
   no client certificate; otherwise the server asks for one, verifies
   it against client_ca and, if require, fails the handshake without
   one. alpn: the server's protocols, preferred first. */
static int tl_listen_tls_with(const char *host, int64_t port, const char *cert, const char *key, const char *client_ca, bool require,
		const char *alpn, tl_file **out, int64_t *code, tl_text *why) {
	if (require && !*client_ca) {
		*why = tl_text_of("a client certificate can be required only with a CA file to verify it (client_ca is empty)");
		return 2;
	}
	int alpnlen;
	unsigned char *w = tl_alpn_wire(alpn, &alpnlen);
	if (alpnlen < 0) {
		*why = tl_alpn_bad(alpn);
		return 2;
	}
	ERR_clear_error();
	SSL_CTX *c = SSL_CTX_new(TLS_server_method());
	if (!c) {
		free(w);
		*why = tl_tls_why(NULL, "cannot set up TLS%s", "");
		return 2;
	}
	SSL_CTX_set_min_proto_version(c, TLS1_2_VERSION);
	/* No resumption: no session cache and no TLS 1.3 tickets (a client
	   that closes before reading them would make the server's kernel
	   reset the connection). */
	SSL_CTX_set_session_cache_mode(c, SSL_SESS_CACHE_OFF);
	SSL_CTX_set_num_tickets(c, 0);
	const char *bad = NULL, *arg = NULL;
	if (SSL_CTX_use_certificate_chain_file(c, cert) != 1) bad = "cannot load the certificate chain from %s", arg = cert;
	else if (SSL_CTX_use_PrivateKey_file(c, key, SSL_FILETYPE_PEM) != 1) bad = "cannot load the private key from %s", arg = key;
	else if (SSL_CTX_check_private_key(c) != 1) bad = "the key in %s does not match the certificate", arg = key;
	else if (*client_ca) {
		STACK_OF(X509_NAME) *names = SSL_load_client_CA_file(client_ca);
		if (!names || SSL_CTX_load_verify_locations(c, client_ca, NULL) != 1) {
			if (names) sk_X509_NAME_pop_free(names, X509_NAME_free);
			bad = "cannot load the client CA certificates from %s", arg = client_ca;
		} else {
			SSL_CTX_set_client_CA_list(c, names); /* the names sent in the request */
			SSL_CTX_set_verify(c, SSL_VERIFY_PEER | (require ? SSL_VERIFY_FAIL_IF_NO_PEER_CERT : 0), NULL);
		}
	}
	if (!bad && alpnlen > 0) {
		tl_alpn_list *l = malloc(sizeof *l + (size_t)alpnlen);
		int i = tl_alpn_ex_index();
		if (!l || i < 0 || SSL_CTX_set_ex_data(c, i, l) != 1) {
			free(l);
			bad = "cannot set up ALPN%s", arg = "";
		} else {
			l->len = (unsigned)alpnlen;
			memcpy(l->data, w, (size_t)alpnlen);
			SSL_CTX_set_alpn_select_cb(c, tl_alpn_select, l);
		}
	}
	free(w);
	if (bad) {
		*why = tl_tls_why(NULL, bad, arg);
		SSL_CTX_free(c);
		return 2;
	}
	int e = tl_listen_tcp(host, port, out);
	if (e) {
		SSL_CTX_free(c);
		*code = e;
		return 1;
	}
	(*out)->sslctx = c;
	return 0;
}
/* listen_tls(host, port, cert, key): no client certificates, no ALPN. */
static int tl_listen_tls(const char *host, int64_t port, const char *cert, const char *key, tl_file **out, int64_t *code, tl_text *why) {
	return tl_listen_tls_with(host, port, cert, key, "", false, "", out, code, why);
}

/* An accepted conn of a TLS listener gets its SSL (accept state): 0, or
   -1 if OpenSSL could not make one. */
static int tl_tls_accepted(tl_file *f, void *ctx) {
	ERR_clear_error();
	SSL *s = tl_tls_new(ctx, f->fd);
	ERR_clear_error();
	if (!s) return -1;
	SSL_set_accept_state(s);
	f->ssl = s;
	return 0;
}

/* Up to n decrypted bytes: their count, 0 once the peer has closed (or
   on any error, a failed handshake too), -2 once the deadline at has
   passed. Bytes OpenSSL already holds come without waiting. */
static long tl_tls_read(tl_file *f, void *p, long n, int64_t at) {
	for (;;) {
		size_t got = 0;
		ERR_clear_error();
		if (SSL_read_ex(f->ssl, p, (size_t)n, &got) == 1) return (long)got;
		int why = SSL_get_error(f->ssl, 0), k = tl_tls_wait(f, why, at);
		if (k == 1) {
			/* no close_notify: cut off, or an error */
			if (why != SSL_ERROR_ZERO_RETURN) f->rerr = EPROTO;
			ERR_clear_error();
			return 0;
		}
		if (k == 2) return -2;
	}
}
/* Writes all n bytes: false on an error (the peer is gone, the
   handshake failed). A retried write passes the same bytes, as OpenSSL
   requires. */
static bool tl_tls_write(tl_file *f, const void *p, int64_t n) {
	const char *s = p;
	while (n > 0) {
		size_t w = 0;
		ERR_clear_error();
		if (SSL_write_ex(f->ssl, s, (size_t)n, &w) == 1) {
			s += w, n -= (int64_t)w;
			continue;
		}
		if (tl_tls_wait(f, SSL_get_error(f->ssl, 0), f->wat ? f->wat : INT64_MAX)) {
			ERR_clear_error();
			return false;
		}
	}
	return true;
}
/* Whether a read would return without waiting: decrypted bytes are
   held, or the next record carries data, or the conn is closed or
   failed. A record without data (a handshake message, a ticket) is
   taken in and the wait goes on. false once the deadline has passed. */
static bool tl_tls_readable(tl_file *f, int64_t at) {
	for (;;) {
		if (SSL_pending(f->ssl) > 0) return true;
		char c;
		size_t got = 0;
		ERR_clear_error();
		if (SSL_peek_ex(f->ssl, &c, 1, &got) == 1) return true;
		int k = tl_tls_wait(f, SSL_get_error(f->ssl, 0), at);
		if (k == 1) {
			ERR_clear_error();
			return true;
		}
		if (k == 2) return false;
	}
}
/* Completes the handshake of f (an accepted conn's runs at its first
   read or write): false if it failed, now or before. */
static bool tl_tls_handshake(tl_file *f) {
	for (;;) {
		if (SSL_is_init_finished((SSL *)f->ssl)) return true;
		ERR_clear_error();
		int r = SSL_do_handshake(f->ssl);
		if (r == 1) return true;
		if (tl_tls_wait(f, SSL_get_error(f->ssl, r), INT64_MAX)) {
			ERR_clear_error();
			f->rerr = EPROTO;
			return false;
		}
	}
}
/* tls_alpn(c): the protocol ALPN chose, as an owned text in *out; false
   for none (no ALPN, no TLS, a failed handshake). */
static bool tl_tls_alpn(tl_file *f, tl_text *out) {
	if (!f->ssl || !tl_tls_handshake(f)) return false;
	const unsigned char *p = NULL;
	unsigned n = 0;
	SSL_get0_alpn_selected(f->ssl, &p, &n);
	if (!p || n == 0) return false;
	*out = tl_text_bytes(p, (int64_t)n);
	return true;
}
/* tls_peer_verified(c): the peer presented a certificate and it was
   verified (a server's always is, to its client; a client's only when
   the listener asks for one). */
static bool tl_tls_peer_verified(tl_file *f) {
	if (!f->ssl || !tl_tls_handshake(f)) return false;
#if OPENSSL_VERSION_NUMBER >= 0x30000000L
	X509 *x = SSL_get1_peer_certificate(f->ssl);
#else
	X509 *x = SSL_get_peer_certificate(f->ssl);
#endif
	if (!x) return false;
	X509_free(x);
	return SSL_get_verify_result(f->ssl) == X509_V_OK;
}
/* Before close: a close_notify if the handshake was done (best effort,
   never waits), then the SSL or the listener's SSL_CTX is freed. */
static void tl_tls_close(tl_file *f) {
	ERR_clear_error();
	if (f->ssl) {
		if (SSL_is_init_finished((SSL *)f->ssl)) SSL_shutdown(f->ssl);
		SSL_free(f->ssl);
		f->ssl = NULL;
	}
	if (f->sslctx) {
		SSL_CTX_free(f->sslctx);
		f->sslctx = NULL;
	}
	ERR_clear_error();
}
`
