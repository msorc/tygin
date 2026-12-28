package check

// TCP sockets (plain and TLS), buffered file writes and directories.
//
// A conn (a TCP connection) and a listener (a listening TCP socket) are
// linear handles like a file (TyFile with Kind "conn" or "listener"):
// borrowed by reads and writes, used up by close_conn and
// close_listener. A conn shares the file's reader and writer, so
// read_line_from and write_text work on both. Operations that can fail
// return enums declared in Tygin source (netPrelude), added to programs
// that use them, as for files. A TLS conn is a conn: connect_tls and
// listen_tls return connected(true) / listened(true), whose TlsFailed /
// CertFailed variants (where tls) are unreachable for connect_tcp and
// listen_tcp, so matches on those need no new arm.

import (
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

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

// netPrelude declares the enums the socket and directory built-ins
// return (see textPrelude).
var netPrelude = map[string]string{
	"listened":    "enum listened(tls: bool) { ListenFailed(code: int), CertFailed(reason: text) where tls, Listening(l: listener) }",
	"accepted":    "enum accepted { AcceptFailed(code: int), Accepted(c: conn) }",
	"connected":   "enum connected(tls: bool) { ConnectFailed(code: int), TlsFailed(reason: text) where tls, Connected(c: conn) }",
	"chunk":       "enum chunk(max: int) { Closed, Data(t: text(n)) where 1 <= n && n <= max }",
	"timed_chunk": "enum timed_chunk(max: int) { TimedOut, TimedClosed, TimedData(t: text(n)) where 1 <= n && n <= max }",
	"bound":       "enum bound { BindFailed(code: int), Bound(u: udp) }",
	"datagram":    "enum datagram(max: int) { RecvFailed(code: int), Datagram(t: text(n), host: text, port: int) where 0 <= n && n <= max }",
	"negotiated":  "enum negotiated { NoProtocol, Protocol(name: text) }",
	"listing":     "enum listing { ListFailed(code: int), Listed(e: entries) }",
	"entries":     "enum entries(n: nat) { NoEntry where n == 0, Entry(name: text, rest: entries(m)) where n == m + 1 }",
}

var netUsers = map[string]string{
	"listen_tcp": "listened", "accept": "accepted", "connect_tcp": "connected",
	"read_text": "chunk", "list_dir": "listing",
	"read_text_within": "timed_chunk", "bind_udp": "bound", "recv_from": "datagram",
	"connect_tls": "connected", "connect_tls_ca": "connected", "listen_tls": "listened",
	"connect_unix": "connected", "listen_unix": "listened", "listen_inherited": "listened",
	"connect_tcp_within": "connected", "connect_tls_with": "connected", "start_tls": "connected", "listen_tls_with": "listened", "tls_alpn": "negotiated",
}

var netVariants = map[string]string{
	"ListenFailed": "listened", "Listening": "listened",
	"AcceptFailed": "accepted", "Accepted": "accepted",
	"ConnectFailed": "connected", "Connected": "connected", "TlsFailed": "connected",
	"CertFailed": "listened",
	"Closed":     "chunk", "Data": "chunk",
	"TimedOut": "timed_chunk", "TimedClosed": "timed_chunk", "TimedData": "timed_chunk",
	"BindFailed": "bound", "Bound": "bound", "RecvFailed": "datagram", "Datagram": "datagram",
	"NoProtocol": "negotiated", "Protocol": "negotiated",
	"ListFailed": "listing", "Listed": "listing",
	"NoEntry": "entries", "Entry": "entries",
}

// preludeDeps lists the built-in enums another one refers to.
var preludeDeps = map[string][]string{"listing": {"entries"}}

func init() {
	for n := range netBuiltins {
		builtins[n] = true
	}
	for k, v := range netPrelude {
		textPrelude[k] = v
	}
	for k, v := range netUsers {
		preludeUsers[k] = v
	}
	for k, v := range netVariants {
		preludeVariants[k] = v
	}
}

// portArg checks a port argument (proto "TCP" or "UDP"): an int proved in lo..65535.
func (fs *fstate) portArg(e syntax.Expr, lo int64, proto string) {
	p := fs.intArg(e)
	fs.prove(static.And(static.Bin("<=", static.Int(lo), p), static.Bin("<=", p, static.Int(65535))),
		e.Info().Pos, "a "+proto+" port must be in "+static.Int(lo).String()+"..65535",
		"the port is "+p.String())
}

func (fs *fstate) netBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	switch e.Name {
	case "flush":
		fs.arity(e, 1)
		fs.handleArg(e.Args[0], e.Name, false, "")
		return TyBool{fs.freshBool("flush(...)")}
	case "listen_tcp":
		// Port 0 asks the system for a free port: local_port(l) tells it.
		fs.arity(e, 2)
		fs.strOrText(e.Args[0], e.Name)
		fs.portArg(e.Args[1], 0, "TCP")
		return fs.indexedEnum("listened", static.Bool(false), e)
	case "listen_tls":
		// listen_tls(host, port, cert, key): a listener whose accepted
		// conns speak TLS (cgen/tls.go); CertFailed(reason) when the
		// certificate chain or key does not load.
		fs.arity(e, 4)
		fs.strOrText(e.Args[0], e.Name)
		fs.portArg(e.Args[1], 0, "TCP")
		fs.strOrText(e.Args[2], e.Name)
		fs.strOrText(e.Args[3], e.Name)
		return fs.indexedEnum("listened", static.Bool(true), e)
	case "connect_tcp":
		fs.arity(e, 2)
		fs.strOrText(e.Args[0], e.Name)
		fs.portArg(e.Args[1], 1, "TCP")
		return fs.indexedEnum("connected", static.Bool(false), e)
	case "connect_tcp_within":
		// connect_tcp_within(host, port, ms): like connect_tcp, or
		// ConnectFailed(ETIMEDOUT) after ms.
		fs.arity(e, 3)
		fs.strOrText(e.Args[0], e.Name)
		fs.portArg(e.Args[1], 1, "TCP")
		fs.msArg(e.Args[2], e.Name)
		return fs.indexedEnum("connected", static.Bool(false), e)
	case "connect_tls", "connect_tls_ca":
		// A TLS conn: the server's certificate is verified against the
		// system's trust store (or the CA file of connect_tls_ca) and
		// the host name; TlsFailed(reason) when the handshake fails.
		if e.Name == "connect_tls" {
			fs.arity(e, 2)
		} else {
			fs.arity(e, 3)
		}
		fs.strOrText(e.Args[0], e.Name)
		fs.portArg(e.Args[1], 1, "TCP")
		if e.Name == "connect_tls_ca" {
			fs.strOrText(e.Args[2], e.Name)
		}
		return fs.indexedEnum("connected", static.Bool(true), e)
	case "connect_unix", "listen_unix":
		// A Unix domain stream socket at a path: the same conn and
		// listener as TCP, so the results are connected(false) and
		// listened(false). listen_unix replaces a stale socket file
		// (cgen/net.go).
		fs.arity(e, 1)
		fs.strOrText(e.Args[0], e.Name)
		if e.Name == "connect_unix" {
			return fs.indexedEnum("connected", static.Bool(false), e)
		}
		return fs.indexedEnum("listened", static.Bool(false), e)
	case "listen_inherited":
		// The next listening socket that the program was started with
		// (cgen/net.go), of either family.
		fs.arity(e, 0)
		return fs.indexedEnum("listened", static.Bool(false), e)
	case "set_nodelay", "set_keepalive":
		// set_nodelay(c, on): TCP_NODELAY; set_keepalive: SO_KEEPALIVE.
		// false when the socket refuses (a Unix conn has no TCP_NODELAY).
		fs.arity(e, 2)
		fs.handleArg(e.Args[0], e.Name, false, "conn")
		fs.wantBool(e.Args[1], fs.infer(e.Args[1]))
		return TyBool{fs.freshBool(e.Name + "(...)")}
	case "connect_tls_with":
		// connect_tls_with(host, port, ca, cert, key, alpn, ms): ca ""
		// is the system's trust store, cert and key "" send no client
		// certificate, alpn is a comma-separated list ("" offers none),
		// ms bounds the connect and handshake (0: no limit).
		fs.arity(e, 7)
		fs.strOrText(e.Args[0], e.Name)
		fs.portArg(e.Args[1], 1, "TCP")
		for _, a := range e.Args[2:6] {
			fs.strOrText(a, e.Name)
		}
		fs.msArg(e.Args[6], e.Name)
		return fs.indexedEnum("connected", static.Bool(true), e)
	case "start_tls":
		// start_tls(c, host, ca, cert, key, alpn, ms): TLS on a conn that
		// is there already, as its client; the rest is as for
		// connect_tls_with. It uses c up: the TLS conn is in Connected.
		fs.arity(e, 7)
		fs.handleArg(e.Args[0], e.Name, true, "conn")
		for _, a := range e.Args[1:6] {
			fs.strOrText(a, e.Name)
		}
		fs.msArg(e.Args[6], e.Name)
		return fs.indexedEnum("connected", static.Bool(true), e)
	case "listen_tls_with":
		// listen_tls_with(host, port, cert, key, client_ca, require, alpn):
		// client_ca "" asks for no client certificate; otherwise one is
		// asked for and verified against client_ca, and required when
		// require is true. alpn is the server's protocols in preference
		// order.
		fs.arity(e, 7)
		fs.strOrText(e.Args[0], e.Name)
		fs.portArg(e.Args[1], 0, "TCP")
		for _, a := range e.Args[2:5] {
			fs.strOrText(a, e.Name)
		}
		fs.wantBool(e.Args[5], fs.infer(e.Args[5]))
		fs.strOrText(e.Args[6], e.Name)
		return fs.indexedEnum("listened", static.Bool(true), e)
	case "tls_alpn":
		// The protocol ALPN chose on a TLS conn (completing a server
		// conn's handshake first), or NoProtocol.
		fs.arity(e, 1)
		fs.handleArg(e.Args[0], e.Name, false, "conn")
		return fs.someValue("negotiated")
	case "tls_peer_verified":
		// Whether the peer presented a certificate that verified.
		fs.arity(e, 1)
		fs.handleArg(e.Args[0], e.Name, false, "conn")
		return TyBool{fs.freshBool("tls_peer_verified(...)")}
	case "accept":
		fs.arity(e, 1)
		fs.handleArg(e.Args[0], e.Name, false, "listener")
		return fs.someValue("accepted")
	case "local_port":
		fs.arity(e, 1)
		fs.handleArg(e.Args[0], e.Name, false, "listener", "conn", "udp")
		v := fs.fresh("local_port(...)", static.SInt)
		fs.assume(static.And(static.Bin(">=", v, static.Int(0)), static.Bin("<=", v, static.Int(65535))))
		return TyInt{Idx: v}
	case "read_text":
		// read_text(c, max) on a conn or a file: Data(t) with 1 <= len(t) <= max, or Closed.
		fs.arity(e, 2)
		fs.handleArg(e.Args[0], e.Name, false, "", "conn")
		m := fs.intArg(e.Args[1])
		fs.prove(static.Bin(">=", m, static.Int(1)), e.Args[1].Info().Pos,
			"read_text needs max >= 1", "max is "+m.String())
		return fs.indexedEnum("chunk", m, e)
	case "read_text_within":
		// read_text_within(c, max, ms): like read_text, or TimedOut after ms.
		fs.arity(e, 3)
		fs.handleArg(e.Args[0], e.Name, false, "conn")
		m := fs.intArg(e.Args[1])
		fs.prove(static.Bin(">=", m, static.Int(1)), e.Args[1].Info().Pos,
			"read_text_within needs max >= 1", "max is "+m.String())
		fs.msArg(e.Args[2], e.Name)
		return fs.indexedEnum("timed_chunk", m, e)
	case "write_text_within":
		// write_text_within(c, x, ms): like write_text, false too if not
		// everything went out within ms; later writes then fail as well.
		fs.arity(e, 3)
		fs.handleArg(e.Args[0], e.Name, false, "conn")
		fs.strOrTextOut(e.Args[1], e.Name)
		fs.msArg(e.Args[2], e.Name)
		return TyBool{fs.freshBool("write_text_within(...)")}
	case "wait_readable":
		// wait_readable(h, ms): true when h can be read (or accepted from)
		// without waiting, false after ms milliseconds.
		fs.arity(e, 2)
		fs.handleArg(e.Args[0], e.Name, false, "conn", "listener", "udp")
		fs.msArg(e.Args[1], e.Name)
		return TyBool{fs.freshBool("wait_readable(...)")}
	case "bind_udp":
		fs.arity(e, 2)
		fs.strOrText(e.Args[0], e.Name)
		fs.portArg(e.Args[1], 0, "UDP")
		return fs.someValue("bound")
	case "send_to":
		fs.arity(e, 4)
		fs.handleArg(e.Args[0], e.Name, false, "udp")
		fs.strOrText(e.Args[1], e.Name)
		fs.portArg(e.Args[2], 1, "UDP")
		fs.strOrTextOut(e.Args[3], e.Name)
		return TyBool{fs.freshBool("send_to(...)")}
	case "recv_from":
		fs.arity(e, 2)
		fs.handleArg(e.Args[0], e.Name, false, "udp")
		m := fs.intArg(e.Args[1])
		fs.prove(static.Bin(">=", m, static.Int(1)), e.Args[1].Info().Pos,
			"recv_from needs max >= 1", "max is "+m.String())
		return fs.indexedEnum("datagram", m, e)
	case "close_udp":
		fs.arity(e, 1)
		fs.handleArg(e.Args[0], e.Name, true, "udp")
		return TyBool{fs.freshBool("close_udp(...)")}
	case "close_conn":
		fs.arity(e, 1)
		fs.handleArg(e.Args[0], e.Name, true, "conn")
		return TyBool{fs.freshBool("close_conn(...)")}
	case "close_listener":
		fs.arity(e, 1)
		fs.handleArg(e.Args[0], e.Name, true, "listener")
		return TyBool{fs.freshBool("close_listener(...)")}
	case "list_dir":
		fs.arity(e, 1)
		fs.strOrText(e.Args[0], e.Name)
		return fs.someValue("listing")
	case "make_dir", "remove_dir":
		fs.arity(e, 1)
		fs.strOrText(e.Args[0], e.Name)
		return TyBool{fs.freshBool(e.Name + "(...)")}
	}
	errf(e.Pos, "unknown built-in %s", e.Name)
	return nil
}

// msArg checks a timeout in milliseconds: an int proved >= 0.
func (fs *fstate) msArg(e syntax.Expr, fn string) {
	ms := fs.intArg(e)
	fs.prove(static.Bin(">=", ms, static.Int(0)), e.Info().Pos,
		fn+" needs a timeout >= 0", "the timeout is "+ms.String())
}

// indexedEnum is a value of the built-in enum name(max) with its
// invariant assumed.
func (fs *fstate) indexedEnum(name string, max static.Term, e *syntax.CallE) Ty {
	def := fs.c.enums.at(name)
	if def == nil {
		errf(e.Pos, "internal error: built-in enum '%s' is missing", name)
	}
	idx := []static.Term{max}
	for _, p := range def.Params[1:] { // the payloads' slots: unknown values
		v := fs.fresh(p.Display, p.S)
		v.Names = p.Names
		idx = append(idx, v)
	}
	t := TyEnum{name, idx, def.Linear}
	for _, h := range fs.c.tyInvariants(t) {
		fs.assume(h)
	}
	return t
}
