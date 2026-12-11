package check

// TCP sockets, buffered file writes and directories.
//
// A conn (a TCP connection) and a listener (a listening TCP socket) are
// linear handles like a file (TyFile with Kind "conn" or "listener"):
// borrowed by reads and writes, used up by close_conn and
// close_listener. A conn shares the file's reader and writer, so
// read_line_from and write_text work on both. Operations that can fail
// return enums declared in Tygin source (netPrelude), added to programs
// that use them, as for files.

import (
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

var netBuiltins = map[string]bool{
	"flush": true, "listen_tcp": true, "accept": true, "connect_tcp": true, "local_port": true,
	"read_text": true, "close_conn": true, "close_listener": true,
	"list_dir": true, "make_dir": true, "remove_dir": true,
}

// netPrelude declares the enums the socket and directory built-ins
// return (see textPrelude).
var netPrelude = map[string]string{
	"listened":  "enum listened { ListenFailed(code: int), Listening(l: listener) }",
	"accepted":  "enum accepted { AcceptFailed(code: int), Accepted(c: conn) }",
	"connected": "enum connected { ConnectFailed(code: int), Connected(c: conn) }",
	"chunk":     "enum chunk(max: int) { Closed, Data(t: text(n)) where 1 <= n && n <= max }",
	"listing":   "enum listing { ListFailed(code: int), Listed(e: entries) }",
	"entries":   "enum entries(n: nat) { NoEntry where n == 0, Entry(name: text, rest: entries(m)) where n == m + 1 }",
}

var netUsers = map[string]string{
	"listen_tcp": "listened", "accept": "accepted", "connect_tcp": "connected",
	"read_text": "chunk", "list_dir": "listing",
}

var netVariants = map[string]string{
	"ListenFailed": "listened", "Listening": "listened",
	"AcceptFailed": "accepted", "Accepted": "accepted",
	"ConnectFailed": "connected", "Connected": "connected",
	"Closed": "chunk", "Data": "chunk",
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

// portArg checks a TCP port argument: an int proved in lo..65535.
func (fs *fstate) portArg(e syntax.Expr, lo int64) {
	p := fs.intArg(e)
	fs.prove(static.And(static.Bin("<=", static.Int(lo), p), static.Bin("<=", p, static.Int(65535))),
		e.Info().Pos, "a TCP port must be in "+static.Int(lo).String()+"..65535",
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
		fs.portArg(e.Args[1], 0)
		return fs.someValue("listened")
	case "connect_tcp":
		fs.arity(e, 2)
		fs.strOrText(e.Args[0], e.Name)
		fs.portArg(e.Args[1], 1)
		return fs.someValue("connected")
	case "accept":
		fs.arity(e, 1)
		fs.handleArg(e.Args[0], e.Name, false, "listener")
		return fs.someValue("accepted")
	case "local_port":
		fs.arity(e, 1)
		fs.handleArg(e.Args[0], e.Name, false, "listener", "conn")
		v := fs.fresh("local_port(...)", static.SInt)
		fs.assume(static.And(static.Bin(">=", v, static.Int(0)), static.Bin("<=", v, static.Int(65535))))
		return TyInt{v}
	case "read_text":
		// read_text(c, max): Data(t) with 1 <= len(t) <= max, or Closed.
		fs.arity(e, 2)
		fs.handleArg(e.Args[0], e.Name, false, "conn")
		m := fs.intArg(e.Args[1])
		fs.prove(static.Bin(">=", m, static.Int(1)), e.Args[1].Info().Pos,
			"read_text needs max >= 1", "max is "+m.String())
		def := fs.c.enums.at("chunk")
		if def == nil {
			errf(e.Pos, "internal error: built-in enum 'chunk' is missing")
		}
		t := TyEnum{"chunk", []static.Term{m}, def.Linear}
		for _, h := range fs.c.tyInvariants(t) {
			fs.assume(h)
		}
		return t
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
