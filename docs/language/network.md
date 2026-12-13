# Networking: TCP, TLS and UDP sockets

A TCP connection is a `conn` and a listening socket is a `listener`.
Both are linear handles like a [`file`](text-and-files.md#files): each
must be closed exactly once (`close_conn(c)`, `close_listener(l)`), a
parameter `c: &conn` borrows one, and `c: conn` takes it over. Every
operation that can fail gives back an enum the program must match on,
so a refused connection or a failed `accept` is a value, never a crash.

| Built-in | Result | Notes |
|---|---|---|
| `listen_tcp(host, port)` | `listened` | binds and listens; `host` is a str or a borrowed text (`""` is every local address); `port` is proved in `0..65535`, 0 lets the system pick |
| `local_port(x)` | `int` in `0..65535` | the port a `listener` (or a `conn`'s local end) is bound to |
| `accept(l)` | `accepted` | the next connection; borrows `l` |
| `connect_tcp(host, port)` | `connected` | `port` is proved in `1..65535`; `host` is a name or an address |
| `read_text(c, max)` | `chunk(max)` | what has arrived, at most `max` bytes (`max >= 1` is proved); `Closed` once the peer closed its side |
| `read_line_from(c)` | `line` | the next line, as for files; `Eof` once the peer closed |
| `write_text(c, x)` | `bool` | sends the str, text or f-text `x` whole; `false` if the peer is gone |
| `close_conn(c)` | `bool` | uses up `c` |
| `close_listener(l)` | `bool` | uses up `l` |
| `read_text_within(c, max, ms)` | `timed_chunk(max)` | like `read_text`, or `TimedOut` after `ms` milliseconds (`ms >= 0` is proved) |
| `wait_readable(h, ms)` | `bool` | waits up to `ms` ms until `h` (a `conn`, `listener` or `udp`) has something to read or accept, or has ended; `false` on timeout |
| `bind_udp(host, port)` | `bound` | a UDP socket; `port` in `0..65535`, 0 lets the system pick |
| `send_to(u, host, port, x)` | `bool` | sends the str, text or f-text `x` as one datagram; `port` in `1..65535` |
| `recv_from(u, max)` | `datagram(max)` | the next datagram, cut to `max` bytes (`max >= 1` is proved) |
| `close_udp(u)` | `bool` | uses up `u` |
| `connect_tls(host, port)` | `connected` (with `TlsFailed`) | a TLS `conn`: the server's certificate is verified against the system's trust store and `host` ([TLS](#tls)) |
| `connect_tls_ca(host, port, ca)` | `connected` (with `TlsFailed`) | the same, trusting the CA certificates of the PEM file `ca` instead |
| `listen_tls(host, port, cert, key)` | `listened` (with `CertFailed`) | a listener whose `accept`ed conns speak TLS; `cert` is a PEM chain (leaf first), `key` its private key |

The result enums are built in, and declared only in programs that use
them (as `line` and `opened` are):

```
enum listened(tls: bool) { ListenFailed(code: int), CertFailed(reason: text) where tls, Listening(l: listener) }
enum accepted { AcceptFailed(code: int), Accepted(c: conn) }
enum connected(tls: bool) { ConnectFailed(code: int), TlsFailed(reason: text) where tls, Connected(c: conn) }
enum chunk(max: int) { Closed, Data(t: text(n)) where 1 <= n && n <= max }
enum timed_chunk(max: int) { TimedOut, TimedClosed, TimedData(t: text(n)) where 1 <= n && n <= max }
enum bound { BindFailed(code: int), Bound(u: udp) }
enum datagram(max: int) { RecvFailed(code: int), Datagram(t: text(n), host: text, port: int) where 0 <= n && n <= max }
```

`code` is the `errno` of the failed call (111, `ECONNREFUSED`, when
nobody listens), or a negative resolver error (`EAI_*`) when the host
name cannot be resolved. A `Data(t)` from `read_text(c, max)` holds
between 1 and `max` bytes, and the checker knows it: `len(t) <= max` is
a fact in the arm. `listen_tcp` and `connect_tcp` give `listened(false)`
and `connected(false)`, so their `CertFailed`/`TlsFailed` variants are
proved unreachable and a `match` needs no arm for them.

## A server with a task per connection

A `conn` moves into a task like any linear value (`spawn serve(c)`), and
the task closes it. In a program with tasks every socket is
non-blocking: an `accept`, `connect`, read or write that would wait
parks its task on the runtime's poller (epoll, or poll(2)) and the
worker runs other tasks meanwhile, so one server handles many
connections on a few threads.

```tygin
overflow off

fn serve(c: conn) {
  var going = true;
  while going {
    match read_line_from(c) {
      Eof => {
        going = false;
      }
      Line(t) => {
        write_text(c, f"echo: {t}\n");
        free(t);
      }
    }
  }
  close_conn(c);
}

fn client(port: int, done: sender[int]) requires 1 <= port && port <= 65535 {
  match connect_tcp("127.0.0.1", port) {
    ConnectFailed(code) => send(done, -code),
    Connected(c) => {
      write_text(c, "hello\n");
      match read_line_from(c) {
        Eof => send(done, 0),
        Line(t) => {
          println(t);  // echo: hello
          send(done, len(t));
          free(t);
        }
      }
      close_conn(c);
    }
  }
  close(done);
}

fn main() {
  match listen_tcp("127.0.0.1", 0) {
    ListenFailed(code) => println(f"cannot listen ({code})"),
    Listening(l) => {
      let port = local_port(l);
      if port >= 1 {
        let (tx, rx) = channel[T = int](1);
        spawn client(port, tx);
        match accept(l) {
          AcceptFailed(code) => println(f"accept failed ({code})"),
          Accepted(c) => {
            spawn serve(c);
          }
        }
        println(recv(rx));  // 11
        close(rx);
      }
      close_listener(l);
    }
  }
}
```

Listening on port 0 and asking `local_port` is how tests get a free port.
See [`examples/echo.tgn`](../../examples/echo.tgn) (three clients, a
counted channel for their reports) and
[`tests/stress/net_echo.tgn`](../../tests/stress/net_echo.tgn) (forty).

## Without tasks

A program that spawns nothing uses blocking sockets: each call waits.
One thread can still be both ends of a connection, because `connect`
completes as soon as the listener's backlog takes it, before `accept`,
and a short message fits the socket buffers.
[`examples/sockets.tgn`](../../examples/sockets.tgn) does that, and reads
with `read_text`:

```tygin
fn drain(c: &conn, want: nat) -> int {
  var got = 0;
  var going = true;
  while going && got < want invariant got >= 0 {
    match read_text(c, 4) {
      Closed => {
        going = false;
      }
      Data(t) => {
        assert 1 <= len(t) && len(t) <= 4;
        got = got + len(t);
        free(t);
      }
    }
  }
  got
}
```

## Details

- Writes to a `conn` are not buffered: each `write_text` sends all its
  bytes before it returns (in a task, parking while the socket buffer is
  full). Use `f"..."` to build a message and send it in one call.
- `read_line_from` and `read_text` share the connection's read buffer,
  so they can be mixed: `read_text` returns buffered bytes first.
- `read_bytes(c, a, i, j)` and `write_bytes(c, a)` move bytes between a
  connection and an `arr(u8)` ([Bytes and
  positions](text-and-files.md#bytes-and-positions)). `read_bytes` tells
  a closed connection (`ReadEnd`) from a broken one
  (`ReadFailed(code)`); a TLS peer that vanishes without saying goodbye
  counts as broken.
- A write to a connection whose peer has gone returns `false`
  (`EPIPE`); it never raises `SIGPIPE`.
- A read error (a reset connection) looks like the end: `Eof` or
  `Closed`.
- A record or payload may hold a `conn` or `listener`; freeing the record
  closes it. Channels cannot carry them (`sender[conn]` is an error):
  hand a connection to a task with `spawn`.
- Name resolution (`getaddrinfo`) blocks the worker that calls it, even
  in a task. IPv4 and IPv6 both work (`"::1"`, `"localhost"`).
- `conn`, `listener` and `file` are built-in type names: a program
  cannot declare types with these names.
- `conn`, `listener`, `udp` and `file` are built-in type names too.

## Timeouts

`read_text_within(c, max, ms)` is `read_text` that gives up: `TimedOut`
if no byte arrived within `ms` milliseconds (0 asks once and does not
wait), `TimedClosed` if the peer closed, `TimedData(t)` with the same
length bound as `Data(t)`. The three variants are separate from `chunk`'s
so a program that does not use timeouts needs no arm for `TimedOut`.
`wait_readable(h, ms)` is the same wait without reading, for what
`read_text_within` cannot cover: the next datagram on a `udp`, a pending
connection on a `listener`, a `conn` before `read_line_from`. It is true
when the next read or accept will not wait, which includes end of stream
and bytes already buffered by `read_line_from`.

Without tasks the wait is poll(2) with the time left. In a program with
tasks the task parks on the poller *and* on a timer, as one wait with two
ways out: whichever fires first claims the task's wakeup (one atomic
step), so it is woken exactly once, and then it removes the other from
the poller's lists. Other tasks run meanwhile. The clock is monotonic.
A timeout over about 12 days is cut to that.

## UDP

A `udp` is a linear handle like a `conn` (`close_udp`, `&udp`, held in
records, moved into a task by `spawn`). `bind_udp("127.0.0.1", 0)` binds
it, `local_port(u)` tells the port, and one socket both sends and
receives, to any address:

```tygin
fn main() {
  match bind_udp("127.0.0.1", 0) {
    BindFailed(code) => println(f"cannot bind ({code})"),
    Bound(u) => {
      let port = local_port(u);
      if port >= 1 {
        send_to(u, "127.0.0.1", port, "hello");  // to itself
        if wait_readable(u, 1000) {
          match recv_from(u, 64) {
            RecvFailed(code) => println(code),
            Datagram(t, host, p) => {
              println(f"{host} sent '{t}'");  // 127.0.0.1 sent 'hello'
              free(t);
              free(host);
            }
          }
        }
      }
      close_udp(u);
    }
  }
}
```

A `Datagram(t, host, port)` holds the bytes (`0 <= len(t) <= max`, an empty
datagram is legal; bytes past `max` are dropped), the sender's address in
numeric form as an owned text, and its port. `send_to` sends one datagram
and returns whether the system took all of it; UDP gives no delivery
guarantee, so a program that needs an answer waits with `wait_readable`.
In a task a `recv_from` or `send_to` that would wait parks like TCP.
[`examples/udp.tgn`](../../examples/udp.tgn) (no tasks) and
[`examples/udp_tasks.tgn`](../../examples/udp_tasks.tgn) (an echo task)
are complete programs; [`tests/stress/timed_wait.tgn`](../../tests/stress/timed_wait.tgn)
races timers against data in ninety tasks.

## TLS

TLS runs through the system's OpenSSL (1.1.1 or later; `libssl`): a
program that calls a TLS built-in is linked with `-lssl -lcrypto`, and
building it needs OpenSSL's development files (`libssl-dev` on
Debian/Ubuntu, `openssl-devel` on Fedora/RHEL). Nothing of OpenSSL is
part of Tygin; programs that use no TLS do not touch it.

A TLS connection **is a `conn`**: `read_text`, `read_text_within`,
`read_line_from`, `write_text`, `wait_readable`, `local_port` and
`close_conn` work on it unchanged, and it moves into tasks, records and
payloads like any `conn`. Only how it is made differs:

- `connect_tls(host, port)` connects and completes the handshake before
  it returns. The server's certificate must chain to a CA in the
  system's trust store and be valid for `host` (a name, sent as SNI, or
  an IP address, checked against the certificate's IP entries; `""`
  checks `localhost`). `connect_tls_ca(host, port, ca)` trusts the CA
  certificates in the PEM file `ca` instead (a private CA, tests).
- `listen_tls(host, port, cert, key)` loads the server's certificate
  chain and key, then listens. Each `accept` gives a TLS conn whose
  handshake runs at its first read or write, in the task that serves
  it, so a slow or broken client never holds up the accept loop; a
  failed handshake makes that conn's reads `Eof`/`Closed` and its
  writes `false`.

`TlsFailed(reason)` and `CertFailed(reason)` carry an owned text saying
why, in OpenSSL's words: `TLS handshake with example.com failed:
certificate verify failed: hostname mismatch`, `cannot load the
certificate chain from cert.pem: No such file or directory`. Free it.
TLS 1.2 is the oldest version accepted.

```tygin
fn serve(c: conn) {
  match read_line_from(c) {
    Eof => {}
    Line(t) => {
      write_text(c, f"you said '{t}'\n");
      free(t);
    }
  }
  close_conn(c);
}

fn accept_one(l: listener) {
  match accept(l) {
    AcceptFailed(code) => println(f"accept failed ({code})"),
    Accepted(c) => {
      spawn serve(c);
    }
  }
  close_listener(l);
}

fn main() {
  match listen_tls("127.0.0.1", 0, "server.pem", "server.key") {
    ListenFailed(code) => println(f"cannot listen ({code})"),
    CertFailed(why) => {
      println(why);
      free(why);
    }
    Listening(l) => {
      let port = local_port(l);
      if port >= 1 {
        spawn accept_one(l);
        match connect_tls_ca("localhost", port, "ca.pem") {
          ConnectFailed(code) => println(f"cannot connect ({code})"),
          TlsFailed(why) => {
            println(why);
            free(why);
          }
          Connected(c) => {
            write_text(c, "hello\n");
            match read_line_from(c) {
              Eof => {}
              Line(t) => {
                println(t);  // you said 'hello'
                free(t);
              }
            }
            close_conn(c);
          }
        }
      } else {
        close_listener(l);
      }
    }
  }
}
```

`connect_tls` returns only once the server's side of the handshake has
run, so a program that is both ends of a TLS connection accepts in
another task (`accept_one`), unlike the plain TCP program without
tasks above.
[`examples/tls.tgn`](../../examples/tls.tgn) is a complete program with
the test certificates of `tests/tls` (made by `tests/tls/gen.sh`);
[`tests/stdin/tls.tgn`](../../tests/stdin/tls.tgn) shows the failures
(a certificate for another name, an untrusted CA, a missing file) and
[`tests/stress/tls_echo.tgn`](../../tests/stress/tls_echo.tgn) forty
clients handshaking at once.

Inside, a TLS socket is always non-blocking. When OpenSSL wants the
socket readable or writable, a task parks on the poller (and on a timer
for `read_text_within`/`wait_readable`), and a program without tasks
waits in poll(2). Decrypted bytes OpenSSL already holds are read
without waiting, and `wait_readable` is true only when application data
(or the end) is there, not for a bare handshake record. `close_conn`
sends a close_notify if the handshake was done (best effort, never
waiting), then closes.

Not supported: client certificates (mutual TLS), ALPN, session
resumption (no session cache, no TLS 1.3 tickets), choosing protocol
versions or ciphers, and a handshake timeout for `connect_tls` (a server
that never answers holds the calling task). A peer that closes without
a close_notify looks like the end of the stream, as on a plain `conn`.

## Not covered

`connect`ed UDP sockets, broadcast and multicast options, and kqueue
(macOS uses poll(2); TLS on macOS is untested).
