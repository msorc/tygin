# Networking: TCP and UDP sockets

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

The result enums are built in, and declared only in programs that use
them (as `line` and `opened` are):

```
enum listened { ListenFailed(code: int), Listening(l: listener) }
enum accepted { AcceptFailed(code: int), Accepted(c: conn) }
enum connected { ConnectFailed(code: int), Connected(c: conn) }
enum chunk(max: int) { Closed, Data(t: text(n)) where 1 <= n && n <= max }
enum timed_chunk(max: int) { TimedOut, TimedClosed, TimedData(t: text(n)) where 1 <= n && n <= max }
enum bound { BindFailed(code: int), Bound(u: udp) }
enum datagram(max: int) { RecvFailed(code: int), Datagram(t: text(n), host: text, port: int) where 0 <= n && n <= max }
```

`code` is the `errno` of the failed call (111, `ECONNREFUSED`, when
nobody listens), or a negative resolver error (`EAI_*`) when the host
name cannot be resolved. A `Data(t)` from `read_text(c, max)` holds
between 1 and `max` bytes, and the checker knows it: `len(t) <= max` is
a fact in the arm.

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

Not covered: TLS (it needs an external library), `connect`ed UDP sockets,
broadcast and multicast options, and kqueue (macOS uses poll(2)).
