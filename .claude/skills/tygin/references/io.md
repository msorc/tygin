# Texts, files, sockets, processes

## Texts and files

```tygin
// Texts (owned byte strings) and files (linear handles).

// The bytes of t, upper-cased; byte reads are proved in bounds.
fn upper(t: &text(n)) -> text(n) {
  var r = text_of("");
  for i in 0..n invariant len(r) == i {
    let b = byte_at(t, i);  // 0..255, known to the checker
    r = append_byte(r, if 97 <= b && b <= 122 { b - 32 } else { b });
  }
  r
}

fn main() {
  let id = int_to_text(process_id());
  let path = concat("/tmp/tygin_skill_", id);  // borrows both
  match open_write(path) {
    OpenFailed(code) => println(code),  // a failed open must be handled
    Opened(f) => {
      write_text(f, "first line\nsecond\n");
      close_file(f);  // a file must be closed exactly once
    }
  }
  match open_read(path) {
    OpenFailed(code) => println(code),
    Opened(f) => {
      var going = true;
      while going {
        match read_line_from(f) {
          Eof => {
            going = false;
          }
          Line(t) => {
            let u = upper(t);
            println(u);
            free(u);
            free(t);
          }
        }
      }
      close_file(f);
    }
  }
  remove_file(path);
  let mid = slice(path, 5, 10);    // needs 0 <= 5 <= 10 <= len(path)
  println(text_eq(mid, "tygin"));  // true
  println(mid < path);             // two texts also compare with == and <, by bytes
  free(mid);
  free(path);
  free(id);
}
```

- `text(n)` is linear like an array; `&text(n)` borrows. Texts are
  immutable (`t[i] = v` is an error); build them with `append_byte` /
  `append_text`, which use up their first argument.
- A `str` is lent as a text where one is borrowed (`concat("a", t)`,
  `f("x")` for `t: &text(n)`); the length and bytes of a literal are known,
  those of another str are not. `text_of("...")` makes an owned one. Paths
  and `write_text`/`print` accept either.
- Other arguments to borrowing parameters must be names, not temporaries
  (`concat(int_to_text(n), t)` is an error).
- File writes are buffered: `flush(f)` writes them out early, and
  `close_file(f)` always does.

### Sockets and directories

```tygin
// A TCP echo: the server task owns the conn and closes it.
fn serve(c: conn) {
  match read_text(c, 64) {
    Closed => {}
    Data(t) => {
      assert len(t) <= 64;  // 1 <= len(t) <= max is known
      write_text(c, t);
      free(t);
    }
  }
  close_conn(c);
}

fn main() {
  match listen_tcp("127.0.0.1", 0) {  // port 0: the system picks one
    ListenFailed(code) => println(code),
    Listening(l) => {
      let port = local_port(l);  // 0..65535
      if port >= 1 {
        match connect_tcp("127.0.0.1", port) {  // port proved in 1..65535
          ConnectFailed(code) => println(code),
          Connected(c) => {
            match accept(l) {
              AcceptFailed(code) => println(code),
              Accepted(s) => {
                spawn serve(s);  // conns move into tasks; never over channels
              }
            }
            write_text(c, "hi\n");
            match read_line_from(c) {  // lines work on conns as on files
              Eof => println("closed"),
              Line(t) => {
                println(t);  // hi
                free(t);
              }
            }
            close_conn(c);
          }
        }
      }
      close_listener(l);
    }
  }
  match file_info("/") {  // InfoFailed(code) | Info(size, kind, mtime_s); kind: RegularFile | Directory | OtherFile
    InfoFailed(code) => println(code),
    Info(size, kind, mtime) => println(size),
  }
  println(file_exists("/tmp"));
  match list_dir("/") {  // sorted names, a linear list entries(n)
    ListFailed(code) => println(code),
    Listed(names) => free(names),  // frees every name too
  }
}
```

- `conn`/`listener` must be closed on every path (`conn 'c' is never
  closed`); `close_file` does not take them, and `flush` is for files
  (conn writes are not buffered).
- Timeouts: `match read_text_within(c, 64, 500) { TimedOut => .., TimedClosed => .., TimedData(t) => { ..; free(t); } }`
  (`ms >= 0` proved); `wait_readable(h, ms)` is a `bool` for a `conn`,
  `listener` or `udp`. In tasks the wait parks on the poller and a timer.
  `write_text_within(c, x, ms)` is `false` when the peer does not read in time
  (the conn then takes no more); `connect_tcp_within(host, port, ms)`.
- UDP: `match bind_udp("127.0.0.1", 0) { BindFailed(c) => .., Bound(u) => { send_to(u, "127.0.0.1", port, "hi"); if wait_readable(u, 1000) { match recv_from(u, 64) { RecvFailed(c) => .., Datagram(t, host, port) => { free(t); free(host); } } } close_udp(u); } }`;
  `send_to` needs `1 <= port <= 65535`; `Datagram` has `0 <= len(t) <= max`.
- TLS (system OpenSSL; linked automatically): a TLS conn is a `conn`, so
  every conn built-in works on it. `match connect_tls("example.com", 443)
  { ConnectFailed(code) => .., TlsFailed(why) => { println(why); free(why); }
  Connected(c) => { ..; close_conn(c); } }` verifies the certificate
  (system trust store) and host name; `connect_tls_ca(host, port,
  "ca.pem")` trusts that CA file instead. Server: `match listen_tls(host,
  port, "cert.pem", "key.pem") { ListenFailed(code) => .., CertFailed(why)
  => { free(why); } Listening(l) => .. }`; each `accept`ed conn
  handshakes at its first read or write, so a program that is both ends
  accepts in another task (`spawn accept_one(l);` before
  `connect_tls_ca`). `TlsFailed`/`CertFailed` exist only for the TLS
  built-ins: `connect_tcp`/`listen_tcp` matches need no arm for them.
- TLS options: `connect_tls_with(host, port, ca, cert, key, alpn, ms)`
  (`ca` `""` = system store; `cert`/`key` a client certificate, `""`
  for none; `alpn` like `"h2,http/1.1"`, `""` for none; `ms >= 0` bounds
  connect + handshake, then `ConnectFailed(110)`, 60 on macOS; 0 = no limit) and
  `listen_tls_with(host, port, cert, key, client_ca, require, alpn)`
  (`client_ca` `""` = no client certificates; `require` a bool; `alpn`
  server's preference order). After the handshake: `match tls_alpn(c) {
  NoProtocol => .., Protocol(name) => { ..; free(name); } }` and
  `tls_peer_verified(c)` (bool). A client the server refuses sees
  `Connected(c)` and then `Eof` (TLS 1.3). `start_tls(c, host, ca, cert, key,
  alpn, ms)` turns a plain conn into a TLS one (STARTTLS) and uses `c` up.
- Unix domain sockets: `connect_unix(path)` / `listen_unix(path)` give
  the same `connected`/`listened` enums and `conn`/`listener`;
  `listen_unix` replaces a stale socket file, `close_listener` leaves
  the file (`remove_file(path)`). Options: `set_nodelay(c, on)`,
  `set_keepalive(c, on)` return `bool`; `listen_tcp` already sets
  `SO_REUSEADDR`.
- `listen_inherited()` is the next listening socket that systemd (a `.socket` unit)
  started the program with, else `ListenFailed(2)`: then `listen_tcp`. The port stays
  open while a service restarts.
- Walk `entries(n)` with `match` (`NoEntry`, `Entry(name, rest)`) and
  `decreases n`, freeing each `name`.
- `make_dir(path)`, `remove_dir(path)` return `bool`.
- Update a file under a lock (reads and writes may alternate; each
  happens where the last ended):

```tygin
fn bump(path: &text) -> bool {
  match open_update(path) {
    OpenFailed(code) => false,
    Opened(f) => {
      var ok = lock_file(f, true);  // waits; try_lock_file does not
      let b = arr_new[T = u8](1, 0);
      match read_bytes(f, b, 0, 1) {
        ReadSome(k) => {
          if b[0] < 255 {
            b[0] = b[0] + 1;
          }
        }
        ReadEnd => {}
        ReadFailed(code) => {
          ok = false;
        }
      }
      ok = seek_file(f, 0) && write_bytes(f, b) && ok;
      free(b);
      ok = unlock_file(f) && ok;  // writes the buffer out, then unlocks
      close_file(f) && ok
    }
  }
}

fn main() {
  let p = f"/tmp/tygin_skill_lock_{process_id()}";
  println(bump(p) && bump(p));  // true: open_update creates the file
  match file_perms(p) {
    PermsFailed(code) => println(code),
    Perms(mode, uid, gid) => println(chmod(p, mode & 0o7777)),
  }
  remove_file(p);
  free(p);
}
```

### Processes and signals

```tygin
// Runs a command, reads its stdout through a pipe, waits for it.
fn main() {
  let argv = arr_new(3, "sh");  // &arr(str, n) or &arr(text, n), n >= 1 proved
  argv[1] = "-c";
  argv[2] = "echo hi; exit 2";
  match spawn_process(argv, Discard, Piped, Inherit) {  // Inherit | Discard | Piped
    SpawnFailed(code) => println(code),                 // the errno: 2 = no such program
    Spawned(p, i, o, e) => {
      free(i);  // NoPipe: stdin was not piped
      free(e);
      match o {
        PipeEnd(f) => {              // the only arm: stdout was Piped
          match read_line_from(f) {  // a pipe end is a plain file
            Eof => {}
            Line(t) => {
              println(t);  // hi
              free(t);
            }
          }
          close_file(f);
        }
      }
      println(wait_process(p));  // 2; uses p up (-s if signal s killed it)
    }
  }
  free(argv);
}
```

- A `process` must be waited for on every path (`process 'p' is never
  waited for`); `kill_process(p, SigTerm)` borrows it. Pipe ends are
  `file`s: closed with `close_file`, writes unbuffered (close the
  child's stdin to end its input), a write to a gone reader is `false`.
- `spawn_process_with(argv, env, dir, stdin, stdout, stderr)`: `env` an
  array of `"NAME=value"` (empty: inherit), `dir` a str/text (`""`:
  inherit).
- A child that both reads a lot and writes a lot: give its stdin pipe
  end to a task (`spawn feed(w);`) and read stdout in this one.
- Signals: `let sigs = watch_signals(SigTerm, SigInt);` is a
  `receiver[signal]` (not `SigKill`); use it in `select` (`s = recv(sigs)
  => { going = false; }`) and `close(sigs)` at the end. Signals are
  `SigHup`, `SigInt`, `SigQuit`, `SigKill`, `SigTerm`, `SigUsr1`,
  `SigUsr2`; a child can signal this program with `sh -c "kill -TERM
  $PPID"`.

### Binary files, locks, modes

- `import "std/files"`: `read_file(path, max)` -> `result[text, file_error]`.
- `write_bytes(f, b)`, `match read_bytes(f, b, i, j) { ReadSome(k) => ..,
  ReadEnd => .., ReadFailed(code) => .. }` with an `arr(u8)`; `seek_file(f,
  pos)`, `file_pos(f)`, `file_size(f)` (-1: none).
- `import "std/bytes"`: `put_u32le(b, at, x)` / `get_u32le(b, at)` on an
  `arr(u8)`, `text_u32le(t, at)` (offset proved), and for untrusted input `let
  (x, q) = next_u32le(t, p);` (`q` is `-1` past the end and stays so: test
  once; invariant `-1 <= p && p <= n`).
- `open_append(p)`, `open_update(p)` (read and write in place, no truncation),
  `open_new(p)` (fails with 17 if it exists) give `Opened(f)` /
  `OpenFailed(code)` too; `lock_file(f, exclusive)`, `try_lock_file`,
  `unlock_file(f)` (whole-file `flock`; unlock flushes); `file_perms(p)` gives
  `Perms(mode, uid, gid)`, `chmod(p, 0o644)` (mode proved in `0..0o7777`).
