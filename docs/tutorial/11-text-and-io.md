# 11. Text and I/O

**Goal:** build and take apart owned texts, format output with
`f"..."`, read input line by line, and work with files, directories,
arguments, the environment and TCP sockets.

A `str` is a literal: copied freely, never freed, never changed. Real
programs read lines, build messages and name files, and for that they
need strings they *own*. In Tygin that is `text(n)`: an owned, immutable
byte string of length `n`. Everything in this chapter that can fail
returns an enum, as in [chapter 10](10-errors.md), and every handle
(`file`, `conn`, `listener`) is linear, as in [chapter 5](05-ownership.md).

## `text(n)`: owned strings

A text behaves like an array of bytes:

- it is **linear**: free it, return it or pass it on, exactly once;
- `t: &text(n)` borrows, `t: text(n)` takes it, and `text` without a
  length means "some length";
- `len(t)` is `n`, and lengths flow through types: `concat` of a
  `text(n)` and a `text(m)` is a `text(n + m)`;
- `byte_at(t, i)` (or `t[i]`) is proved in bounds, and the checker knows
  the byte is in `0..255`;
- a `str` can be lent where a text is borrowed: `slug("Hello")`;
- texts are immutable: new ones come from `text_of`, `concat`,
  `append_byte`, `append_text`, `slice`, `int_to_text` and `f"..."`.

A slug maker, as used for blog URLs:

```tygin
// A URL slug: letters and digits are kept (lowercased), and every run of
// anything else becomes one '-'. "Hello, World 2024!" gives "hello-world-2024".
fn is_alnum(b: int) -> bool =
  (48 <= b && b <= 57) || (65 <= b && b <= 90) || (97 <= b && b <= 122)

fn lower(b: int) -> int
  requires 0 <= b && b <= 255
  ensures 0 <= result && result <= 255
= if 65 <= b && b <= 90 { b + 32 } else { b }

fn slug(t: &text(n)) -> text {
  var out = text_of("");
  var dash = false;  // a '-' is owed before the next letter
  for i in 0..n {
    let b = byte_at(t, i);  // proved: 0 <= i < n, and 0 <= b <= 255 is known
    if is_alnum(b) {
      if dash && len(out) > 0 {
        out = append_byte(out, 45);
      }
      dash = false;
      out = append_byte(out, lower(b));
    } else {
      dash = true;
    }
  }
  out
}

// 'checked': y + 1 may overflow, so it is tested at run time.
checked fn main() {
  let s = slug("Hello, World 2024!");
  println(s);
  let url = concat("/posts/", s);  // borrows both: text(7 + len(s))
  println(url);
  println(len(url));
  if len(s) >= 4 {
    let year = slice(s, len(s) - 4, len(s));
    match parse_int(year) {
      IsInt(y) => println(y + 1),
      NotInt => println("no year"),
    }
    free(year);
  }
  let same = text_eq(s, url);
  println(same);
  free(url);
  free(s);
}
```

```text
hello-world-2024
/posts/hello-world-2024
23
2025
false
```

- `append_byte(out, b)` uses up `out` and gives a text one byte longer,
  growing the buffer in place, so building a text in a loop is cheap. The
  byte must be proved in `0..255`; `lower`'s `ensures` says so.
- `concat("/posts/", s)` borrows both and gives a new text. A literal is
  lent as it is, with its length known and nothing to free.
- `slice(s, i, j)` copies bytes `i..j-1`, and needs `0 <= i <= j <=
  len(s)` proved. `slice(s, len(s) - 4, len(s))` is only allowed under
  `if len(s) >= 4`.
- `parse_int(t)` gives the built-in enum `maybe_int`: `IsInt(v)` or
  `NotInt`. `parse_float(t)` gives `IsFloat(x)` or `NotFloat`.
- `text_eq(a, b)` and `text_cmp(a, b)` compare texts at run time, also
  with a `str` (`text_eq(s, "hello")`), which `==` does not.

## Formatting with `f"..."`

An `f` before a string literal makes an interpolated text. Each
`{expr}` is replaced by the value, and an optional spec after `:` sets a
width (`{n:5}` pads on the left, `{name:<10}` on the right) and, for
floats, a precision (`{x:.2}`, or both: `{x:8.2}`):

```tygin
enum Status { Paid, Due }

type item {
  name: str,
  qty: int,
}

impl item {
  fn new_item(name: str, qty: int) -> item = item { name: name, qty: qty }
}

// One invoice row: name padded right to 10, numbers padded left.
fn row(name: str, qty: int, price: float) -> float {
  let total = to_float(qty) * price;
  println(f"{name:<10}{qty:4} x {price:8.2} = {total:9.2}");
  total
}

fn main() {
  var sum = 0.0;
  sum = sum + row("pens", 12, 1.25);
  sum = sum + row("paper", 3, 4.5);
  sum = sum + row("stapler", 1, 13.999);
  println(f"{"total":<10}{sum:27.2}");
  let st = Due;
  let it = new_item("ink", 2);
  println(f"status {st}, first item {it}, {{braces}}");
  let note = f"{sum:.1} for {3 + 13} items";  // an owned text
  println(len(note));
  println(note);
  free(note);
  free(it);
}
```

```text
pens        12 x     1.25 =     15.00
paper        3 x     4.50 =     13.50
stapler      1 x    14.00 =     14.00
total                           42.50
status Due, first item item { name: "ink", qty: 2 }, {braces}
17
42.5 for 16 items
```

- A hole may hold an int, a float, a bool, a str, a text (borrowed, not
  moved), an enum or a record whose fields can be shown. It may be any
  expression, even one with a string in it: `{"total":<10}`.
- `{{` and `}}` are literal braces.
- The result is an owned `text`. `println`, `print` and `write_text`
  take an f-text directly and free it after the call; anywhere else, bind
  it with `let` and free it like any text (`note` above).

## Reading lines

`read_line()` reads the next line of stdin (without its `'\n'`) and
gives the built-in enum `line`: `Eof` or `Line(t)` with an owned text.
So the end of the input must be handled, and every line freed:

```tygin
// Reads one temperature per line from stdin and prints a summary.
// Lines that are not numbers are reported and skipped.
// 'checked': the counters may overflow, so they are tested at run time.
checked fn main() {
  var count = 0;
  var sum = 0.0;
  var hi = 0.0;
  var lineno = 0;
  var going = true;
  while going {
    match read_line() {
      Eof => {
        going = false;
      }
      Line(t) => {
        lineno = lineno + 1;
        match parse_float(t) {
          IsFloat(x) => {
            if count == 0 || x > hi {
              hi = x;
            }
            count = count + 1;
            sum = sum + x;
          }
          NotFloat => println(f"line {lineno}: '{t}' is not a number"),
        }
        free(t);
      }
    }
  }
  if count > 0 {
    println(f"{count} readings, mean {sum / to_float(count):.1}, highest {hi}");
  } else {
    println("no readings");
  }
}
```

```text
$ printf '21.5\n19\nn/a\n23.25\n' | ./tygin run temps.tgn
line 3: 'n/a' is not a number
3 readings, mean 21.2, highest 23.25
```

The loop is the usual shape for input of unknown length: a `going` flag
and a `while` without `decreases` (input can go on forever). `read_int()`
and `read_byte()` read stdin too and can be mixed with `read_line()`.

## Files, directories, arguments, environment

A `file` is linear: it must be closed with `close_file(f)` exactly once.
Opening can fail, so `open_read(path)` and `open_write(path)` give the
enum `opened`: `OpenFailed(code)` with the `errno`, or `Opened(f)`. The
file exists only inside the `Opened` arm, so a failed open is always
handled.

```tygin
// Writes a small report into a fresh directory, lists the directory,
// reads one file back and cleans up. The base directory is the first
// argument, else $TMPDIR, else /tmp.
fn base_dir() -> text {
  if arg_count() > 1 {
    arg(1)
  } else {
    match get_env("TMPDIR") {
      Set(v) => v,
      Unset => text_of("/tmp"),
    }
  }
}

// Writes lines into a new file; false if anything failed.
fn write_report(path: &text(n), lines: nat) -> bool {
  match open_write(path) {
    OpenFailed(code) => {
      println(f"cannot write {path} (errno {code})");
      false
    }
    Opened(f) => {
      for i in 0..lines {
        write_text(f, f"line {i + 1}\n");  // buffered: no system call per line
      }
      close_file(f)  // flushes; false if a write failed
    }
  }
}

fn print_file(path: &text(n)) {
  match open_read(path) {
    OpenFailed(code) => println(f"cannot read {path} (errno {code})"),
    Opened(f) => {
      var going = true;
      while going {
        match read_line_from(f) {
          Eof => {
            going = false;
          }
          Line(t) => {
            println(f"  > {t}");
            free(t);
          }
        }
      }
      close_file(f);
    }
  }
}

fn show(l: &entries(n)) decreases n {
  match l {
    NoEntry => {}
    Entry(name, rest) => {
      println(f"  {name}");
      show(rest);
    }
  }
}

fn main() {
  let base = base_dir();
  let dir = f"{base}/report_{process_id()}";
  if make_dir(dir) {
    let a = f"{dir}/a.txt";
    let b = f"{dir}/b.txt";
    let ok = write_report(a, 2) && write_report(b, 3);
    println(f"written: {ok}");
    match list_dir(dir) {
      ListFailed(code) => println(f"cannot list (errno {code})"),
      Listed(names) => {
        show(names);
        free(names);
      }
    }
    print_file(b);
    remove_file(a);
    remove_file(b);
    remove_dir(dir);
    free(a);
    free(b);
  } else {
    println(f"cannot create {dir}");
  }
  free(dir);
  free(base);
}
```

```text
written: true
  a.txt
  b.txt
  > line 1
  > line 2
  > line 3
```

- **Buffered writes.** `write_text(f, x)` collects writes in an 8 KiB
  buffer per file. It goes out when full, at `flush(f)` and at
  `close_file(f)`, which returns `false` if any write failed. Call
  `flush` when someone else (another task or process) must see the
  bytes before you close. Since files are linear, every file is closed
  on every path, so nothing written is lost when the program ends
  normally.
- **Other opens.** Besides `open_read` and `open_write`,
  `open_append(path)` writes at the end (a log several processes share),
  `open_update(path)` reads and writes a file in place, and
  `open_new(path)` creates a file that must not exist yet (of two
  racing programs exactly one gets it). All give the same `opened`
  ([Appending, updating and new files](../language/text-and-files.md#appending-updating-and-new-files)).
- **Permissions and locks.** `file_perms(path)` gives the mode, owner
  and group, `chmod(path, 0o644)` sets the mode, and
  `lock_file(f, exclusive)`, `try_lock_file` and `unlock_file` take
  `flock` locks on an open file
  ([Permissions](../language/text-and-files.md#permissions-and-owner),
  [File locks](../language/text-and-files.md#file-locks)).
- **Directories.** `make_dir(path)` and `remove_dir(path)` return
  `bool`. `list_dir(path)` gives `ListFailed(code)` or `Listed(names)`,
  where `names` is an `entries(n)`: a linear list of owned texts
  ([chapter 8](08-lists-and-recursion.md)), sorted, freed with `free`.
- **Arguments.** `arg_count()` is at least 1 (argument 0 is the program).
  `arg(i)` returns an owned copy and needs `0 <= i < arg_count()`
  proved. Pass arguments after `--`:

  ```text
  $ ./tygin run report.tgn -- /nonexistent
  cannot create /nonexistent/report_3805717
  ```
- **Environment.** `get_env(name)` gives `Unset` or `Set(value)` with an
  owned text.
- **Paths** are a `str` or a borrowed text. An f-text used as a path
  must be bound first (`let dir = f"...";`), since only printing calls
  free temporaries.

## Sockets: an echo server

A TCP connection is a `conn`, a listening socket a `listener`; both are
linear (`close_conn`, `close_listener`), and every call that can fail
returns an enum: `listen_tcp` gives `Listening(l)` or
`ListenFailed(code)`, `accept` gives `Accepted(c)` or
`AcceptFailed(code)`, `connect_tcp` gives `Connected(c)` or
`ConnectFailed(code)`. `read_line_from(c)` works on connections as on
files.

A server handles each connection in its own *task*, started with
`spawn` ([chapter 14](14-concurrency.md) covers tasks and channels in
full). The connection moves into the task, which closes it:

```tygin
// An echo server: each connection gets its own task, which answers
// every line it reads until the client closes its side.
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

// A client: sends its name, prints the answer, reports back to main.
fn client(port: int, name: str, done: sender[int])
  requires 1 <= port && port <= 65535
{
  match connect_tcp("127.0.0.1", port) {
    ConnectFailed(code) => println(f"{name}: connect failed ({code})"),
    Connected(c) => {
      write_text(c, f"hello from {name}\n");
      match read_line_from(c) {
        Eof => println(f"{name}: no answer"),
        Line(t) => {
          println(t);
          free(t);
        }
      }
      close_conn(c);
    }
  }
  send(done, 1);
  close(done);
}

// 'checked': the sum of two messages is tested at run time.
checked fn main() {
  match listen_tcp("127.0.0.1", 0) {  // port 0: the system picks a free one
    ListenFailed(code) => println(f"cannot listen ({code})"),
    Listening(l) => {
      let port = local_port(l);
      if port >= 1 {
        let (tx, rx) = channel[T = int](2);
        spawn client(port, "ana", clone(tx));
        spawn client(port, "bo", tx);
        for i in 0..2 {
          match accept(l) {
            AcceptFailed(code) => println(f"accept failed ({code})"),
            Accepted(c) => {
              spawn serve(c);
            }
          }
        }
        let finished = recv(rx) + recv(rx);
        println(f"{finished} clients done");
        close(rx);
      }
      close_listener(l);
    }
  }
}
```

```text
echo: hello from ana
echo: hello from bo
2 clients done
```

(The two echo lines may come in either order: the clients run at the
same time.)

- Listening on port 0 lets the system pick a free port; `local_port(l)`
  says which. `connect_tcp` needs the port proved in `1..65535`, hence
  the `if port >= 1`.
- In a program with tasks, sockets are non-blocking: a task waiting to
  read parks, and its worker thread runs other tasks, so a few threads
  serve many connections.
- `write_text(c, x)` on a connection sends everything at once (no
  buffering); build the message with `f"..."` and send it in one call.
- `read_text(c, max)` reads whatever has arrived, as `Data(t)` with
  `1 <= len(t) <= max` known, or `Closed`.

The same `conn` and `listener` come from other kinds of socket, so
everything above works on them unchanged: `listen_unix(path)` and
`connect_unix(path)` for a Unix domain socket named by a path, and
`connect_tls(host, port)` and `listen_tls(host, port, cert, key)` for
TLS through the system's OpenSSL (`connect_tls_with` and
`listen_tls_with` add a CA file, client certificates and ALPN).
`set_nodelay(c, on)` and `set_keepalive(c, on)` set TCP options; UDP
has its own `udp` handle. See [Networking](../language/network.md).

## Running other programs

`spawn_process(argv, stdin, stdout, stderr)` starts a program; each
stream is `Inherit`, `Discard` or `Piped`, and a piped one comes back as
an ordinary `file`. The child is a linear `process`, so it must be
waited for exactly once with `wait_process`, which gives its exit
status:

```tygin
fn main() {
  let argv = arr_new(3, "sh");
  argv[1] = "-c";
  argv[2] = "echo hello; exit 3";
  match spawn_process(argv, Discard, Piped, Inherit) {
    SpawnFailed(code) => println(f"cannot run sh ({code})"),
    Spawned(p, i, o, e) => {
      free(i);
      free(e);
      match o {
        PipeEnd(f) => {
          match read_line_from(f) {
            Eof => println("no output"),
            Line(t) => {
              println(f"sh said '{t}'");
              free(t);
            }
          }
          close_file(f);
        }
      }
      println(wait_process(p));
    }
  }
  free(argv);
}
```

```text
sh said 'hello'
3
```

The indices of `Spawned` say which streams were piped, so the match on
`o` needs only the `PipeEnd` arm, and `free(i)` drops the stdin that
was not. `kill_process(p, SigTerm)` sends a signal, and
`watch_signals(SigTerm, SigInt)` turns signals sent *to this program*
into messages ([chapter 14](14-concurrency.md)). See
[Child processes and signals](../language/processes.md).

## When it goes wrong

A text that nobody owns:

```
let url = concat(int_to_text(2024), s);
```

```text
error: this temporary text would be leaked; bind it with 'let' first
  --> slug.tgn:33:20
   |
33 |   let url = concat(int_to_text(2024), s);
   |                    ^
  = it is only borrowed here, so nothing would free it
  = write 'let tmp = int_to_text(2024);' before this statement, use 'tmp' here, and 'free(tmp);' after its last use (a result needed later is bound before that: 'let r = ...; free(tmp); r')
```

`concat` borrows its arguments, so the new text from `int_to_text` would
never be freed. Bind it, pass it, free it.

A slice that may not fit:

```text
error: slice bounds may be out of range
  --> slug.tgn:38:14
   |
38 |   let year = slice(s, len(s) - 4, len(s));
   |              ^
  = slice(t, i, j) needs 0 <= i <= j <= len(t); 's' has length len(s)
  = cannot prove: 0 <= len(s) - 4 && len(s) - 4 <= len(s) && len(s) <= len(s)
  = counterexample: len(s) = 0
```

The slug may be shorter than 4 bytes. Test `len(s) >= 4` first.

A file opened but not closed on one path:

```text
error: file 'f' is never closed
  --> first_line.tgn:4:12
  |
4 |     Opened(f) => {
  |            ^
  = files are linear: call close_file(f), return it, or pass it on before it goes out of scope
```

## Exercises

1. Write `words(t: &text(n)) -> (k: int)`, the number of runs of
   non-space bytes, with `0 <= k <= n` proved, and print each stdin line
   with its word count in a column of width 3.
2. Write `repeat(s: &text(n), k: nat) -> text(n * k)`.
3. Copy stdin into the file named by the first argument, numbering the
   lines as `   1: ...`, and report how many lines were written (or that
   a write failed).

<details><summary>Solution</summary>

```tygin
// The number of words (runs of bytes other than space) in a text.
fn words(t: &text(n)) -> (k: int) ensures 0 <= k && k <= n {
  var k = 0;
  var inside = false;
  for i in 0..n invariant 0 <= k && k <= i {
    if byte_at(t, i) == 32 {
      inside = false;
    } else {
      if !inside {
        k = k + 1;
      }
      inside = true;
    }
  }
  k
}

fn main() {
  var going = true;
  while going {
    match read_line() {
      Eof => {
        going = false;
      }
      Line(t) => {
        println(f"{words(t):3} | {t}");
        free(t);
      }
    }
  }
}
```

```text
$ printf 'the quick  brown fox\n\n  jumps\n' | ./tygin run words.tgn
  4 | the quick  brown fox
  0 | 
  1 |   jumps
```

</details>

<details><summary>Solution</summary>

`append_text(r, s)` uses up `r` and borrows `s`; the invariant tracks
the length.

```tygin
// k copies of s, one after another: the length is proved.
fn repeat(s: &text(n), k: nat) -> text(n * k) {
  var r = text_of("");
  for i in 0..k invariant len(r) == n * i {
    r = append_text(r, s);
  }
  r
}

fn main() {
  let r = repeat("ab-", 4);
  assert len(r) == 12;
  println(r);  // ab-ab-ab-ab-
  free(r);
}
```

</details>

<details><summary>Solution</summary>

```tygin
// Copies stdin into the file named by the first argument, numbering lines.
// 'checked': the counters may overflow, so they are tested at run time.
checked fn main() {
  if arg_count() < 2 {
    println("usage: number FILE");
  } else {
    let path = arg(1);
    match open_write(path) {
      OpenFailed(code) => println(f"cannot open {path} (errno {code})"),
      Opened(f) => {
        var i = 0;
        var going = true;
        while going {
          match read_line() {
            Eof => {
              going = false;
            }
            Line(t) => {
              i = i + 1;
              write_text(f, f"{i:4}: {t}\n");
              free(t);
            }
          }
        }
        if close_file(f) {
          println(f"{i} lines written");
        } else {
          println("write failed");
        }
      }
    }
    free(path);
  }
}
```

</details>

## What's next

[Chapter 12](12-collections-and-std.md) brings the standard library:
growable vectors, maps, sets, queues and JSON.

Reference: [Texts and files](../language/text-and-files.md),
[Text tools, paths and arguments](../language/text-tools.md) (ready-made
searching, splitting and option parsing),
[Networking](../language/network.md), [Floats](../language/floats.md)
(`parse_float`, how floats print).
