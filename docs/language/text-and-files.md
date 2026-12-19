# Texts and files

A `str` is a literal: copied freely, never freed, and it cannot grow.
It can be lent wherever a text is only read
([below](#a-str-where-a-text-is-borrowed)). Programs that read lines, build output or name files need strings they
own. That is `text(n)`: an owned, immutable byte string of length `n`.
Files are `file` handles, and operations that can fail give back enums
the program must match on. TCP sockets are the same kind of handle
([Networking](network.md)).

## `text(n)`

`text(n)` works like an array of `n` bytes ([Arrays](arrays.md)):

- it is **linear**: every text must be freed with `free(t)`, returned,
  stored or passed on exactly once (`text 't' is never freed`);
- a parameter `t: &text(n)` **borrows** it, `t: text(n)` takes it, and a
  plain `text` (no length) means "a text of some length";
- `len(t)` is `n`, so lengths are indices that flow through types
  (`concat` of a `text(n)` and a `text(m)` is a `text(n + m)`);
- byte reads are **proved in bounds**: `byte_at(t, i)` (or `t[i]`) needs
  `0 <= i < n`, and gives an int the checker knows is in `0..255`;
- a `var` can hold a text, records and enum payloads can hold texts
  (`type person(n) { name: text(n), age: int }`; contracts and invariants then
  name the bytes, [Records](records.md#the-bytes-of-a-text-field)), and texts can be sent
  over channels (`channel[T = text](4)`), which moves them.

Texts are immutable: `t[i] = v` is an error. A new text comes from one
of these:

| Built-in | Result | Notes |
|---|---|---|
| `text_of(s)` | `text(k)` | a copy of the str `s`; for a literal, `k` and every byte are known statically |
| `concat(a, b)` | `text(n + m)` | borrows both |
| `append_text(a, b)` | `text(n + m)` | uses up `a` and grows its buffer in place; borrows `b` |
| `append_byte(a, b)` | `text(n + 1)` | uses up `a`; `b` must be proved in `0..255`; the new byte is known |
| `slice(t, i, j)` | `text(j - i)` | a copy of bytes `i..j-1`; needs `0 <= i <= j <= n`; byte `k` is known to be `t[i + k]` (the same built-in slices arrays, see [Arrays](arrays.md#slices)) |
| `int_to_text(x)` | `text(k)` | decimal digits, `1 <= k <= 20` |
| `read_line()`, `read_line_from(f)` | `line` | see below |

Searching, trimming, splitting, joining, replacing and ASCII case are in
[`std/text`](text-tools.md).

These read texts without using them up:

| Built-in | Result |
|---|---|
| `len(t)` | `n` |
| `byte_at(t, i)`, `t[i]` | the byte, in `0..255` |
| `text_eq(a, b)` | `bool`: same bytes (true only if `n == m`) |
| `text_cmp(a, b)` | `-1`, `0` or `1`: byte-wise order, a prefix first |
| `a == b`, `a != b`, `a < b`, `a <= b`, ... | the same comparisons as operators (both borrowed: names, fields or elements); texts have `Eq`, `Ord` and `Show`, so they are keys of a `map` and elements of a `set` ([Collections](collections.md)) |
| `parse_float(t)` | `maybe_float`: `IsFloat(value)` or `NotFloat`, for a number filling the whole text: decimal, C99 hex (`0x1.8p3`), `inf`/`infinity`/`nan` in any case ([Floats](floats.md)) |
| `float_to_text(x)` | `text` (length `>= 1`): the digits `print` writes for a float |
| `parse_f32(t)`, `f32_to_text(x)` | the same for an `f32`: `maybe_f32` (`IsF32(value)` or `NotF32`), read straight into the nearest f32; the digits `print` writes for the f32 ([f32](floats.md#f32-32-bit-floats)) |
| `parse_u64(t)`, `u64_to_text(x)` | `maybe_u64`: `IsU64(value)` for decimal digits only, up to `2^64 - 1` (no sign, no spaces), else `NotU64` ([u64](overflow.md#u64-unsigned-64-bit-integers)); an owned `text` of 1 to 20 digits |
| `f"... {x} ..."` | `text`: interpolation, see [Formatting](#formatting-f) |
| `parse_int(t)` | `maybe_int`: `IsInt(value)` for an optional sign and decimal digits in int64 range, else `NotInt` |
| `print(t)`, `println(t)` | prints the bytes |

`append_byte` and `append_text` make building a text in a loop cheap:
the old text is used up, so its buffer can be reused, and the loop
invariant can track the length.

```tygin
// The bytes of t in reverse order.
fn reverse(t: &text(n)) -> text(n) {
  var r = text_of("");
  var i = n;
  while i > 0 invariant 0 <= i && i <= n && len(r) == n - i decreases i {
    i = i - 1;
    r = append_byte(r, byte_at(t, i));
  }
  r
}

fn main() {
  let hello = text_of("hello");
  assert hello[1] == 101;  // the bytes of a literal are known
  let r = reverse(hello);
  let both = concat(hello, r);
  println(both);
  let mid = slice(both, 3, 7);  // proved: 0 <= 3 <= 7 <= 10
  println(mid);
  match parse_int(mid) {
    IsInt(v) => println(v),
    NotInt => println("not a number"),
  }
  free(mid);
  free(both);
  free(r);
  free(hello);
}
```

In `requires`, `ensures` and invariants, `len(t)` and `t[i]` work as for
int arrays, and `n` names the length of a `t: &text(n)`. The checker
knows the contents of literals (`text_of("ab")`, or `"ab"` lent to a
parameter), of `append_byte` results and
of a `slice` (byte `k` of `slice(t, i, j)` is `t[i + k]`); `concat` and
the others give texts whose length is known but whose bytes are not.

## Strings over several lines

A `"..."` string ends on its line and needs a backslash for each quote.
Between `"""` quotes a literal may hold quotes and line breaks: it is for
SQL, JSON, usage texts and the expected output of tests.

```tygin
const USAGE = """
  usage: tool NAME [COUNT]

    NAME    who to greet
    COUNT   how many times
  """

fn main() {
  println(USAGE);
  println("""{"sku": "PEN", "units": 8}""");  // on one line: no backslashes
  println("""say "hi"""");                     // the last three quotes close
}
```

See [`examples/block_strings.tgn`](../../examples/block_strings.tgn).

- **On one line** the value is the text between the quotes. A run of one
  or two quotes is ordinary text; a run of three or more ends the literal and
  its **last three** are the closing ones (`"""say "hi""""` is `say "hi"`).
  For three quotes inside, write `\"""`.
- **Over several lines** the opening `"""` ends its line and the closing
  one stands alone on its line. The value is the lines between them, joined
  by line breaks, so the **last line break is not part of it**: leave an
  empty line at the end, or write `\n`, for one.
- **Indentation:** the spaces or tabs before the closing `"""` are removed
  from every line, so the text sits at any depth of the code and the
  closing quotes set what is removed. A line that does not begin with
  exactly them is an error that points at the line (a tab is not spaces); a
  line of only spaces that is shorter is empty. Trailing spaces are part of
  the value.
- **Escapes** are the ones of `"..."`: `\n \t \r \" \\`, and an unknown
  one is an error. They are replaced after the indentation is removed, so
  `\t` at the start of a line is a tab in the value, not indentation. A
  `\` at the end of a line joins it with the next one (the next line's
  indentation is removed): `a \` and `b` make `a b`. There is no raw form.
- **Windows files:** a line that ends in `\r\n` gives `\n`, so the value does
  not depend on how git checked out the file. Write `\r` where it is meant.
- **`f"""`** has holes and `{{` `}}` as `f"..."`; a hole opens and closes on
  one line. JSON with holes needs doubled braces:
  `f"""{{"units": {n}}}"""`.
- The result is a `str` (or an owned `text` with `f`) like any other, with
  its length and bytes known to the checker as for `"..."`: it may be a
  `const` or lent where a `&text` is read. `import`, `link` and the C names of
  `extern` keep to `"..."`. `tygin fmt` keeps the form and indents the
  block with the code around it; it never changes a `"..."` into a `"""`.

## A `str` where a text is borrowed

An argument for a `&text` parameter may be a `str`. It is lent as a
text, without a copy and with nothing to free:

```tygin
fn spaces(t: &text(n)) -> (r: nat)
  ensures r <= n
{
  var k: nat = 0;
  for i in 0..n invariant k <= i {
    if t[i] == 32 {
      k = k + 1;
    }
  }
  k
}

fn verb(t: &text(4)) -> int = t[0]

fn main() {
  println(spaces("a b c"));  // 2
  println(verb("GET "));     // the length of a literal is known: 4
  let method = text_of("PUT");
  println(text_eq(method, "PUT"));  // the built-ins take one too
  let line = concat(method, " /");
  println(line);
  free(line);
  free(method);
  let words = "one two";
  println(spaces(words));  // a str variable: measured at the call
}
```

- This holds for every parameter written `&text` or `&text(n)`: of your
  functions, the standard library, methods and trait functions, function
  values, `extern fn`s, and of the built-ins that borrow a text
  (`text_eq`, `text_cmp`, `concat`, the second argument of
  `append_text`, `byte_at`, `slice`, `parse_int`, ...). `len(s)` is the
  number of bytes.
- **Of a literal** (or a [constant](basics.md#constants)) the checker
  knows the length and the bytes, as after `text_of`.
- **Of another `str`**, in a variable, a field or a parameter, it knows
  nothing but that the length is not negative. The bytes are counted at
  each call, and two readings are not known to agree:
  `slice(s, 0, len(s))` is an error for a variable `s`. Pass `s` to a
  function with a `t: &text(n)`, where `n` is one length throughout.
- **An owned text needs an owner:** for a `text` parameter, a field or a
  collection that keeps the value, write `text_of("x")`.
- **In a generic function** a `&T` parameter takes a `str` as a `str`. So
  a lookup by key in a `map` with texts as keys needs a text:
  `let k = text_of("ada"); map_has(m, k)`.
- `==` and `<` do not compare a `str`: write `text_eq(t, "GET")`.

A part of a text is lent the same way, `text_find(t[c + 1..len(t)], ",")`,
and `let line = &lines[i];` names one that something else owns: see
[Lending a part](arrays.md#lending-a-part-aij). More in
[`examples/borrowed_slices.tgn`](../../examples/borrowed_slices.tgn).

## Formatting: `f"..."`

An `f` directly before a string literal makes an interpolated text: each
`{expr}` is replaced by the value, and the result is an owned `text`
(length `>= 0`, not tracked) that you free like any other.

```tygin
// 'checked': price * 2 may overflow, so it is tested at run time.
checked fn show(name: &text(n), price: int, ratio: float) -> text =
  f"{name}: {price} at {ratio:.2} ({price * 2:6}|{name:<8}|)"

fn main() {
  let t = show("pen", 3, 0.256);
  println(t);  // pen: 3 at 0.26 (     6|pen     |)
  free(t);
  println(f"{{literal}} braces, {1 + 2} sum, state {true}");  // no leak
}
```

- **Holes** hold any expression, including one with strings and braces
  (`{f(x, "}")}`). A hole may be an int or nat, a float, a bool, a str, a
  text (a variable or a field: borrowed, not moved), an enum without
  payloads (its variant name, like `print`), or a record or an enum with
  payloads whose fields can all be shown (borrowed; the text is the one
  `print` writes, such as `pt { x: 1, y: 2 }`, see
  [Enums](enums.md#equality-and-printing)). Arrays and values holding
  files, connections or functions are errors ("... not every part of it
  has print"); a linear value that is not a name would be leaked and is
  rejected.
- **Escapes:** `{{` and `}}` are literal braces; `\n`, `\t`, `\r`,
  `\"`, `\\` as in other strings (no `\0`: literals are C strings). An
  unterminated `{`, a single `}`, an empty hole and an unknown escape
  are errors. A literal stays on one line; for several lines write it
  between `"""` quotes ([above](#strings-over-several-lines)).
- **Specs** follow a `:` in the hole: a width (`{n:5}` pads on the left to
  5 bytes, `{name:<8}` pads on the right) and, for floats, a precision
  (`{x:.3}`, as C's `%.3f`; at most 100). Without a precision a float
  shows its shortest round-trip digits, as `print`.
- **Printing directly:** `print`, `println`, `write_text` and `send_to`
  take an f-text as a temporary and free it after the call, so
  `println(f"total {n}")` needs no `let`. The same goes for any call
  that returns a text: `println(int_to_text(x))`, `write_text(f,
  bytes_to_text(b))`. Anywhere else a temporary text is a leak, so it
  must be bound with `let` (or returned) and freed:
  `open_read(f"{dir}/x")` is rejected ("this temporary text would be
  leaked"); bind it first.

See [`examples/format.tgn`](../../examples/format.tgn).

## Lines: `read_line`

`read_line()` reads the next line of stdin. Its result is the built-in
enum

```
enum line { Eof, Line(t: text) }
```

so a program must handle the end of the input, and a line it gets is an
owned text without the `'\n'`. The last line counts even if the input
does not end with a newline. Lines are split at `'\n'` only (a `'\r'`
stays in the text).

```tygin
// 'checked': the counters have no bound, so '+' is tested at run time.
checked fn main() {
  var count = 0;
  var bytes = 0;
  var going = true;
  while going {
    match read_line() {
      Eof => {
        going = false;
      }
      Line(t) => {
        count = count + 1;
        bytes = bytes + len(t);
        free(t);
      }
    }
  }
  print(count);
  print(" lines, ");
  print(bytes);
  println(" bytes");
}
```

`read_line` shares stdin with `read_int` and `read_byte`, so they can be
mixed. In a program with tasks a task waiting for a line parks on the
runtime's poller instead of holding up its worker, and a line is taken
from the input buffer whole once its newline has arrived, so tasks that
read lines at the same time each get whole lines (only a line longer
than the 4 KiB buffer is taken in parts).

## Files

A `file` is an open file descriptor. It is linear: it must be closed
with `close_file(f)` exactly once (`file 'f' is never closed`), and
reading or writing borrows it. Opening can fail, so it gives back an
enum:

```
enum opened { OpenFailed(code: int), Opened(f: file) }
```

`code` is the `errno` of the failed `open` (2 for a missing file). A
`match` must cover `OpenFailed`, or use `_`, so a failed open is always
handled, and the file exists only inside the `Opened` arm.

| Built-in | Result | Notes |
|---|---|---|
| `open_read(path)` | `opened` | `path` is a str or a (borrowed) text |
| `open_write(path)` | `opened` | creates the file or truncates it (mode 0666 before the umask) |
| `open_append(path)` | `opened` | for writing at the end: creates the file if it is missing, keeps what is there, and every write goes after the end ([below](#appending-updating-and-new-files)) |
| `open_update(path)` | `opened` | for reading and writing: creates the file if it is missing, never truncates it |
| `open_new(path)` | `opened` | for reading and writing a file that must not exist yet: `OpenFailed(17)` (`EEXIST`) if it does |
| `read_line_from(f)` | `line` | like `read_line`, buffered per file |
| `read_text(f, max)` | `chunk(max)` | the next bytes of a file (`Data(t)`, `1 <= len(t) <= max`; `Closed` at the end), for any data; bytes buffered by `read_line_from` come first |
| `read_bytes(f, a, i, j)` | `bytes_read(j - i)` | one read into `a[i..j]` of an `arr(u8)`, see [below](#bytes-and-positions) |
| `write_bytes(f, a)`, `write_bytes(f, a, i, j)` | `bool` | like `write_text`, for an `arr(u8)` or its part `a[i..j]` |
| `seek_file(f, pos)` | `bool` | goes to byte `pos` of the file |
| `file_pos(f)`, `file_size(f)` | `int` | where the next read or write happens; the size now; `-1` if there is none |
| `write_text(f, x)` | `bool` | writes the str or text `x` into the file's buffer; `false` if a write failed |
| `flush(f)` | `bool` | writes the buffer out now; `false` if a write failed |
| `close_file(f)` | `bool` | flushes, then uses up `f`; `false` if a write or `close` failed |
| `remove_file(path)` | `bool` | deletes a file |
| `process_id()` | `int` | the process id (`>= 1`), for names of temporary files |

Errors are values, never runtime checks: a failed open is `OpenFailed`,
a failed read ends the lines (`Eof`) or the data (`Closed`), and a
failed write or close returns `false`. `read_bytes` tells a failed read
from the end, also after `Eof` or `Closed`.

### Buffered writes

`write_text` on a file collects small writes in an 8 KiB buffer, which
goes out when it fills, at `flush(f)` and at `close_file(f)`; a write of
8 KiB or more goes straight out. Since a file is linear, every file a
verified program opens is closed on every path, so nothing written is
lost when the program ends normally. Call `flush(f)` when another reader
(another task, another process, a later `open_read` of the same path)
must see the bytes before the file is closed.

A failed write is reported by the call that made the write happen: a
buffered `write_text` returns `true`, and the error shows at the
`write_text` that fills the buffer, at `flush` or at `close_file`. Once
a write failed, every later `write_text`, `flush` and `close_file` on
that file returns `false`.

A program stopped by a runtime error (a deadlock, a `recv` with no
senders left, bad `read_int` input, a failed runtime check in a
`checked fn`, a stack overflow) does not close its files, so bytes still
in their buffers are lost (stdout is still flushed on those paths, except
after a stack overflow).

```tygin
fn main() {
  let id = int_to_text(process_id());
  let path = concat("/tmp/tygin_doc_", id);
  match open_write(path) {
    OpenFailed(code) => println(code),
    Opened(f) => {
      write_text(f, "first\nsecond\n");
      close_file(f);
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
            println(t);
            free(t);
          }
        }
      }
      close_file(f);
    }
  }
  remove_file(path);
  free(path);
  free(id);
}
```

A record or payload may hold a file; freeing the record closes it.

In a program with tasks, files are opened with `O_NONBLOCK`, so a read
from a pipe or FIFO that has no data yet, or a write into a full one,
parks the task on the poller and its worker runs other tasks. Regular
files are always "ready" to the kernel: their reads and writes may
block the worker for the duration of the disk access.

### Bytes and positions

`read_bytes` and `write_bytes` move bytes between a file (or a `conn`)
and an `arr(u8, n)` without a text in between. A write needs
`0 <= i <= j <= n`. A read needs `0 <= i < j <= n` and gives

```
enum bytes_read(max: int) { ReadFailed(code: int), ReadEnd, ReadSome(count: int(n)) where 1 <= n && n <= max }
```

- `ReadSome(k)`: `k` bytes are now in `a[i..i + k]`. Like `read_text`
  it is one read, so `k` may be less than there was room for (a pipe, a
  connection, the last piece of a file); `read_full` of
  [`std/files`](#whole-files-stdfiles) reads on until the part is full.
- `ReadEnd`: the end of the file, or the peer closed the connection.
- `ReadFailed(code)`: the errno, such as 21 for a directory.

The end and an error stick: later reads say the same until a
`seek_file`. A read changes the array, so the checker forgets what
`a[i..j]` held, in loops and in callers too; the elements outside
`a[i..j]` are known to stay, and the invariant of a record that holds the
array is proved again. Small reads go through the file's 4 KiB read
buffer, so reading a file number by number is not one system call each.

`seek_file(f, pos)` takes a position from the start of the file (`pos >= 0`
is proved) and works in both directions. Before it moves, what was
written goes out at the old place; what was read ahead is dropped. It
returns `false` if that write failed or if `f` has no positions (a pipe, a
terminal). A seek past the end is allowed: a read there gives `ReadEnd`,
and a write leaves a gap of zeros. `file_pos(f)` and `file_size(f)` count
what is still in the buffers, and `-1` stands for "none": a pipe has no
position, and only regular files have a size. To go to the end, seek to
`file_size(f)` after testing it.

```tygin
// Writes the squares below n, with their count in front: it is filled
// in at the end.
fn write_squares(f: &file, n: u8) -> bool {
  let b = arr_new[T = u8](1, 0);
  var ok = write_bytes(f, b);
  var count = 0;
  for i in 0..n {
    if i < 16 {
      b[0] = i * i;
      ok = write_bytes(f, b) && ok;
      count = count + 1;
    }
  }
  b[0] = count;
  ok = seek_file(f, 0) && write_bytes(f, b) && ok;
  free(b);
  ok
}

fn main() {
  let path = f"/tmp/tygin_doc_bytes_{process_id()}";
  match open_write(path) {
    OpenFailed(code) => println(code),
    Opened(f) => {
      println(write_squares(f, 10));  // true
      println(file_size(f));          // 11
      close_file(f);
    }
  }
  match open_read(path) {
    OpenFailed(code) => println(code),
    Opened(f) => {
      let b = arr_new[T = u8](100, 7);
      match read_bytes(f, b, 10, 100) {
        ReadSome(k) => println(f"{k} bytes, {b[10]} squares, the last is {b[9 + k]}"),
        ReadEnd => println("empty"),
        ReadFailed(code) => println(f"errno {code}"),
      }
      assert b[9] == 7;  // outside the part that was read
      free(b);
      close_file(f);
    }
  }
  remove_file(path);
  free(path);
}
```

### Appending, updating and new files

All five opens give the same `opened`, so a file is a `file` whatever
its mode:

- `open_append(path)` (`O_APPEND`) writes every buffered piece at the
  end of the file as it is when the piece goes out, so several processes
  appending to one log do not overwrite each other (a piece is one
  `write`: up to the 8 KiB buffer). It cannot read, and a `seek_file`
  does not move where writes go.
- `open_update(path)` (`O_RDWR | O_CREAT`) reads and writes one file
  from position 0, keeping its contents: change a few bytes with
  `seek_file` and `write_bytes`, or read a header and rewrite it. Reads
  and writes may follow each other without a seek: before a read what
  was written goes out, and before a write the bytes read ahead into the
  buffer are given back, so each one happens where the last one ended,
  as in the program.
- `open_new(path)` (`O_RDWR | O_CREAT | O_EXCL`) is `open_update` for a
  file that must not exist yet: of two processes that race to create
  the same path, exactly one gets `Opened`, the other `OpenFailed(17)`.
  A lock file or a temporary file with a guessed name is made this way.

A write past the end of a file opened for update grows it; nothing
shrinks a file except `open_write`.

### Whole files: `std/files`

`import "std/files"` reads a file up to a limit and says what went
wrong:

| Function | Result |
|---|---|
| `read_file(path, max)` | `result[text, file_error]`: the bytes as a text, `len(t) <= max` known |
| `read_file_bytes(path, max)` | the same as an `arr(u8)` (one copy more) |
| `read_rest(f, max)` | what is left of an open file, as a text |
| `read_full(f, b, i, j)` | `(k, code)`: fills `b[i..j]` unless the file ends first; `k < j - i` with `code == 0` is the end, else `code` is the errno |

```
enum file_error { FileNotOpened(code: int), FileTooBig, FileNotRead(code: int) }
```

At most `max + 1` bytes are read, so a file that never ends (`/dev/zero`)
is `FileTooBig`. The size of the file is not asked for, so pipes and
files in `/proc` work too.

### Numbers as bytes: `std/bytes`

`import "std/bytes"` has the fixed-width numbers of binary formats:

| Function | Meaning |
|---|---|
| `put_u32le(b, at, x)` | writes `x` into `b[at..at + 4]` of an `arr(u8, n)` |
| `get_u32le(b, at)` | reads it from an `arr(u8, n)` |
| `text_u32le(t, at)` | reads it from a `text(n)` |
| `next_u32le(t, p)` | `(x, q)`: reads it from untrusted input at `p`, and the position after it, or `-1` |

The same four exist for `u16`, `u32`, `u64`, `i16`, `i32` and `i64` (any
`int`) with `le` (little-endian) or `be` (big-endian), and for `f32le`
and `f64le`. `next_u8(t, p)` reads a byte and `next_skip(t, p, k)` steps
over `k`.

For `put`, `get` and `text` the place is proved: `0 <= at && at + 4 <= n`.
Contracts name the number in the contents `s` at `at` by a spec fn:
`le16(s, at)`, `le32`, `le64`, `be16`, `be32`, `be64`, for signed numbers
`wrap_i16(le16(s, at))`, `wrap_i32(..)` and `signed64(..)`, for floats
`f32_from_bits(le32(s, at))` and `float_from_bits(le64(s, at))`. A put
states that the number is there and that every other byte is what it
was, a get that it returns that number. So a get after a put gives the
value back, also after puts elsewhere. Floats come back equal, or NaN for
NaN; that every bit of a NaN survives is tested, not proved.

The `next_` functions take any position in `-1..n`. Past the end they
give 0 and `-1`, and `-1` stays `-1`, so a parser reads a group of fields
and then tests once:

```tygin
import "std/bytes"

// Prints the width and height in the first bytes of a PNG file.
fn print_size(t: &text(n)) {
  let (magic, p1) = next_u64be(t, 0);
  let p2 = next_skip(t, p1, 8);  // the length and name of the first chunk
  let (w, p3) = next_u32be(t, p2);
  let (h, p4) = next_u32be(t, p3);
  if p4 < 0 || magic != 0x8950_4e47_0d0a_1a0a {
    println("not a PNG file");
  } else {
    println(f"{w} x {h}");
  }
}

fn main() {
  let b = arr_new[T = u8](24, 0);
  put_u64be(b, 0, 0x8950_4e47_0d0a_1a0a);
  put_u32be(b, 16, 640);
  put_u32be(b, 20, 480);
  let w = get_u32be(b, 16);
  assert w == 640;  // the put at 20 did not touch it
  let t = bytes_to_text(b);
  print_size(t);  // 640 x 480
  let cut = slice(t, 0, 23);
  print_size(cut);  // not a PNG file
  free(cut);
  free(t);
  free(b);
}
```

In a loop, `-1 <= p && p <= n` belongs in the invariant. In the compiled
program each put and get is one load or store (with a byte swap for the
other byte order).
See [`examples/bytes.tgn`](../../examples/bytes.tgn), and
[`apps/mesh_stl.tgn`](../../apps/mesh_stl.tgn) for a whole file format.

## Directories

| Built-in | Result | Notes |
|---|---|---|
| `list_dir(path)` | `listing` | the names in a directory, sorted byte-wise, without `.` and `..` |
| `make_dir(path)` | `bool` | creates a directory (mode 0777 before the umask); `false` if it failed |
| `remove_dir(path)` | `bool` | removes an empty directory |

```
enum listing { ListFailed(code: int), Listed(e: entries) }
enum entries(n: nat) { NoEntry where n == 0, Entry(name: text, rest: entries(m)) where n == m + 1 }
```

`entries` is a linear list ([Recursive enums](recursive-types.md)) whose
index is its length, so a recursive walk proves it terminates with
`decreases n`, and every name in it is an owned text to free:

```tygin
// 'checked': a list has no largest length, so '+' is tested at run time.
checked fn show(l: entries(n)) -> int(n) decreases n =
  match l {
    NoEntry => 0,
    Entry(name, rest) => {
      println(name);
      free(name);
      1 + show(rest)
    }
  }

fn main() {
  match list_dir("/") {
    ListFailed(code) => println(f"cannot list ({code})"),
    Listed(names) => println(f"{show(names)} names"),
  }
}
```

`free(l)` frees a whole list, names included. See
[`examples/buffered.tgn`](../../examples/buffered.tgn).

## File metadata

| Built-in | Result | Notes |
|---|---|---|
| `file_info(path)` | `file_stat` | `stat(2)`: `Info(size, kind, mtime_s)`, or `InfoFailed(code)` (the errno) |
| `file_exists(path)` | `bool` | `true` if the path can be reached (`access(F_OK)`) |

```
enum file_kind { RegularFile, Directory, OtherFile }
enum file_stat { InfoFailed(code: int), Info(size: nat, kind: file_kind, mtime_s: int) }
```

`size` is in bytes (and proved `>= 0`), `mtime_s` is the modification
time in Unix seconds (see [Dates and times](time.md) to turn it into a
date), and symbolic links are followed. Nothing else is known about the
result: the file may change before the next call.

```tygin
fn main() {
  match file_info("/") {
    InfoFailed(code) => println(f"stat failed ({code})"),
    Info(size, kind, mtime) => match kind {
      Directory => println("a directory"),
      _ => println("something else"),
    }
  }
  println(file_exists("/no/such/path"));
}
```

See [`examples/file_info.tgn`](../../examples/file_info.tgn).

### Permissions and owner

| Built-in | Result | Notes |
|---|---|---|
| `file_perms(path)` | `perms` | `stat(2)`: `Perms(mode, uid, gid)`, or `PermsFailed(code)` (the errno) |
| `chmod(path, mode)` | `bool` | sets the permission bits; `0 <= mode <= 0o7777` is proved; `false` if it failed |

```
enum perms { PermsFailed(code: int), Perms(mode: nat, uid: nat, gid: nat) }
```

`mode` is the permission bits only (`st_mode & 0o7777`: read, write and
execute for owner, group and others, then set-user-id, set-group-id and
sticky), written best as an octal literal (`0o644`). `uid` and `gid` are
the numeric owner and group. The mode `file_perms` gives is not known to
the checker to be in range, so a mode computed from it is masked:
`chmod(path, (mode | 0o200) & 0o7777)` proves itself. Symbolic links are
followed. The owner cannot be changed (no `chown`).

## File locks

| Built-in | Result | Notes |
|---|---|---|
| `lock_file(f, exclusive)` | `bool` | waits until `f` holds the lock: exclusive (`true`, for a writer) or shared (`false`, for readers); `false` on an error |
| `try_lock_file(f, exclusive)` | `bool` | takes the lock if it is free now; `false` if another holds it (or on an error) |
| `unlock_file(f)` | `bool` | writes `f`'s buffer out, then releases the lock; `false` if either failed |

These are `flock(2)` locks on the whole file. They are advisory: they
keep out only programs that lock too. A lock belongs to the open file,
so two `open_*` of one path, also in one program, exclude each other,
and `close_file` releases what is still held. Taking the lock gives back
bytes read ahead into the buffer, so what is read under the lock was
read after it was taken; `unlock_file` writes the buffer out first, so
the next holder sees every write made under the lock.

In a program with tasks, `lock_file` does not hold up its worker: it
tries the lock without blocking and, while another holds it, the task
sleeps (1 ms, doubling up to 50 ms) and tries again, so other tasks run
meanwhile; a waiter is not served first-come-first-served. Without tasks
it waits in `flock`. Locks are not proved to be released: a task that
never unlocks keeps the others waiting (the lock goes with
`close_file`).

```tygin
fn main() {
  let path = f"/tmp/tygin_doc_lock_{process_id()}";
  match open_update(path) {
    OpenFailed(code) => println(code),
    Opened(a) => {
      lock_file(a, true);
      match open_read(path) {
        OpenFailed(code) => println(code),
        Opened(b) => {
          println(try_lock_file(b, false));  // false: a holds it
          write_text(a, "done\n");
          unlock_file(a);                    // the line goes out first
          println(try_lock_file(b, false));  // true
          close_file(b);                     // releases b's lock
        }
      }
      close_file(a);
    }
  }
  remove_file(path);
  free(path);
}
```

[`examples/file_lock_tasks.tgn`](../../examples/file_lock_tasks.tgn)
keeps a counter in a file that several tasks update under a lock, and
[`examples/file_modes.tgn`](../../examples/file_modes.tgn) shows every
mode of opening.

## Arguments and environment

| Call | Result | Meaning |
|---|---|---|
| `arg_count()` | `int`, `>= 1` | the number of arguments, the program name included |
| `arg(i)` | owned `text` | argument `i`; argument 0 is the program name. Needs `0 <= i < arg_count()`, proved at the call |
| `get_env(name)` | `env` | `Unset`, or `Set(value)` with an owned `text` (`name` is a str or a borrowed text) |

`arg_count()` is one fixed value for the whole run, so the checker knows
two calls agree: `if i < arg_count() { arg(i) }` and
`for i in 0..arg_count()` verify. It may also appear in `invariant`s,
`assert`s and other erased code. The text `arg(i)` returns is a copy that
the caller owns and must `free`, like `Line(t)`; so is the value in
`Set(v)`.

Pass arguments with `tygin run FILE.tgn -- a b c` (everything after `--`
goes to the program) or run a built binary directly. In `tests/run.sh`, a
header line `// args: a b c` in an example gives its arguments. For flags
and options use [`std/args`](text-tools.md#arguments-stdargs).

```tygin
fn main() {
  var i = 1;
  let argc = arg_count();
  while i < argc invariant 1 <= i && i <= argc decreases argc - i {
    let a = arg(i);
    println(a);
    free(a);
    i = i + 1;
  }
  match get_env("HOME") {
    Set(h) => {
      println(h);
      free(h);
    }
    Unset => {
      println("no HOME");
    }
  }
}
```

## Built-in enums

`line`, `opened`, `bytes_read`, `maybe_int`, `env`, `perms`, `listing` and `entries` (and their variants `Eof`, `Line`,
`OpenFailed`, `Opened`, `PermsFailed`, `Perms`, `ReadFailed`, `ReadEnd`, `ReadSome`, `NotInt`, `IsInt`, `Unset`, `Set`, `ListFailed`,
`Listed`, `NoEntry`, `Entry`; the socket enums are in
[Networking](network.md)) are declared only in programs
that use them: a call to a built-in that returns one, or a use of one of
these names. A program that does not may use the names for its own
types. A program that declares its own `line` and also calls
`read_line` gets an error asking to rename the type.

See [`examples/text.tgn`](../../examples/text.tgn),
[`examples/files.tgn`](../../examples/files.tgn),
[`examples/args.tgn`](../../examples/args.tgn),
[`examples/files_task.tgn`](../../examples/files_task.tgn),
[`examples/buffered.tgn`](../../examples/buffered.tgn) and
[`tests/stdin/lines.tgn`](../../tests/stdin/lines.tgn).

## Converting bytes

`text_to_bytes(t)` copies a borrowed `text(n)` into an owned `arr(u8, n)`,
and `bytes_to_text(a)` copies a borrowed `arr(u8, n)` into a `text(n)`.
`bytes_to_ints(a)` makes an `arr(int, n)` from an `arr(u8, n)`, and
`ints_to_bytes(a)` goes back; it requires every element in `0..255`, a
quantified fact proved at the call (from a loop invariant, say). All four
leave the contents equal, so the checker knows `b[i] == byte_at(t, i)`
afterwards; the copy is independent, so writing `b` does not change `t`.
Each result is owned and must be freed.
[`examples/conversions.tgn`](../../examples/conversions.tgn).

## Limits

- Texts are byte strings: `len`, `byte_at` and `slice` count bytes.
  String literals hold the UTF-8 bytes of the source and `print` writes
  bytes as they are; decoding, validating, counting and encoding code
  points is `std/utf8` ([UTF-8](utf8.md)).
- The contents of a `concat`, `int_to_text` or read line are not
  tracked, only their lengths (a `slice` has the bytes of its source); `a == b` gives equal lengths
  and bytes, `text_eq` only equal lengths, and of the order (`<`, `text_cmp`)
  nothing is known.
- An array of texts (`arr(text, n)`) starts empty and grows with
  `arr_push` (`arr_new` has no single value to fill every slot with),
  and a `vec[text]` does the same; elements are borrowed in place
  (`len(names[i])`, `text_eq(names[i], t)`) and each read knows only a
  length `>= 0` ([Arrays of records and texts](arrays.md#arrays-of-records-and-texts)).
  The other collections take `Copy` elements only. Type parameters can stand for texts elsewhere:
  `option[text]`, `result[text, E]`, `id(t)` with `fn id[T: type](x: T) -> T`
  (see [Generics](generics.md)).
- Files are opened by path only, with the fixed modes above (no
  `O_SYNC`, no choice of creation mode: 0666 before the umask, then
  `chmod`). No `chown`, no locks on byte ranges (`fcntl`), no change
  notification. After `Eof` or `Closed`, only `read_bytes` tells an
  error from the end of the file.
