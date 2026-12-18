# 20. Capstone: a verified key-value store over TCP

**Goal:** build a complete, tested program that uses most of what the
tutorial covered (texts, `result` and `?`, the standard `hashmap`,
sockets, tasks and counted channels, f-strings, `test fn`s) and be
precise about which of its properties are proved.

The program is a tiny key-value server. Clients connect over TCP and
send one command per line; the server answers one line per command:

| Command | Reply |
|---|---|
| `SET k v` | `OK` |
| `GET k` | the value, or `(none)` |
| `DEL k` | `1` if `k` was there, else `0` |
| `COUNT` | the number of entries |
| `QUIT` | `BYE`, and the server closes the connection |
| anything else | `ERR` and the reason |

Keys and values are ints. The finished program is
[examples/capstone_kv.tgn](../../examples/capstone_kv.tgn), which the
repository's test script runs and tests on every change. We build it
up in five pieces.

## 1. The protocol as types

Commands and the ways a line can be wrong are enums. Making the errors
a type, rather than strings, means the parser's callers (and its tests)
can tell them apart:

```tygin
enum command {
  Set(key: int, value: int),
  Get(key: int),
  Del(key: int),
  Count,
  Quit,
}

enum bad_input {
  Empty,
  UnknownVerb,
  WrongArity(want: int),
  NotANumber,
}
```

## 2. Words from the library

A line is a `text(n)`, and a command is its words. The standard library
splits it: `text_words(t)` of [`std/text`](../language/text-tools.md)
gives a `vec[text]`, the runs of bytes between white space, so leading,
double and trailing spaces need no thought.

```tygin
import "std/text"
import "std/vec"

// The length of the first word of a line, 0 if there is none.
fn verb_length(line: &text(n)) -> int {
  let words = text_words(line);
  let k = if vec_len(words) > 0 { len(words.data[0]) } else { 0 };
  free(words);
  k
}
```

Three things are worth knowing about the result:

- `words.data` is the array of words, read in place: `words.data[0]` is
  lent to a `&text` parameter without copying or moving it.
- **The index must be proved.** A line may hold no word, so
  `words.data[0]` needs a test of `vec_len(words)` first, and
  `words.data[2]` a test that there are three.
- The vector owns its words: one `free(words)` frees them all.

A str literal is not a text, so comparing a word with one takes
`text_is(word, "SET")`, from the same module.

## 3. Parsing with `result` and `?`

```tygin
fn number(w: &text(n)) -> result[int, bad_input] =
  match parse_int(w) { IsInt(v) => Ok(v), NotInt => Err(NotANumber) }

// Ok tells the caller that there are exactly 'want' words.
fn arity(count: int, want: int) -> (r: result[int, bad_input])
  ensures r == Ok ==> count == want
= if count == want { Ok(want) } else { Err(WrongArity(want)) }

fn parse(t: &text(n)) -> result[command, bad_input] {
  let words = text_words(t);
  defer free(words);
  let count = vec_len(words);
  if count == 0 {
    Err(Empty)
  } else if text_is(words.data[0], "SET") {
    arity(count, 3)?;
    Ok(Set(number(words.data[1])?, number(words.data[2])?))  // proved: 1 and 2 < 3
  } else if text_is(words.data[0], "GET") {
    arity(count, 2)?;
    Ok(Get(number(words.data[1])?))
  } else if text_is(words.data[0], "DEL") {
    arity(count, 2)?;
    Ok(Del(number(words.data[1])?))
  } else if text_is(words.data[0], "COUNT") {
    arity(count, 1)?;
    Ok(Count)
  } else if text_is(words.data[0], "QUIT") {
    arity(count, 1)?;
    Ok(Quit)
  } else {
    Err(UnknownVerb)
  }
}
```

Each `?` returns the error at once, so `parse` reads like the happy
path ([chapter 10](10-errors.md)). Two things make it work:

- **An owned value alive at a `?` needs a `defer`.** The words are a
  vector we own, and any `?` may leave the function. `defer free(words);`
  right after `let words = ...` frees them at every exit
  ([Cleanup with `defer`](10-errors.md#cleanup-with-defer-and-errdefer)).
- **A check passes its knowledge on by a contract.** `arity` returns
  `Ok` only for the right number of words, and its `ensures` says so.
  After `arity(count, 3)?` the checker therefore knows `count == 3`, and
  `words.data[1]` and `words.data[2]` are in bounds with no test of
  their own. A helper's contract must say what its callers' proofs need,
  because callers see nothing else.

The parser never crashes and never reads outside the line: on every
input it returns `Ok` or one of four errors. The tests below check the
answers for a few lines; the proofs guarantee the safety for all lines.

## 4. The store

The map is `std/hashmap`'s `hashmap[int, int](n, c)`: a linear record
whose index `n` is its size. `apply` runs one command:

```tygin
// One command against the map: the new map and the reply. A command
// adds or removes at most one entry.
fn apply(m: hashmap[int, int](n, c), cmd: command) -> (m2: hashmap[int, int](p, d), reply: text)
  ensures n - 1 <= p && p <= n + 1
{
  match cmd {
    Set(k, v) => (hashmap_insert(m, k, v), f"OK"),
    Get(k) => {
      let r = match hashmap_get(m, k) {
        Some(v) => f"{v}",
        None => f"(none)",
      };
      (m, r)
    }
    Del(k) => {
      let had = hashmap_has(m, k);
      (hashmap_remove(m, k), if had { f"1" } else { f"0" })
    }
    Count => {
      let r = f"{hashmap_size(m)}";
      (m, r)
    }
    Quit => (m, f"BYE"),
  }
}
```

The `ensures` is proved from the hashmap's own contracts
(`hashmap_insert` adds at most one entry, `hashmap_remove` takes at most
one away): **no command changes the size by more than one.** Because
the map is linear, `apply` takes it by value and gives it back in the
tuple; the f-strings make the replies, owned texts the caller frees.

## 5. Server, clients and tasks

```tygin
// Serves one connection until QUIT or the end of its input; gives the
// map back with this client's changes.
fn session(store: hashmap[int, int](n0, c0), c: &conn) -> hashmap[int, int] {
  var m = store;
  var going = true;
  while going {
    match read_line_from(c) {
      Eof => {
        going = false;
      }
      Line(t) => {
        match parse(t) {
          Ok(cmd) => {
            if cmd == Quit {
              going = false;
            }
            let (m2, reply) = apply(m, cmd);
            m = m2;
            write_text(c, f"{reply}\n");
            free(reply);
          }
          Err(e) => {
            write_text(c, f"ERR {e}\n");
          }
        }
        free(t);
      }
    }
  }
  m
}

// Accepts 'clients' connections one after another, all on one map, then
// reports how many entries are left.
fn server(l: listener, clients: nat, done: sender[int](1)) {
  var m = hashmap_new(0, 0);
  for i in 0..clients {
    match accept(l) {
      AcceptFailed(code) => println(f"accept failed ({code})"),
      Accepted(c) => {
        m = session(m, c);
        close_conn(c);
      }
    }
  }
  send(done, hashmap_size(m));
  close(done);
  free(m);
  close_listener(l);
}
```

`session` borrows the connection (`c: &conn`) and owns the map in a
`var`: `m = m2` refills it after `apply` used it up, on every path
through the loop body. `server` owns the listener and the map, and
serves connections **one after another**: the map has exactly one
owner, so no locks are needed and no data race is possible. Every
`text`, the map, each `conn` and the listener is used up exactly once
on every path, including the `AcceptFailed` and `ERR` ones; forgetting
any of them is a compile error.

The clients are tasks too:

```tygin
// Sends a script of commands, prints every reply, reports how many
// replies came.
fn client(name: str, port: int, script: str, done: sender[int](1))
  requires 1 <= port && port <= 65535
{
  match connect_tcp("127.0.0.1", port) {
    ConnectFailed(code) => {
      println(f"{name}: cannot connect ({code})");
      send(done, 0);
    }
    Connected(c) => {
      write_text(c, script);
      var replies = 0;
      var going = true;
      while going invariant 0 <= replies && replies <= 1_000_000_000 {
        match read_line_from(c) {
          Eof => {
            going = false;
          }
          Line(t) => {
            println(f"{name} <- {t}");
            if replies < 1_000_000_000 {
              replies = replies + 1;
            }
            free(t);
          }
        }
      }
      close_conn(c);
      send(done, replies);
    }
  }
  close(done);
}
```

Each task reports over a **counted** channel (`sender[int](1)`: exactly
one message), so every `recv` in `main` is proved to receive a message
rather than finding the channel closed ([chapter 14](14-concurrency.md)).
`main` waits for alice's report before starting bob, which makes the
output deterministic: bob sees alice's data.

## The whole program

```tygin
// The capstone of the tutorial (docs/tutorial/20-capstone.md): a
// key-value store served over TCP. A line protocol parsed with result
// and ?, a std hashmap that one task owns, a server task that serves
// clients one after another, and client tasks reporting over counted
// channels. Run the tests with: tygin test examples/capstone_kv.tgn
import "std/hashmap"
import "std/text"
import "std/vec"

// ---- The protocol ----

enum command {
  Set(key: int, value: int),
  Get(key: int),
  Del(key: int),
  Count,
  Quit,
}

enum bad_input {
  Empty,
  UnknownVerb,
  WrongArity(want: int),
  NotANumber,
}

// ---- Parsing ----

fn number(w: &text(n)) -> result[int, bad_input] =
  match parse_int(w) { IsInt(v) => Ok(v), NotInt => Err(NotANumber) }

// Ok tells the caller that there are exactly 'want' words.
fn arity(count: int, want: int) -> (r: result[int, bad_input])
  ensures r == Ok ==> count == want
= if count == want { Ok(want) } else { Err(WrongArity(want)) }

fn parse(t: &text(n)) -> result[command, bad_input] {
  let words = text_words(t);
  defer free(words);
  let count = vec_len(words);
  if count == 0 {
    Err(Empty)
  } else if text_is(words.data[0], "SET") {
    arity(count, 3)?;
    Ok(Set(number(words.data[1])?, number(words.data[2])?))  // proved: 1 and 2 < 3
  } else if text_is(words.data[0], "GET") {
    arity(count, 2)?;
    Ok(Get(number(words.data[1])?))
  } else if text_is(words.data[0], "DEL") {
    arity(count, 2)?;
    Ok(Del(number(words.data[1])?))
  } else if text_is(words.data[0], "COUNT") {
    arity(count, 1)?;
    Ok(Count)
  } else if text_is(words.data[0], "QUIT") {
    arity(count, 1)?;
    Ok(Quit)
  } else {
    Err(UnknownVerb)
  }
}

// ---- The store ----

// One command against the map: the new map and the reply. A command
// adds or removes at most one entry.
fn apply(m: hashmap[int, int](n, c), cmd: command) -> (m2: hashmap[int, int](p, d), reply: text)
  ensures n - 1 <= p && p <= n + 1
{
  match cmd {
    Set(k, v) => (hashmap_insert(m, k, v), f"OK"),
    Get(k) => {
      let r = match hashmap_get(m, k) {
        Some(v) => f"{v}",
        None => f"(none)",
      };
      (m, r)
    }
    Del(k) => {
      let had = hashmap_has(m, k);
      (hashmap_remove(m, k), if had { f"1" } else { f"0" })
    }
    Count => {
      let r = f"{hashmap_size(m)}";
      (m, r)
    }
    Quit => (m, f"BYE"),
  }
}

// ---- The server ----

// Serves one connection until QUIT or the end of its input; gives the
// map back with this client's changes.
fn session(store: hashmap[int, int](n0, c0), c: &conn) -> hashmap[int, int] {
  var m = store;
  var going = true;
  while going {
    match read_line_from(c) {
      Eof => {
        going = false;
      }
      Line(t) => {
        match parse(t) {
          Ok(cmd) => {
            if cmd == Quit {
              going = false;
            }
            let (m2, reply) = apply(m, cmd);
            m = m2;
            write_text(c, f"{reply}\n");
            free(reply);
          }
          Err(e) => {
            write_text(c, f"ERR {e}\n");
          }
        }
        free(t);
      }
    }
  }
  m
}

// Accepts 'clients' connections one after another, all on one map, then
// reports how many entries are left.
fn server(l: listener, clients: nat, done: sender[int](1)) {
  var m = hashmap_new(0, 0);
  for i in 0..clients {
    match accept(l) {
      AcceptFailed(code) => println(f"accept failed ({code})"),
      Accepted(c) => {
        m = session(m, c);
        close_conn(c);
      }
    }
  }
  send(done, hashmap_size(m));
  close(done);
  free(m);
  close_listener(l);
}

// ---- A client ----

// Sends a script of commands, prints every reply, reports how many
// replies came.
fn client(name: str, port: int, script: str, done: sender[int](1))
  requires 1 <= port && port <= 65535
{
  match connect_tcp("127.0.0.1", port) {
    ConnectFailed(code) => {
      println(f"{name}: cannot connect ({code})");
      send(done, 0);
    }
    Connected(c) => {
      write_text(c, script);
      var replies = 0;
      var going = true;
      while going invariant 0 <= replies && replies <= 1_000_000_000 {
        match read_line_from(c) {
          Eof => {
            going = false;
          }
          Line(t) => {
            println(f"{name} <- {t}");
            if replies < 1_000_000_000 {
              replies = replies + 1;
            }
            free(t);
          }
        }
      }
      close_conn(c);
      send(done, replies);
    }
  }
  close(done);
}

fn main() {
  match listen_tcp("127.0.0.1", 0) {
    ListenFailed(code) => println(f"cannot listen ({code})"),
    Listening(l) => {
      let port = local_port(l);
      if port < 1 {
        close_listener(l);
      } else {
        let (stx, srx) = channel[T = int, n = 1](1);
        spawn server(l, 2, stx);
        let (atx, arx) = channel[T = int, n = 1](1);
        spawn client("alice", port, "SET 1 100\nSET 2 200\nGET 1\nSET 1 150\nCOUNT\nQUIT\n", atx);
        println(f"alice got {recv(arx)} replies");
        close(arx);
        let (btx, brx) = channel[T = int, n = 1](1);
        spawn client("bob", port, "GET 1\nDEL 2\nDEL 2\nGET 2\nPUT 3 4\nSET 3\nSET x 1\nCOUNT\nQUIT\n", btx);
        println(f"bob got {recv(brx)} replies");
        close(brx);
        println(f"entries left: {recv(srx)}");
        close(srx);
      }
    }
  }
}

// ---- Tests ----

fn parses_to(line: str, want: result[command, bad_input]) {
  let t = text_of(line);
  expect_eq(parse(t), want);
  free(t);
}

test fn parses_commands() {
  parses_to("SET 7 -3", Ok(Set(7, -3)));
  parses_to("  GET   42 ", Ok(Get(42)));
  parses_to("COUNT", Ok(Count));
  parses_to("\tQUIT ", Ok(Quit));
}

test fn rejects_bad_lines() {
  parses_to("", Err(Empty));
  parses_to("PUT 1 2", Err(UnknownVerb));
  parses_to("GET", Err(WrongArity(2)));
  parses_to("SET 1 2 3", Err(WrongArity(3)));
  parses_to("DEL one", Err(NotANumber));
}

test fn store_counts_entries() {
  let m0 = hashmap_new(0, 0);
  let (m1, r1) = apply(m0, Set(1, 10));
  let (m2, r2) = apply(m1, Set(1, 11));
  let (m3, r3) = apply(m2, Get(1));
  let want = text_of("11");
  expect(text_eq(r3, want));
  expect_eq(hashmap_size(m3), 1);
  free(want);
  free(r1);
  free(r2);
  free(r3);
  free(m3);
}
```

```sh
$ tygin run examples/capstone_kv.tgn
```

```text
alice <- OK
alice <- OK
alice <- 100
alice <- OK
alice <- 2
alice <- BYE
alice got 6 replies
bob <- 150
bob <- 1
bob <- 0
bob <- (none)
bob <- ERR UnknownVerb
bob <- ERR WrongArity(3)
bob <- ERR NotANumber
bob <- 1
bob <- BYE
bob got 9 replies
entries left: 1
```

`{e}` in an f-string prints an enum value the way `print` does, so the
error replies need no formatting code. The tests exercise the parser and
the store without any networking:

```sh
$ tygin test examples/capstone_kv.tgn
ok parses_commands
ok rejects_bad_lines
ok store_counts_entries
3 passed
```

## What is proved, and what is not

Proved for every input, every interleaving and every network failure:

- **Memory safety.** Every byte read (`byte_at`, `t[i]`, `slice`) is in
  bounds, and the generated C has no runtime checks (no `checked` or
  `trusted` function, no `extern fn`).
- **No leaks, no double frees, no use after free**: each text, the map,
  every connection, the listener and every channel endpoint is used up
  exactly once on every path, including error paths and early returns
  through `?`.
- **Termination** of every loop over a line (`decreases`), so a hostile
  line cannot hang the parser.
- **The size contract**: each command changes the number of entries by
  at most one, and `COUNT` reports the map's size index.
- **Every `recv` in `main` gets its message** (counted channels).

Not proved, and covered by tests instead:

- *Which* keys the map holds. `std/hashmap` tracks its size but not its
  contents (contents of generic arrays are not tracked), so "`GET` after
  `SET` returns the value" is a test (`store_counts_entries`), not a
  theorem.
- The exact text of replies and the parse of particular lines
  (`parses_commands`, `rejects_bad_lines`).
- Overflow is proved, as in every file by default: counters carry
  bounds in their invariants (`replies` in `client`), so no
  runtime `+` can leave int64 ([chapter 16](16-numbers.md)). What the
  proof does not cover is a server that runs long enough to count past
  2^63 requests: counters of an unbounded loop must saturate or stop.
- Liveness: a client that never sends `QUIT` keeps the server in its
  session. Deadlock freedom is not proved, only that no `recv` meets a
  closed, empty channel.

### Design decisions

- **One owner for the map.** Linear values cannot be shared between
  tasks, so serving clients concurrently needs a different shape: a
  store task fed by channels, with each session in its own task.
  Channels cannot carry endpoints, so a reply channel cannot travel
  with each request; the usual answer is a fixed set of request and
  reply channels and a `select` in the store task. Sequential sessions
  keep this chapter focused.
- **Errors as values all the way out.** `listen_tcp`, `accept`,
  `connect_tcp` and `read_line_from` return enums; the program matches
  on each, so a refused connection is an output line, not a crash.
- **Validation at the edge.** Everything after `parse` works with a
  `command`, which can only hold well-formed requests.

## When it goes wrong

Drop the `ensures` of `arity`:

```text
error: array index may be out of bounds
  --> examples/capstone_kv.tgn:44:30
   |
44 |     Ok(Set(number(words.data[1])?, number(words.data[2])?))  // proved: 1 and 2 < 3
   |                              ^
  = 'words.data' has length words.n
  = cannot prove: 1 < words.n
  = counterexample: words.n = 1
```

The body of `arity` still tests the count, but `parse` sees only its
contract. With one word in the line, nothing the checker knows stops
`arity` from returning `Ok`; the counterexample shows exactly the missing
fact.

Forget the `defer free(words);`:

```text
error: 'words' would leak if this '?' returns early
  --> examples/capstone_kv.tgn:43:20
   |
43 |     arity(count, 3)?;
   |                    ^
  = 'words' (declared on line 38) is linear: use it up before the '?', or write 'defer free(words);' (or 'errdefer free(words);' to free it only when a '?' returns early) after its declaration
```

A `free(words)` at the end of `parse` would not do: the `?` leaves
before it.

## Exercises

1. Add an `INCR k` command that adds one to the value of `k` (missing
   keys count as 0) and replies with the new value. What must change in
   `apply`'s contract?
2. Add a test that `DEL` of a missing key replies `0` and keeps the
   size.
3. Make `server` report how many sessions it actually served (an
   `accept` can fail) along with the size, over a counted channel with
   two messages.
4. Delete the `count == 0` branch of `parse`. Which error do you get,
   and for which line of input?

<details><summary>Solution</summary>

Exercise 1: add `Incr(key: int)` to `command`, a branch to `parse`

```
  } else if text_is(words.data[0], "INCR") {
    arity(count, 2)?;
    Ok(Incr(number(words.data[1])?))
```

and an arm to `apply`:

```
    Incr(k) => {
      let old = hashmap_get_or(m, k, 0);
      let v = if old < 0x7fff_ffff_ffff_ffff { old + 1 } else { old };
      (hashmap_insert(m, k, v), f"{v}")
    }
```

The contract needs no change: an insert adds at most one entry. A stored
value may be any int, so without the `if` the `+` may overflow.

Exercise 2:

```
test fn del_missing() {
  let m0 = hashmap_new(0, 0);
  let (m1, r1) = apply(m0, Del(9));
  let want = text_of("0");
  expect(text_eq(r1, want));
  expect_eq(hashmap_size(m1), 0);
  free(want);
  free(r1);
  free(m1);
}
```

Exercise 3: change the parameter to `done: sender[int](2)`, count
`served = served + 1` in the `Accepted` arm (with `invariant 0 <= served
&& served <= i`), and end with `send(done, served); send(done,
hashmap_size(m));`. In
`main`, create the channel with `n = 2` and `recv` twice.

Exercise 4: "array index may be out of bounds" at the first
`words.data[0]`, with the counterexample `words.n = 0`: an empty line, or
one of spaces only, has no words.

</details>

## Where to go from here

You have reached the end of the tutorial. The [tutorial index](README.md)
lists every chapter; the [language reference](../README.md) covers each
feature in full, and [examples/](../../examples) and [apps/](../../apps)
hold larger programs, every one verified and run by the test suite.
