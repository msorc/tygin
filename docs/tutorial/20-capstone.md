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

## 2. Words, with the facts the parser needs

A line is a `text(n)`. Every byte read must be proved in bounds, so the
scanning functions say exactly what they return:

```tygin
// The first position at or after i that is not a space.
fn skip_spaces(t: &text(n), i: int) -> (r: int)
  requires 0 <= i && i <= n
  ensures i <= r && r <= n
  ensures r == n || t[r] != 32
{
  var r = i;
  while r < n && byte_at(t, r) == 32
    invariant i <= r && r <= n
    decreases n - r
  {
    r = r + 1;
  }
  r
}

// The end of the word that starts at i: the next space, or n.
fn word_end(t: &text(n), i: int) -> (r: int)
  requires 0 <= i && i <= n
  ensures i <= r && r <= n
  ensures i < n && t[i] != 32 ==> i < r
{
  var r = i;
  while r < n && byte_at(t, r) != 32
    invariant i <= r && r <= n
    decreases n - r
  {
    r = r + 1;
  }
  r
}

// The k-th word of t (counting from 0), or an empty text.
fn word(t: &text(n), k: nat) -> text {
  var i = skip_spaces(t, 0);
  for w in 0..k invariant 0 <= i && i <= n {
    i = skip_spaces(t, word_end(t, i));
  }
  slice(t, i, word_end(t, i))  // proved: 0 <= i <= end <= n
}

fn word_count(t: &text(n)) -> int {
  var count = 0;
  var i = skip_spaces(t, 0);
  while i < n
    invariant 0 <= i && i <= n && count >= 0
    invariant i == n || t[i] != 32
    decreases n - i
  {
    count = count + 1;
    i = skip_spaces(t, word_end(t, i));
  }
  count
}
```

The second `ensures` of each scanner is the interesting one. `word` only
needs `i <= r <= n` (that proves `slice(t, i, word_end(t, i))` in
bounds). But `word_count`'s loop must also *terminate*, and for that
each iteration has to move forward: `skip_spaces` stops at a non-space
(or the end), and `word_end` started at a non-space moves past it. The
loop invariant `i == n || t[i] != 32` connects the two. Without the
`word_end` clause the checker cannot see progress (see "When it goes
wrong" below). This is a pattern you will meet often: a helper's
contract must say what its callers' proofs need, because callers see
nothing else.

## 3. Parsing with `result` and `?`

```tygin
// Is the word w exactly s?
fn is(w: &text(k), s: str) -> bool {
  let l = text_of(s);
  let r = text_eq(w, l);
  free(l);
  r
}

// ---- Parsing ----

fn number(t: &text(n), k: nat) -> result[int, bad_input] {
  let w = word(t, k);
  let r: result[int, bad_input] = match parse_int(w) {
    IsInt(v) => Ok(v),
    NotInt => Err(NotANumber),
  };
  free(w);
  r
}

fn arity(t: &text(n), want: int) -> result[int, bad_input] =
  if word_count(t) == want { Ok(want) } else { Err(WrongArity(want)) }

fn parse(t: &text(n)) -> result[command, bad_input] {
  let verb = word(t, 0);
  let set = is(verb, "SET");
  let get = is(verb, "GET");
  let del = is(verb, "DEL");
  let count = is(verb, "COUNT");
  let quit = is(verb, "QUIT");
  let empty = len(verb) == 0;
  free(verb);
  if empty {
    Err(Empty)
  } else if set {
    arity(t, 3)?;
    Ok(Set(number(t, 1)?, number(t, 2)?))
  } else if get {
    arity(t, 2)?;
    Ok(Get(number(t, 1)?))
  } else if del {
    arity(t, 2)?;
    Ok(Del(number(t, 1)?))
  } else if count {
    arity(t, 1)?;
    Ok(Count)
  } else if quit {
    arity(t, 1)?;
    Ok(Quit)
  } else {
    Err(UnknownVerb)
  }
}
```

Each `?` returns the error at once, so `parse` reads like the happy
path. Two rules from [chapter 10](10-errors.md) shape it:

- **An owned value alive at a `?` must be freed by a `defer`, or be
  gone before it.** The verb is a `text` we own; `parse` asks
  everything it needs from it (six bools) and frees it *before* the
  first `?`. A `defer free(verb);` right after `let verb = ...` would do
  as well and keep the verb usable to the end
  ([Cleanup with `defer`](10-errors.md#cleanup-with-defer-and-errdefer)).
- `Ok(v)` needs to know its full `result` type: in `number` the `match`
  result is bound with an annotation, `let r: result[int, bad_input]`.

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
      while going invariant replies >= 0 {
        match read_line_from(c) {
          Eof => {
            going = false;
          }
          Line(t) => {
            println(f"{name} <- {t}");
            replies = replies + 1;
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
overflow off
// The capstone of the tutorial (docs/tutorial/20-capstone.md): a
// key-value store served over TCP. A line protocol parsed with result
// and ?, a std hashmap that one task owns, a server task that serves
// clients one after another, and client tasks reporting over counted
// channels. Run the tests with: tygin test examples/capstone_kv.tgn
import "std/hashmap"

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

// ---- Words ----

// The first position at or after i that is not a space.
fn skip_spaces(t: &text(n), i: int) -> (r: int)
  requires 0 <= i && i <= n
  ensures i <= r && r <= n
  ensures r == n || t[r] != 32
{
  var r = i;
  while r < n && byte_at(t, r) == 32
    invariant i <= r && r <= n
    decreases n - r
  {
    r = r + 1;
  }
  r
}

// The end of the word that starts at i: the next space, or n.
fn word_end(t: &text(n), i: int) -> (r: int)
  requires 0 <= i && i <= n
  ensures i <= r && r <= n
  ensures i < n && t[i] != 32 ==> i < r
{
  var r = i;
  while r < n && byte_at(t, r) != 32
    invariant i <= r && r <= n
    decreases n - r
  {
    r = r + 1;
  }
  r
}

// The k-th word of t (counting from 0), or an empty text.
fn word(t: &text(n), k: nat) -> text {
  var i = skip_spaces(t, 0);
  for w in 0..k invariant 0 <= i && i <= n {
    i = skip_spaces(t, word_end(t, i));
  }
  slice(t, i, word_end(t, i))  // proved: 0 <= i <= end <= n
}

fn word_count(t: &text(n)) -> int {
  var count = 0;
  var i = skip_spaces(t, 0);
  while i < n
    invariant 0 <= i && i <= n && count >= 0
    invariant i == n || t[i] != 32
    decreases n - i
  {
    count = count + 1;
    i = skip_spaces(t, word_end(t, i));
  }
  count
}

// Is the word w exactly s?
fn is(w: &text(k), s: str) -> bool {
  let l = text_of(s);
  let r = text_eq(w, l);
  free(l);
  r
}

// ---- Parsing ----

fn number(t: &text(n), k: nat) -> result[int, bad_input] {
  let w = word(t, k);
  let r: result[int, bad_input] = match parse_int(w) {
    IsInt(v) => Ok(v),
    NotInt => Err(NotANumber),
  };
  free(w);
  r
}

fn arity(t: &text(n), want: int) -> result[int, bad_input] =
  if word_count(t) == want { Ok(want) } else { Err(WrongArity(want)) }

fn parse(t: &text(n)) -> result[command, bad_input] {
  let verb = word(t, 0);
  let set = is(verb, "SET");
  let get = is(verb, "GET");
  let del = is(verb, "DEL");
  let count = is(verb, "COUNT");
  let quit = is(verb, "QUIT");
  let empty = len(verb) == 0;
  free(verb);
  if empty {
    Err(Empty)
  } else if set {
    arity(t, 3)?;
    Ok(Set(number(t, 1)?, number(t, 2)?))
  } else if get {
    arity(t, 2)?;
    Ok(Get(number(t, 1)?))
  } else if del {
    arity(t, 2)?;
    Ok(Del(number(t, 1)?))
  } else if count {
    arity(t, 1)?;
    Ok(Count)
  } else if quit {
    arity(t, 1)?;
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
      while going invariant replies >= 0 {
        match read_line_from(c) {
          Eof => {
            going = false;
          }
          Line(t) => {
            println(f"{name} <- {t}");
            replies = replies + 1;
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
  bounds in their invariants (`count <= i` in `word_count`), so no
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

Drop the second `ensures` of `word_end` (the one that says it moves past
a non-space):

```text
error: cannot show this loop terminates
  --> examples/capstone_kv.tgn:73:15
   |
73 |     decreases n - i
   |               ^
  = each iteration must keep the 'decreases' measure >= 0 and make it smaller
  = cannot prove: n - i >= 0 at the start of the iteration, and n - i smaller at its end than at its start
  = counterexample: i = 11798, n = 11799
  = the measure n - i is 1 at the start of the iteration and still 1 at its end
  = every path that goes on to the next iteration must make n - i smaller; a path that should end the loop can 'break'
```

With `i = 11798` and `n = 11799`, nothing the checker knows stops `word_end`
from returning `0`; the counterexample shows exactly the missing fact.

Keep the verb alive across the `?`s (test `len(verb) == 0` directly and
free it at the end):

```text
error: 'verb' would leak if this '?' returns early
  --> examples/capstone_kv.tgn:114:16
    |
114 |     arity(t, 3)?;
    |                ^
  = 'verb' (declared on line 106) is linear: use it up before the '?', or write 'defer free(verb);' (or 'errdefer free(verb);' to free it only when a '?' returns early) after its declaration
```

As the note says, `defer free(verb);` after its declaration is the other
fix: the verb then lives to the end of `parse` and is freed at every
exit.

## Exercises

1. Add an `INCR k` command that adds one to the value of `k` (missing
   keys count as 0) and replies with the new value. What must change in
   `apply`'s contract?
2. Add a test that `DEL` of a missing key replies `0` and keeps the
   size.
3. Make `server` report how many sessions it actually served (an
   `accept` can fail) along with the size, over a counted channel with
   two messages.
4. Delete `count <= i` from `word_count`'s invariant. Which error do you
   get, and why does the bound fix it? (Hint: what bounds `count`?)

<details><summary>Solution</summary>

Exercise 1: add `Incr(key: int)` to `command`, `let incr = is(verb,
"INCR");` before `free(verb)`, a branch to `parse`

```
  } else if incr {
    arity(t, 2)?;
    Ok(Incr(number(t, 1)?))
```

and an arm to `apply`:

```
    Incr(k) => {
      let v = hashmap_get_or(m, k, 0) + 1;
      (hashmap_insert(m, k, v), f"{v}")
    }
```

The contract needs no change: an insert adds at most one entry.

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
`served = served + 1` in the `Accepted` arm (with `invariant served >=
0`), and end with `send(done, served); send(done, hashmap_size(m));`. In
`main`, create the channel with `n = 2` and `recv` twice.

Exercise 4: without the bound, `count + 1` "may overflow int64": the
loop forgets everything about `count` but its invariant. A word is at
least one byte, so there are never more words than bytes scanned:
`count <= i` in the invariant. Then `count + 1`
is at most `n`, which fits because `n` is the length of a text in
memory.

</details>

## Where to go from here

You have reached the end of the tutorial. The [tutorial index](README.md)
lists every chapter; the [language reference](../README.md) covers each
feature in full, and [examples/](../../examples) and [apps/](../../apps)
hold larger programs, every one verified and run by the test suite.
