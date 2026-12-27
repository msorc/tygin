# Green threads and channels

`spawn f(args);` runs a call as a *task*. Many tasks run on a small pool
of worker threads, one per core, and they talk over channels, or hand
back one result through a [join handle](#join-handles) (`let t = spawn
f(x); ... join(t)`). Linearity makes this race-free: no two tasks can
touch the same array or record.

```tygin
// 'checked': a sum of any ints may overflow, so it is tested at run time.
checked fn worker(a: arr(int, n), out: sender[int]) {
  var s = 0;
  var i = 0;
  while i < n invariant 0 <= i && i <= n decreases n - i {
    s = s + a[i];
    i = i + 1;
  }
  free(a);  // the task owns 'a'
  send(out, s);
  close(out);
}

checked fn main() {
  let (tx, rx) = channel[T = int](4);
  spawn worker(arr_new(100, 1), clone(tx));
  spawn worker(arr_new(200, 2), clone(tx));
  close(tx);
  println(recv(rx) + recv(rx));  // 500
  close(rx);
}
```

To split one loop over an array, a [parallel loop](parallel.md) is
shorter and faster: its iterations share the arrays, where a task has to
own what it works on.

## `spawn`

`spawn f(x, y);` is checked like the call `f(x, y)`, so preconditions are
proved and arguments are moved. In addition:

- `f` must be a function (not a lemma). In the statement `spawn f(x);`
  it must return nothing, since nobody waits for its result; to get a
  result back, keep a [join handle](#join-handles) (`let t = spawn
  f(x);`) or send it over a channel.
- `f` may not take borrowed parameters (`&arr`, `&T`, `&sender[T]`). The
  task may outlive the caller's values, so it must *own* what it uses.
- A `spawn` is not a call for [termination](proofs.md#mutual-recursion):
  the spawner does not wait for the task, so `spawn f(n)` inside `f`
  needs no smaller measure. Each task's own calls are checked as usual.

So an array passed to a task is moved into it. The caller can no longer
touch it (`'a' was already used up`), and that is exactly the guarantee
that rules out data races. Tasks share nothing mutable.

The program ends when `main` and every task it started have finished.

## Join handles

`spawn f(x)` is also an expression. Its value is a `task[T]`, where `T`
is `f`'s result type (`task[unit]` for a function that returns
nothing), and `join(t)` waits until the task has finished and gives its
result:

```tygin
fn triangle(n: int) -> (r: int)
  requires 0 <= n && n <= 1000000
  ensures 2 * r == n * (n - 1)
{
  var s = 0;
  for i in 0..n invariant 2 * s == i * (i - 1) {
    s = s + i;
  }
  s
}

fn squares(n: nat) -> (a: arr(int, n))
  requires n <= 1000
  ensures forall k :: 0 <= k && k < n ==> a[k] == k * k
{
  let a = arr_new(n, 0);
  for i in 0..n invariant forall k :: 0 <= k && k < i ==> a[k] == k * k {
    a[i] = i * i;
  }
  a
}

fn main() {
  let a = spawn triangle(1000);  // runs while main goes on
  let b = spawn squares(10);
  let sq = join(b);  // waits for squares(10)
  assert len(sq) == 10 && sq[9] == 81;
  free(sq);
  let r = join(a);
  assert r == 499500;
  println(r);
}
```

- A `task[T]` is **linear**: it must be joined exactly once (`task 't'
  (task[int]) is never joined`; a second `join` is `'t' was already used
  up`). So a result is never dropped by accident, and a `task[unit]` is
  joined too, to wait until the task is done. There is no `detach`: a
  task whose result nobody needs is a `spawn f(x);` statement of a
  function that returns nothing.
- **What `join` knows.** The spawned call is checked like the call
  `f(x)` at the `spawn`: preconditions are proved there, and the result
  gets what `f`'s `ensures` and result type say about it, in terms of
  the arguments as they were at the `spawn`. The task runs with exactly
  those values (they were moved or copied into it, and a spawned
  function takes no borrows), so the facts still hold when it ends, and
  `join(t)` gives that result: above, `r == 499500` follows from
  `triangle`'s `ensures` with `n = 1000`, and `sq`'s length and contents
  from `squares`'. This holds while the handle is the one the `spawn`
  made, in a `let` or passed along in the same function. Where that is
  not known, `join` gives only the type `T`, with fresh indices and the
  invariant of a record or enum, like a `recv`: a `task[int]` parameter
  or result, a `var` holding a task after a loop (the loop may have put
  another task in it), and an `if` or `match` whose branches spawn
  different calls.
- Linear results (arrays, texts, records, lists, `own fn` values) move
  from the task to the joiner. `T` is what a channel can carry (a
  scalar, an enum, an array of scalars, a text, a record, a linear enum,
  a function value, a tuple of those) or `unit`; trait objects, files,
  endpoints and tasks cannot be results. A tuple result keeps the
  function's `ensures` like any other (`let r = join(h); assert r.1 ==
  5;`).
- A handle can be passed to a function (`fn finish(t: task[int]) -> int
  = join(t)`), returned (`fn start(n: int) -> task[int] { spawn
  triangle(n) }`), moved into another task, and kept in a `var` (which,
  like an array, must be joined before it is reassigned). It cannot be
  borrowed (`&task[int]`), held in a record, array or channel, captured
  by a closure, or used in a `select` arm (`join` is a wait of its own;
  to wait for a result or a timeout, send the result over a channel and
  `select` on it).
- The rules of `spawn` hold for both forms: no borrowed parameters, no
  termination check of the spawned call, not in proofs or [parallel
  loops](parallel.md).
- A task waiting in `join` waits on a channel, as far as the
  [deadlock](#deadlocks) check goes: `main` joining a task that waits for
  a message only `main` could send stops the program with status 3.

At run time a `task[T]` is a channel with room for one message: the
task sends its result and closes its end, and `join` receives it and
closes the other end. A larger example (a record result, a `task[unit]`,
handles passed to functions) is
[examples/join.tgn](../../examples/join.tgn).

## Channels

| Built-in | Type | Meaning |
|---|---|---|
| `channel[T = int](cap)` | `(sender[int], receiver[int])` | A new channel with room for `cap >= 1` messages (proved) |
| `send(tx, v)` | borrows `tx` | Puts `v` in; waits while the channel is full. If the receiver is closed, `v` is dropped ([Closing](#closing)) |
| `recv(rx)` | borrows `rx`, gives `T` | Takes the oldest message; waits while it is empty. If no sender is left and nothing is buffered, the program stops with an error ([Closing](#closing)) |
| `clone(tx)` | borrows `tx`, gives `sender[T]` | Another sender for the same channel (many producers) |
| `close(e)` | consumes `e` | Drops a sender or the receiver |
| `sleep_ms(ms)` | `ms >= 0` (proved) | Puts the task to sleep; its worker runs other tasks meanwhile |
| `join(t)` | consumes `t: task[T]`, gives `T` | Waits until the task `t` has finished and gives its result ([Join handles](#join-handles)) |
| `yield_now()` | | Lets the other tasks waiting for this worker run first ([Long loops](#long-loops-and-yield_now)) |

- Messages are copyable scalars: `int`, `bool`, `float`, `str`, a
  fixed-width int (`channel[T = u8](4)`: the range is proved at `send`
  and known after `recv`), an enum (including instances like
  `option[int]`), or linear values, which are
  moved: arrays of those scalars ([Sending arrays](#sending-arrays)),
  owned texts (`channel[T = text](n)`; [Texts and
  files](text-and-files.md)), records and linear enums ([Sending records
  and lists](#sending-records-and-lists)). Function values are messages
  too: a plain `fn` is copied, an `own fn` or `once fn` moved
  (`channel[T = once fn() -> int](n)` is a job queue: a worker calls
  each job it receives; [Function
  values](functions.md#arrays-and-channels-of-function-values)). Tuples
  of those are messages too (`channel[T = (int, text), n = 2](2)`,
  moved whole when a part is linear; `let (k, t) = recv(rx);` takes one
  apart). Endpoints cannot be sent, nor a bare `file` (a record or enum that
  holds one can), nor a tuple holding either.
- Endpoints are linear. Every `sender[T]` and `receiver[T]` must be
  closed exactly once, or handed to a task that closes it. A forgotten one
  is a compile error ("channel endpoint 'rx' (receiver[int]) is never
  closed"). The channel is freed when its last endpoint is closed.
- There is one receiver per channel. Senders can be cloned.
- Functions can take endpoints by value (`out: sender[int]`) or borrow
  them (`rx: &receiver[int]`). Generic functions can take `sender[T]`.

## Closing

Closing an endpoint is how one side tells the other it is done. A
`select` sees it with a `closed` arm:

| Arm | Ready when |
|---|---|
| `closed(rx) => e` | every sender is closed **and** no message is left in the channel |
| `closed(tx) => e` | the receiver is closed |

A consumer loops until its producers are done, and a producer stops
when nobody listens any more:

```tygin
// 'checked': the counter and the sums below have no bound, so each '+' is
// tested at run time.
checked fn count_up(out: sender[int]) {
  var k = 1;
  var going = true;
  while going {
    select {
      send(out, k) => {
        k = k + 1;
      }
      closed(out) => {
        going = false;  // the receiver is gone
      }
    }
  }
  close(out);
}

checked fn total(inp: receiver[int]) -> int {
  var s = 0;
  var going = true;
  while going {
    select {
      x = recv(inp) => {
        s = s + x;
      }
      closed(inp) => {
        going = false;  // no sender left, and every message was taken
      }
    }
  }
  close(inp);
  s
}

fn producer(n: nat, out: sender[int]) requires n <= 1000 {
  var i = 1;
  while i <= n invariant 1 <= i && i <= n + 1 decreases n + 1 - i {
    send(out, i);
    i = i + 1;
  }
  close(out);
}

checked fn main() {
  let (tx, rx) = channel[T = int](2);
  spawn producer(10, clone(tx));
  spawn producer(20, tx);
  println(total(rx));  // 55 + 210

  let (ntx, nrx) = channel[T = int](1);
  spawn count_up(ntx);
  println(recv(nrx) + recv(nrx) + recv(nrx));  // 6
  // now count_up's 'closed(out)' arm fires
  close(nrx);
}
```

`closed(rx)` waits for the buffer to be empty, so a message that was
sent is never lost to it, and once ready it stays ready: the senders
cannot come back. Nothing is known statically about which arm runs.

Plain `send` and `recv` cannot return "closed", so they handle the end
like this:

- **`send` with no receiver drops the message** (an array, text, record
  or list message is freed with everything it owns) and returns. A sender waiting on a full channel when the
  receiver closes wakes up and drops its message too. So a consumer can
  stop early ("the first answer wins") without its producers getting
  stuck, and a producer that must stop when nobody listens selects on
  `closed(tx)`.
- **`recv` with no sender left and an empty channel stops the program**
  with `tygin: recv on a channel with no senders left` and exit status 3
  (a `recv` waiting when the last sender closes is woken to do so). It
  has no value to return, and waiting forever would only turn into a
  deadlock later. Receive with a `closed(rx)` arm when the number of
  messages is not known, and use a [counted channel](#counted-channels)
  when it is: then this case is ruled out at compile time.
- In a `select`, a `send(tx, v)` arm whose receiver is closed and a
  `recv(rx)` arm whose senders are all closed (with an empty channel)
  are simply **never ready**. Add the matching `closed` arm, or an
  `after` arm, to notice.

For these (uncounted) channels the end is checked by the runtime rather
than proved: whether an endpoint is still open somewhere depends on what
other tasks do. Linearity is unchanged: every endpoint is still closed
exactly once, and `closed(...)` borrows it like the other arms.

## Counted channels

When the number of messages is known, say so, and the checker proves
the protocol the way it proves array bounds: a counted channel promises
exactly `n` messages, and its endpoints carry how many are left.

| Built-in | Type | Meaning |
|---|---|---|
| `channel[T = int, n = k](cap)` | `(sender[int](k), receiver[int](k))` | A channel for exactly `k >= 0` messages (proved) |
| `send(tx, v)` on `sender[int](k)` | `tx` becomes `sender[int](k - 1)` | Proves `k > 0`: the sender still owes a message |
| `recv(rx)` on `receiver[int](k)` | `rx` becomes `receiver[int](k - 1)` | Proves `k > 0`: a message is still promised |
| `clone[n = j](tx)` on `sender[int](k)` | gives `sender[int](j)`, `tx` becomes `sender[int](k - j)` | Splits what `tx` owes; proves `0 <= j <= k` |
| `close(tx)` on `sender[int](k)` | | Proves `k == 0`: everything owed was sent |
| `close(rx)` on `receiver[int](k)` | | Any `k`: a receiver may stop early |

`len(tx)` is the count of an endpoint in static code: invariants,
`assert`, `requires` and `ensures`. Each operation gives the endpoint
its new count in place (like an array after `a[i] = v`), so a `let` is
enough, and a loop forgets the count unless its invariant states it:

```tygin
fn squares(k: nat, out: sender[int](k)) requires k <= 1000 {
  var i = 0;
  while i < k invariant 0 <= i && i <= k && len(out) == k - i decreases k - i {
    send(out, i * i);
    i = i + 1;
  }
  close(out);  // len(out) == 0, so this is allowed
}

// 'checked': only the sum is tested at run time; the counts are proved.
checked fn main() {
  let (tx, rx) = channel[T = int, n = 2 * 3](2);
  spawn squares(3, clone[n = 3](tx));  // owes 3 of the 6
  spawn squares(3, tx);                // owes the other 3
  var s = 0;
  var got = 0;
  while got < 6
    invariant 0 <= got && got <= 6 && len(rx) == 6 - got
    decreases 6 - got
  {
    s = s + recv(rx);  // proved: never "no senders left"
    got = got + 1;
  }
  close(rx);
  println(s);  // 2 * (0 + 1 + 4)
}
```

- A parameter `out: sender[int](k)` binds `k` like `a: arr(int, n)`, or
  uses a name already bound (`k: nat, out: sender[int](k)`). A function
  can hand an endpoint back with its new count:
  `fn put(tx: sender[int](k)) -> sender[int](k - 1) requires k > 0`.
- Counted endpoints are passed by value. They cannot be borrowed
  (`&sender[int](k)` is an error), since every send or recv changes the
  count the caller holds. To call such a helper in a loop, keep the
  endpoint in a `var` and state its count in the invariant:

```tygin
fn put(tx: sender[int](k), x: int) -> sender[int](k - 1) requires k > 0 {
  send(tx, x);
  tx
}

fn squares(k: nat, out: sender[int](k)) requires k <= 1000 {
  var tx = out;
  for i in 0..k invariant len(tx) == k - i {
    tx = put(tx, i * i);  // the call uses tx up; the result refills it
  }
  close(tx);
}

// 'checked': only the sum is tested at run time; the counts are proved.
checked fn main() {
  let (tx, rx) = channel[T = int, n = 3](3);
  spawn squares(3, tx);
  var r = rx;
  var s = 0;
  for i in 0..3 invariant len(r) == 3 - i {
    s = s + recv(r);
  }
  close(r);
  println(s);  // 5
}
```

- A `var` holds an endpoint, counted or not, like an array: assigning a
  new one needs the old one closed or passed on first, and a loop
  forgets a counted endpoint's count unless its invariant states it.
  Counted and uncounted endpoints are different types, so a `var` keeps
  its kind.
- `sender[int]` without a count is uncounted, not "some count": the two
  kinds never mix, because an uncounted sender may close with messages
  still owed. A counted endpoint cannot stand for a type parameter `T`
  either (the count would be lost), but generic functions can take
  `sender[T](k)`.
- In a `select`, a `recv` arm on a counted receiver needs no proof: the
  arm runs only when a message came, so there the count was `> 0`, and
  it drops by one. A `send` arm on a counted sender proves the count is
  `> 0` before waiting (the message goes out if the arm runs), and
  decrements it in that arm. A `closed(rx)` arm on a counted receiver
  learns `len(rx) == 0`.

```tygin
fn merge(n: nat, m: nat, a: receiver[int](n), b: receiver[int](m)) -> int {
  var s = 0;
  var left = n + m;
  while left > 0 invariant left == len(a) + len(b) decreases left {
    select {
      x = recv(a) => {
        s = s + x;
      }
      y = recv(b) => {
        s = s + y;
      }
    }
    left = left - 1;
  }
  close(a);
  close(b);
  s
}
```

**What is proved.** Counts start at `n` and never go below 0, a sender
endpoint closes only at 0, and endpoints are linear, so at any moment
`n` = (messages sent) + (sum of the counts of the open senders), and
the receiver's count is `n` minus the messages it took. When a `recv`
runs, its count is `> 0`, so fewer than `n` messages were taken. If no
sender were open, all `n` would have been sent, and since nothing is
dropped while the receiver is open, a message would be waiting. So a
`recv` on a counted channel never finds it empty with no sender left:
the runtime's exit-3 case cannot happen (the runtime itself is the
same for both kinds; the count is erased).

**What is not proved.** That the open senders ever get to send:
a task can wait on another channel forever, loop forever, or stop the
program. Deadlock freedom is still not proved; a counted program that
deadlocks is still reported by the runtime ([Deadlocks](#deadlocks)).
Messages a receiver never takes (it closed early) are dropped as usual.

[examples/counted.tgn](../../examples/counted.tgn) has a fan-in of
N workers that each send exactly k results, a pipeline stage, and the
merge above.

## Sending arrays

A channel can carry arrays. The message type leaves the length out,
since every message has a length of its own: `channel[T = arr(int)]`,
`sender[arr(int)]`, `receiver[arr(bool)]`.

- `send(tx, a)` **moves** `a` into the channel, like passing it by value:
  using `a` afterwards is an error ("'a' was already used up").
- `recv(rx)` gives an **owned** array of some length `len >= 0` and
  unknown contents. Like any owned array it must be freed, returned or
  passed on, and the length has to be checked before indexing.
- An array still in a channel when its last endpoint is closed is freed
  with the channel.

This is how tasks hand back results that are bigger than a number:

```tygin
// 'checked': the squares and the total below may overflow, so they are
// tested at run time.
checked fn squares(from: int, n: nat, out: sender[arr(int)]) {
  let a = arr_new(n, 0);
  var i = 0;
  while i < n invariant 0 <= i && i <= n decreases n - i {
    a[i] = (from + i) * (from + i);
    i = i + 1;
  }
  send(out, a);  // the array now belongs to whoever receives it
  close(out);
}

checked fn main() {
  let (tx, rx) = channel[T = arr(int)](2);
  spawn squares(0, 3, clone(tx));
  spawn squares(3, 3, tx);
  var total = 0;
  var k = 0;
  while k < 2 invariant 0 <= k && k <= 2 decreases 2 - k {
    let part = recv(rx);  // some length: check it before indexing
    if len(part) > 0 {
      total = total + part[0];
    }
    free(part);
    k = k + 1;
  }
  close(rx);
  println(total);  // 0 + 9
}
```

## Sending records and lists

A channel can carry records (`channel[T = part]`, `sender[part]`) and
linear enums such as lists (`channel[T = list]`). They move exactly like
arrays:

- The message type is written **without indices**, since every message
  has indices of its own: `sender[part]`, not `sender[part(3)]` (an
  error: "a channel of the record 'part' is written without its
  indices"). Generic instances work too: `channel[T = pair[int, bool]]`.
- `send(tx, r)` **moves** `r`, with everything it owns (arrays, texts,
  lists and records in its fields).
- `recv(rx)` gives an **owned** value with fresh indices, "some
  indices", and the type's invariant: a record received from a
  `sender[part]` with `type part(k) requires 0 <= k && k < 4` has a
  `p.k` known to be in `0..3`, and arrays inside it have unknown
  contents. It must be freed (`free(p)`), taken apart in its `impl`
  (`let part { .. } = p`), returned or passed on.
- A value still in a channel when its last endpoint is closed, or sent
  after the receiver closed, is freed with everything it owns.

A parallel sum where each worker reports which chunk it summed and the
sum, over one counted channel:

```tygin
type part(k) requires 0 <= k && k < 4 {
  k: int(k),
  sum: int,
}

impl part {
  fn mk(k: int, s: int) -> part(k) requires 0 <= k && k < 4 =
    part { k: k, sum: s }
}

// 'checked': the sum may overflow, so it is tested at run time.
checked fn worker(k: int, from: int, out: sender[part](1))
  requires 0 <= k && k < 4
{
  send(out, mk(k, from + from + 1));  // sums of two numbers, for brevity
  close(out);
}

fn main() {
  let (tx, rx) = channel[T = part, n = 4](4);
  var k = 0;
  while k < 4 invariant 0 <= k && k <= 4 && len(tx) == 4 - k decreases 4 - k {
    spawn worker(k, 10 * k, clone[n = 1](tx));
    k = k + 1;
  }
  close(tx);
  var sums = arr_new(4, 0);
  var got = 0;
  while got < 4
    invariant 0 <= got && got <= 4 && len(rx) == 4 - got && len(sums) == 4
    decreases 4 - got
  {
    let p = recv(rx);
    sums[p.k] = p.sum;  // in bounds: the invariant came with the message
    free(p);
    got = got + 1;
  }
  close(rx);
  println(sums[3]);  // 61
  free(sums);
}
```

More (a record that owns an array, lists, a generic record, `select`
arms) is in [examples/messages.tgn](../../examples/messages.tgn).

## `select`

`select` waits for the first of several channel operations that can go
ahead, does it, and runs its arm:

```tygin
fn first_of(a: &receiver[int], b: &receiver[int], stop: &receiver[bool]) -> int =
  select {
    x = recv(a) => x,
    y = recv(b) => 2 * y,
    _ = recv(stop) => 0,
    after(100) => -1,  // nothing came within 100 ms
  }
```

| Arm | Ready when | Then |
|---|---|---|
| `x = recv(rx) => e` | a message is waiting | `x` is the message in `e` (`_ = ` or no name drops a scalar) |
| `send(tx, v) => e` | there is room | `v` was sent |
| `closed(rx) => e`, `closed(tx) => e` | the other side is gone for good ([Closing](#closing)) | nothing is sent or received |
| `after(ms) => e` | `ms` milliseconds passed and nothing else was ready | at most one; `after(0)` means "do not wait" |

- `select` is an expression. The arms are joined like the arms of a
  `match`: they must have the same type, every arm must use up the same
  linear values, and facts learned in an arm hold afterwards only for
  that arm.
- Endpoints are borrowed while the `select` waits, so an arm may close
  them. Messages to send and the timeout are computed first, in order,
  before waiting.
- If several operations are ready, the choice is **fair**: the runtime
  starts its scan at a random arm, so each ready arm gets its turn and a
  busy channel cannot starve the others. `after(0)` still fires only
  when no other arm is ready.
- To give one channel priority, ask it first and wait on everything
  only if it has nothing:

  ```tygin
fn next_job(stop: &receiver[bool], jobs: &receiver[int]) -> int =
  select {
    _ = recv(stop) => -1,
    after(0) => select {  // stop had nothing: now wait for either
      _ = recv(stop) => -1,
      j = recv(jobs) => j,
    }
  }
```
- An array, text, record or list message must be named: `a = recv(rx)
  => ...` owns `a` and must use it up in the arm. `send(tx, a)` takes a
  name (not an expression) and moves `a` only if that arm runs, so every
  other arm must use `a` up too:

```tygin
fn offer(tx: &sender[arr(int)], a: arr(int, n)) -> bool =
  select {
    send(tx, a) => true,
    after(0) => {
      free(a);  // nobody had room: drop it instead
      false
    }
  }

fn main() {
  let (tx, rx) = channel[T = arr(int)](1);
  println(offer(tx, arr_new(4, 1)));  // true: the channel had room
  println(offer(tx, arr_new(4, 2)));  // false: it is full now
  let a = recv(rx);
  println(len(a));  // 4
  free(a);
  close(tx);
  close(rx);
}
```

A fan-in loop that serves two producers until both say they are done
is in [examples/select.tgn](../../examples/select.tgn).

## Cancellation

A task cannot be stopped from outside: there is no `kill`, and a task
that is waiting keeps waiting. Cancellation is cooperative. Give the
worker a receiver it never gets a message from, `done`, and have it ask
between steps whether the sender is gone; closing the sender is the
signal:

```tygin
// Never waits: closed(done) is ready once every sender of 'done' is
// closed, and after(0) fires only when no other arm is ready.
fn stopped(done: &receiver[bool]) -> bool =
  select {
    closed(done) => true,
    after(0) => false,
  }

// Counts until it is cancelled (a 'while' without 'decreases' may run
// forever; the cancellation is what ends it).
fn count(done: receiver[bool]) -> int {
  var n = 0;
  var going = true;
  while going invariant 0 <= n && n <= 1000000000 {
    if stopped(done) || n == 1000000000 {
      going = false;
    } else {
      n = n + 1;
      yield_now();  // let other tasks on this worker run
    }
  }
  close(done);
  n
}

fn main() {
  let (stop, done) = channel[T = bool](1);
  let t = spawn count(done);
  sleep_ms(10);
  close(stop);  // cancel
  let n = join(t);
  println(n >= 0);  // true
}
```

- One `stop` sender can cancel many workers: give each a `clone(stop)`
  and close them all, or keep the clones and close the original last.
  The `closed` arm is ready only once every sender is closed.
- The worker decides where it can stop, so it stops in a consistent
  state and frees what it owns; it can also return what it did so far
  (`join` gives it to the canceller).
- A deadline is an `after` arm on the wait for the result: send the
  result over a channel and `select { r = recv(rx) => ..., after(ms) =>
  ... }`; on the timeout, close `stop` and join the worker.
- A worker blocked in a plain `recv` or `send` does not look at `done`:
  wait in a `select` with a `closed(done)` arm instead.

[examples/cancel.tgn](../../examples/cancel.tgn) cancels a search that
does not end by itself after a 20 ms timeout.

## Long loops and `yield_now`

Tasks are not preempted ([The runtime](#the-runtime)): a task keeps its
worker until it waits. A long loop that never waits (a computation, or
a `select` whose `after(0)` arm always fires) holds its worker, and the
tasks queued on that worker wait until it is done or an idle worker
steals them. `yield_now()` in such a loop puts the task behind the other
tasks waiting for its worker and lets them run first; the task goes on
when their turn is over. It costs a context switch, so call it every so
many iterations (`if i % 1024 == 0 { yield_now(); }`), not on every
one. With nothing else to run it returns at once, and in `main`, which
has a thread of its own when there is more than one worker, it does
nothing. It is still not preemption: a loop that does not call it keeps
its worker.

## Deadlocks

If every live task is waiting on a channel (a task waiting in `join`
too), none can ever proceed. The
runtime then prints `tygin: deadlock: every task is waiting on a channel`
and exits with status 3. This and a `recv` with no senders left
([Closing](#closing)) are the runtime checks Tygin programs have:
freedom from deadlock is not proved statically. (The second one cannot
happen on a [counted channel](#counted-channels).)

A task that sleeps, waits for input or output, or waits in a `select`
with an `after` arm can still wake up by itself, so it does not count as
stuck. A `select` whose only arms can never be ready (a `send` to a
closed receiver, a `recv` from a channel with no senders) waits on a
channel forever, so it counts as stuck, and the deadlock check reports
it once nothing else can run. While a [signal watcher](processes.md#signals)
is open, a signal may still arrive, so the check waits instead.

## Input and output

Tasks do their I/O through the runtime's poller, so a task that waits
for the terminal or a pipe parks and its worker runs other tasks:

- `read_int()` and `read_byte()` read stdin. A task that needs more
  input than has arrived parks until stdin is readable. `read_byte()`
  gives the next byte (`0..255`) or `-1` at the end of the input, and
  the checker knows that range, so `-1` must be handled before the
  byte is used as an index. Both share one buffer, so they can be
  mixed, and several tasks can read (each call takes whole tokens or
  bytes).
- `print` and `println` append to an output buffer. When it fills (or a
  line ends, if stdout is a terminal) the printing task writes it out,
  and while the pipe has no room, for example because the reader is
  slow, that task parks instead of blocking its worker; other tasks
  keep printing into a second buffer until that is full too.
  `println(x)` adds its value and the newline in one piece, so lines
  printed by different tasks never mix. Everything is written out when
  the program ends, or before it stops with a runtime error.

- `read_line()` takes a whole line from the same stdin buffer once its
  newline (or the end of the input) has arrived, so tasks reading lines
  at once each get whole lines; `print(t)` of a text goes through the
  output buffers like any other print.
- Files ([Texts and files](text-and-files.md)) are opened with
  `O_NONBLOCK` in programs with tasks: `read_line_from` on a pipe or
  FIFO with no data yet, or `write_text` into a full one, parks the task
  on the poller. Regular files never report "would block", so their
  reads and writes run on the worker (briefly blocking it on a slow
  disk).
- TCP sockets ([Networking](network.md)) are non-blocking in programs
  with tasks: `accept`, `connect_tcp`, `read_text`, `read_line_from`
  and `write_text` on a `conn` park the task on the poller until the
  socket is ready, so a server can run a task per connection.
- Child processes ([Processes and signals](processes.md)): reads and
  writes on their pipes park like a pipe's, and `wait_process` parks the
  task until the child has ended. `watch_signals(SigTerm, SigInt)` gives
  a receiver of signals, so a `select` can wait for a shutdown request
  beside its work.
- Texts are messages too: `channel[T = text](n)` moves owned texts
  between tasks, like arrays.

Programs without `spawn` or channels keep plain blocking stdio
(`printf`, `scanf`, `getchar`) and blocking file descriptors.

## The runtime

The C runtime is included only in programs that use `spawn` or channels,
and they are linked with `-pthread`.

- **Workers.** There are N worker threads: one per online CPU, or
  `TYGIN_WORKERS=N`.
- **Main's thread.** The task running `main` always runs on the process's
  first thread, also after it waited, so `main` may own an OpenGL context
  or a window ([Calling C](ffi.md#threads)). That thread runs nothing
  else (it is in addition to the N workers), so a long task cannot delay
  `main`; a hand-over between `main` and a task wakes another thread. With
  `TYGIN_WORKERS=1` the one thread runs `main` and every task in turn.
- **Work stealing.** Each worker keeps a deque of runnable tasks. It runs
  its own newest task first; when it has none, it steals the oldest task
  from another worker.
- **Tasks** are `ucontext` coroutines. Each has a stack reserved with
  `MAP_NORESERVE`, so memory is committed only as the stack is used, and
  a guard page that turns overflow into `tygin: stack overflow` and a crash, never
  corruption.
  Spawned tasks get `TYGIN_TASK_STACK` (default 64 MiB, without
  transparent huge pages, so a small task takes a few KiB), and the task
  running `main` gets `TYGIN_STACK` (default 1 GiB), as `main` does in a
  program without tasks (see [Deep recursion and the
  stack](recursive-types.md#deep-recursion-and-the-stack)).
- **No preemption.** A task keeps its worker until it waits: on a
  channel operation that cannot go ahead, `sleep_ms`, a `read_int` or
  `read_byte` that needs more input, a `print` that finds stdout full,
  or a `select` with nothing ready, a `join` of a task that is still
  running, or `yield_now()`. A loop that never
  waits (for example a `select` that always finds some arm ready) holds
  its worker, and if every worker runs such a loop, other tasks starve;
  `yield_now()` in the loop lets the worker's other tasks run
  ([Long loops](#long-loops-and-yield_now)).
- **Blocking.** A task that must wait registers itself while holding the
  locks of everything that could wake it, and its worker releases those
  locks only after switching away from the task. A waker needs one of the
  locks, so it always finds the task fully parked, and no wakeup can get
  lost between the task's last check and its sleep.
- **Select.** Every wait is a `select` (plain `send` and `recv` are a
  select of one operation). The task puts a waiter on the queue of every
  channel it waits on, and a timer if it has `after`. Whoever completes
  an operation for it claims the select with one atomic compare-and-swap
  and hands the message over directly, so the woken task never retries,
  and a select that lost the race cannot swallow a wakeup another task
  needed. On waking, the task removes its remaining waiters. The scan
  over the arms starts at a random arm (a per-worker xorshift
  generator); the locks are still taken in address order.
- **Messages** are copied by value into the channel's ring buffer (an
  array or text is its length and data pointer, a record its struct, a
  list its node pointer), so a move costs no allocation. A channel of
  messages that own memory keeps a drop function (freeing an array's
  data, or calling the record's or enum's `tl_drop_*`) for messages
  that nobody can receive any more.
- **Close.** `close` updates the endpoint counts under the channel's
  lock and, under the same lock, wakes the waiters the close lets go:
  `closed` arms, plain sends (dropping their messages) and plain recvs
  (which then stop the program). A select checks its arms and queues
  its waiters while holding all its channel locks, so a close comes
  either before the check, which then sees it, or after the waiters
  are queued, where it finds them. No wakeup is lost.
- **Poller.** A thread started on first use sleeps in `epoll_wait` on
  Linux, in `kevent` on macOS (`poll(2)` elsewhere), until a waited-for
  file descriptor is readable or writable or the next timer is due,
  and wakes those tasks. A device that `kqueue` does not take, such as
  `/dev/tty`, is watched with `select`. Timers live in a binary heap. The poller
  serves stdin for `read_int`/`read_byte` and stdout for `print`, and
  is stopped and joined when the program ends.
- **Output.** stdout is never made non-blocking (that would change it
  for other processes sharing it). Instead the writing task asks
  `poll` whether there is room and writes at most `PIPE_BUF` bytes at a
  time, which a pipe that has room takes without blocking. If another
  process fills the same pipe between the check and the write, the
  write may still block that worker for a while.

The runtime supports ThreadSanitizer and AddressSanitizer: building the
emitted C with `-fsanitize=thread` or `-fsanitize=address` announces
every switch between stacks to the sanitizer (main's large stack too).
For ASan this matters beyond false positives: its fast unwinder only
walks frames inside the stack it knows, and LeakSanitizer drops a leak
whose allocation has no stack trace, so without the annotations leaks
of memory allocated by tasks or main would go unreported. A program the runtime stops on an
error (a deadlock, a `recv` with no senders left) is not leak-checked:
its stuck tasks still own their values.

`tests/stress/run.sh [RUNS]` exercises the runtime: a 1000-task ring,
64 producers selecting over send arms with array producers, timeouts and
500 sleepers, 100 peers selecting on both ends of their channels, a
task blocked on stdin while another ticks, hundreds of tasks blocked in
plain sends and `closed` arms when the other side closes, fair choice
between always-ready arms (each must win at least 30% of 10000
selects), a printer filling a pipe nobody reads for a second while a
ticker on the same single worker finishes first, counted channels (a
300-worker fan-in, a 100-stage pipeline, a `select` merge, and counted
senders that keep sending after their receiver stopped), records owning arrays and lists sent by plain
sends and `select` arms, many of them dropped or left buffered when the
receiver closes, `main` staying on its thread while busy tasks hold every
worker, tasks returning arrays and records through join handles
(and a tree of tasks joining their own), CPU loops that `yield_now()`,
and a `recv`, a `select` and a `join` that can never complete
(exit status 3). Each program is built
plain, with ThreadSanitizer, with AddressSanitizer and UBSan, and with
the `poll(2)` fallback (`-DTLRT_POLL_FALLBACK`), and run with 1, 2 and
all workers. Every run must print the expected output and exit with the
expected status, with no sanitizer report (ASan runs with leak
detection and `fast_unwind_on_malloc=0`). It takes a few minutes with
`RUNS=2`, so it is not part of `tests/run.sh`; run it after changing
`internal/cgen/runtime.go`.
