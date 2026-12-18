# 14. Concurrency

**Goal:** run work in parallel tasks, move arrays and records between
them over channels, wait on several things at once with `select`, prove
how many messages a channel carries, see why linear values rule out
data races, and spread a loop over every core with `parallel for`.

## Tasks

`spawn f(args);` runs a call as a *task*, a green thread. Many tasks run
on a pool of worker threads, one per core, and switch only when they
wait. A spawn is checked like the call `f(args)` (preconditions proved,
arguments moved), plus two rules:

- In the statement `spawn f(args);`, `f` returns nothing: nobody waits
  for a result. To get one back, keep the task's *join handle* (below)
  or send it over a channel.
- `f` takes no borrowed (`&`) parameters: a task may outlive the values
  of the code that spawned it, so it must *own* what it uses.

The program ends when `main` and every task have finished.

`let t = spawn f(args);` gives a `task[T]`, where `T` is `f`'s result
type. `join(t)` waits until the task is done and gives its result,
with `f`'s `ensures`. A handle is linear, so every task started this way
is joined exactly once:

```tygin
// The task owns its part, frees it, and gives its count back.
fn count_zeros(part: arr(int, n)) -> (r: int) ensures 0 <= r && r <= n {
  var c = 0;
  for i, x in part invariant 0 <= c && c <= i {
    if x == 0 {
      c += 1;
    }
  }
  free(part);
  c
}

fn main() {
  let n = 1000000;
  let a = arr_new(n, 0);
  for i in 0..n {
    a[i] = i % 7;
  }
  let t1 = spawn count_zeros(slice(a, 0, n / 2));  // task[int]
  let t2 = spawn count_zeros(slice(a, n / 2, n));
  let total = join(t1) + join(t2);  // waits, and keeps the ensures
  assert 0 <= total && total <= n;
  println(total);
  free(a);
}
```

```text
142858
```

Each task gets an owned copy of its half (`slice`), frees it, and
returns its count; `main` keeps `a`.

## Channels and moving data into tasks

`channel[T = int](cap)` makes a channel with room for `cap` messages and
gives a pair `(sender, receiver)`. `send(tx, v)` puts a value in (waiting
while the channel is full), `recv(rx)` takes the oldest out (waiting while
it is empty). Endpoints are linear: each must be closed once with
`close`. Senders can be cloned (`clone(tx)`), so many tasks can feed one
receiver.

Summing an array in two halves:

```tygin
// Sums the two halves of an array in two tasks.
// 'checked': the sums may overflow, so they are tested at run time.
checked fn sum(a: &arr(int, n)) -> int {
  var s = 0;
  for x in a {
    s = s + x;
  }
  s
}

// The task owns its part: it frees it and closes its sender.
fn worker(part: arr(int, n), out: sender[int]) {
  send(out, sum(part));
  free(part);
  close(out);
}

checked fn main() {
  let n = 1000000;
  let a = arr_new(n, 0);
  for i in 0..n {
    a[i] = i % 7;
  }
  let (tx, rx) = channel[T = int](2);
  spawn worker(slice(a, 0, n / 2), clone(tx));  // copies of the halves move in
  spawn worker(slice(a, n / 2, n), tx);         // tx itself moves into the second task
  let total = recv(rx) + recv(rx);
  close(rx);
  println(total);
  println(sum(a));  // the same, computed here
  free(a);
}
```

```text
2999997
2999997
```

- `slice(a, 0, n / 2)` makes an owned copy of the first half, and the
  spawn *moves* it into the task. The task owns it and must free it.
- `clone(tx)` gives the first task its own sender; the second gets `tx`
  itself. Each task closes its sender, and `main` closes the receiver.
- `main` keeps `a`: it gave the tasks copies. Had it passed `a` itself,
  `a` would be gone from `main` ("'a' was already used up").

## Why there are no data races

A data race needs two threads touching the same memory, one of them
writing. In Tygin, every array, text, record and list has exactly one
owner. `spawn` and `send` *move* values: after `spawn worker(a, tx)`,
`main` cannot touch `a` any more, and a task never borrows from its
spawner. So no two tasks ever reach the same mutable value, and the
checker proves it at compile time, with no locks in your code and no
runtime cost. Tasks share nothing mutable; they communicate by sending.

(What is *not* proved is freedom from deadlock: if every task waits on a
channel, the runtime stops the program with `tygin: deadlock: every task
is waiting on a channel`.)

## A worker pool, with counted channels

When the number of messages is known, say so: `channel[T = report, n =
4](4)` is a channel for *exactly* 4 messages. Its endpoints carry how
many are left, `len(tx)` and `len(rx)`, which the checker tracks like an
array length:

- `send` and `recv` prove the count is `> 0` and decrease it;
- `clone[n = j](tx)` splits off a sender owing `j` messages;
- `close(tx)` proves the sender owes nothing (`len(tx) == 0`).

The payoff: a `recv` on a counted channel is proved to find a message,
never "no senders left".

Four workers each summarize a chunk of a batch of orders and report one
record:

```tygin
// A pool of 4 workers over a batch of order amounts. Each worker gets a
// chunk, and reports exactly one record over a counted channel.
// 'checked': the sums are tested at run time; everything else is proved.
type report(k) requires 0 <= k && k < 4 {
  worker: int(k),
  orders: int,
  total: int,
  largest: int,
}

impl report {
  fn new_report(k: int, orders: int, total: int, largest: int) -> report(k)
    requires 0 <= k && k < 4
  = report { worker: k, orders: orders, total: total, largest: largest }
}

checked fn work(k: int, chunk: arr(int, n), out: sender[report](1))
  requires 0 <= k && k < 4
{
  var total = 0;
  var largest = 0;
  for x in chunk {
    total = total + x;
    if x > largest {
      largest = x;
    }
  }
  send(out, new_report(k, n, total, largest));  // the record moves into the channel
  free(chunk);
  close(out);  // proved: this sender owed one message and sent it
}

checked fn main() {
  let n = 10000;
  let amounts = arr_new(n, 0);
  for i in 0..n {
    amounts[i] = 100 + i * 37 % 900;
  }
  let (tx, rx) = channel[T = report, n = 4](4);  // exactly 4 reports
  let size = n / 4;
  for k in 0..4 invariant len(tx) == 4 - k {
    let lo = k * size;
    let hi = if k == 3 { n } else { lo + size };
    spawn work(k, slice(amounts, lo, hi), clone[n = 1](tx));
  }
  close(tx);  // proved: all 4 messages were handed to workers
  free(amounts);
  let totals = arr_new(4, 0);
  var orders = 0;
  var largest = 0;
  for got in 0..4 invariant len(rx) == 4 - got {
    let r = recv(rx);            // proved: a report is still owed
    totals[r.worker] = r.total;  // in bounds: the record's invariant came along
    orders = orders + r.orders;
    if r.largest > largest {
      largest = r.largest;
    }
    free(r);
  }
  close(rx);
  for k in 0..4 {
    println(f"worker {k}: {totals[k]}");
  }
  println(f"{orders} orders, the largest {largest}");
  free(totals);
}
```

```text
worker 0: 1371250
worker 1: 1372550
worker 2: 1373850
worker 3: 1376050
10000 orders, the largest 999
```

- **Records as messages.** `sender[report](1)` carries records, written
  without indices (`report`, not `report(k)`): each message has its own.
  The record moves into the channel with everything it owns. The
  receiver gets "a report with some `k`" plus the record's invariant
  `0 <= k && k < 4`, which is what proves `totals[r.worker]` in bounds.
- **The counts.** The spawn loop's invariant `len(tx) == 4 - k` follows
  `tx` as `clone[n = 1]` splits off one message per worker; after the
  loop `tx` owes nothing and `close(tx)` is allowed. Each worker's
  `close(out)` is proved after its one `send`.
- **The receive loop** proves each `recv` has a message: `len(rx) == 4 -
  got` and `got < 4`.
- `slice(amounts, lo, hi)` needs `0 <= lo <= hi <= n`; the checker
  proves it from `k < 4` and `size == n / 4`.

Tasks are cheap (each stack costs memory only for the pages it touches), so "one task per
chunk" or "one task per connection" is the usual shape of a pool.
`TYGIN_WORKERS=N` sets the number of OS threads that run them.

## `select`: the first of several

`select` waits for the first of several operations that can go ahead,
does it, and runs its arm:

| Arm | Ready when |
|---|---|
| `x = recv(rx) => ...` | a message is waiting |
| `send(tx, v) => ...` | there is room |
| `closed(rx) => ...` | every sender is closed and nothing is left |
| `closed(tx) => ...` | the receiver is closed |
| `after(ms) => ...` | `ms` milliseconds passed with nothing else ready |

A monitor that reports readings, notices silence, and stops when the
sensor is done:

```tygin
// A sensor task sends readings at its own pace, then stops. The monitor
// waits for whichever comes first: a reading, a timeout, or the end.
fn sensor(out: sender[int]) {
  send(out, 21);
  send(out, 22);
  sleep_ms(250);  // the sensor goes quiet for a while
  send(out, 25);
  close(out);
}

// 'checked': the counter may overflow, so it is tested at run time.
checked fn monitor(inp: receiver[int]) -> int {
  var readings = 0;
  var going = true;
  while going {
    select {
      x = recv(inp) => {
        readings = readings + 1;
        println(f"reading {x}");
      }
      after(100) => println("no reading for 100 ms"),
      closed(inp) => {
        going = false;  // no sender left, and nothing buffered
      }
    }
  }
  close(inp);
  readings
}

fn main() {
  let (tx, rx) = channel[T = int](4);
  spawn sensor(tx);
  let k = monitor(rx);
  println(f"{k} readings");
}
```

```text
reading 21
reading 22
no reading for 100 ms
no reading for 100 ms
reading 25
3 readings
```

(The number of "no reading" lines depends on timing.)

- `closed(inp)` is how a consumer learns that its producers are done,
  without knowing how many messages to expect. A plain `recv` on a
  channel with no senders left and nothing buffered would stop the
  program (exit status 3); counted channels rule that out statically.
- `select` is an expression, and its arms are joined like `match` arms:
  same type, same linear values used up.
- When several arms are ready, the choice is fair (random), so a busy
  channel cannot starve the others.
- A `send` to a closed receiver drops the message (freeing it, if it
  owns memory). That lets a consumer stop early without stranding its
  producers ([exercise 2](#exercises)).

Waiting tasks don't hold their worker thread: `recv`, `send`, `select`,
`sleep_ms`, reading stdin and sockets all park the task and let the
worker run others.

### Stopping a task, and signals

A task cannot be stopped from outside; it is asked to stop. Give it a
`done` receiver and let it check between steps with
`select { closed(done) => true, after(0) => false }`: closing the
matching sender is the cancellation, and the task then returns and is
joined. A long computation that never waits calls `yield_now()` now
and then, so other tasks on its worker get to run
([Cancellation](../language/concurrency.md#cancellation),
[examples/cancel.tgn](../../examples/cancel.tgn)).

Signals sent to the program arrive the same way:
`watch_signals(SigTerm, SigInt)` gives a `receiver[signal]`, and a
server's loop selects over its work and that receiver, stopping on the
first signal:

```
select {
  job = recv(work) => { ... }
  s = recv(sigs) => { going = false; }
}
```

See [Signals](../language/processes.md#signals) and
[examples/signals.tgn](../../examples/signals.tgn).

## Parallel loops

Tasks and channels suit jobs that differ, wait or talk to each other.
When the same computation runs over every element of an array,
`parallel for` is simpler: it runs the iterations of a loop on every
core, with no tasks, channels or locks.

```tygin
// Prices in cents, converted to whole euros (rounded down).
fn to_euros(cents: &arr(int, n), out: &arr(int, n))
  ensures forall k :: 0 <= k && k < n ==> out[k] == cents[k] / 100
{
  parallel for i in 0..n owns out[i] ensures out[i] == cents[i] / 100 {
    out[i] = cents[i] / 100;
  }
}

fn main() {
  let cents = arr_new(100_000, 1_250);
  cents[7] = 99;
  let out = arr_new(100_000, 0);
  to_euros(cents, out);
  assert out[0] == 12 && out[7] == 0;
  println(f"{out[0]} {out[7]}");
  free(cents);
  free(out);
}
```

```text
12 0
```

- `owns out[i]` says which part of which array an iteration may write.
  The checker proves each part is in bounds and that no two iterations
  own the same cell. A part can also be a range, such as a row
  `img[y * w..(y + 1) * w]`.
- Everything else from outside the loop is read-only. That is why
  there are no data races, as with linear values and tasks.
- A parallel loop has no `invariant`, because there is no "so far".
  Its `ensures` says what one iteration does, and after the loop it
  holds for every `i`.
- The body may only compute: no printing, I/O, channels, tasks or
  `break`.
- The result is exactly that of an ordinary `for`, floats included,
  whatever the number of threads. `TYGIN_WORKERS=1` runs it on one
  thread.
- A sum, a count, a minimum or a maximum over the iterations is a
  *reduction*: name the var with `reduce total with +` (or `*`, `min`,
  `max`, `&`, `|`, `^`), and each thread adds its share:

```tygin
fn smooth(a: &arr(int, n)) -> int
  requires n <= 1000
{
  var total = 0;
  parallel for i in 1..n owns a[i] reduce total with + {
    a[i] = a[i] / 2;
    total += 1;
  }
  total
}

fn main() {
  let a = arr_new(1000, 8);
  println(smooth(a));
  free(a);
}
```

The two mistakes everyone makes first:

```tygin
fn smooth(a: &arr(int, n))
  requires n <= 1000
{
  var total = 0;
  parallel for i in 1..n owns a[i] {
    a[i] = a[i - 1];
    total = total + 1;
  }
}
```

```text
error: this element of 'a' may belong to another iteration
  --> smooth.tgn:6:14
  |
6 |     a[i] = a[i - 1];
  |              ^
  = this loop says 'owns a[i]', and an iteration may neither read nor write outside of that
  = to read other elements, write the results into a second array
  = cannot prove: i - 1 == i
  = counterexample: i = 1

error: 'total' is shared by the iterations of a parallel loop, so none may change it
  --> smooth.tgn:7:5
  |
7 |     total = total + 1;
  |     ^
  = for a sum, a count, a minimum or a maximum, name it in the loop: 'reduce total with +' (or min, max, ...)
```

The first needs a second array to write into; the second, a
`reduce total with +` in the loop header.

[Parallel loops](../language/parallel.md) has the full rules, sums,
and how the work is spread over the threads.

## When it goes wrong

```
fn peek(a: &arr(int, n)) { println(len(a)); }

fn main() {
  let a = arr_new(10, 1);
  let (tx, rx) = channel[T = int](1);
  spawn worker(a, tx);
  a[0] = 5;
  ...
  spawn peek(b);
  ...
  let (ctx, crx) = channel[T = int, n = 2](2);
  send(ctx, 1);
  close(ctx);
  println(recv(crx) + recv(crx) + recv(crx));
```

```text
error: 'a' was already used up at line 14:16
  --> tasks.tgn:15:3
   |
15 |   a[0] = 5;
   |   ^
  = arrays, texts, files, records and recursive enums are linear: once freed, closed, matched, returned or passed by value, they are gone

error: 'peek' borrows 'a', so it cannot be spawned
  --> tasks.tgn:19:9
   |
19 |   spawn peek(b);
   |         ^
  = a task may outlive the caller's values; pass ownership instead (take 'a' by value and use it up)

error: 'ctx' may still owe messages when it is closed
  --> tasks.tgn:23:9
   |
23 |   close(ctx);
   |         ^
  = a counted sender must send exactly its count before 'close': len(ctx) must be 0 here
  = cannot prove: len(ctx) == 0
  = counterexample: len(ctx) = 1

error: recv on 'crx', which may have no message left to receive
  --> tasks.tgn:24:35
   |
24 |   println(recv(crx) + recv(crx) + recv(crx));
   |                                   ^
  = 'crx' is a counted receiver[int]: len(crx) is the number of messages it has left, and it may receive exactly as many messages as its senders owe
  = cannot prove: len(crx) > 0
  = counterexample: len(crx) = 0
```

The first two are the data-race rules at work: the array moved into the
task, and a task cannot borrow. The last two are the counted protocol:
one message short on the sending side, one too many on the receiving
side.

## Exercises

1. Build a two-stage pipeline over counted channels: one task sends
   `1..k`, a second squares each number and forwards it, and `main` sums
   the squares. Every `recv` and `close` must be proved.
2. Race two tasks computing the same answer, print the first that
   arrives and close the receiver. What happens to the slower task's
   message?
3. Make the monitor give up after three timeouts in a row.

<details><summary>Solution</summary>

A counted receiver is passed by value, like a counted sender; each loop
states the counts it changes.

```tygin
// A two-stage pipeline over counted channels: 1..k, squared, summed.
// 'checked': x * x and the sum are tested at run time; the rest is proved.
fn numbers(k: nat, out: sender[int](k)) {
  for i in 0..k invariant len(out) == k - i {
    send(out, i + 1);
  }
  close(out);
}

checked fn squares(k: nat, inp: receiver[int](k), out: sender[int](k)) {
  for i in 0..k invariant len(inp) == k - i && len(out) == k - i {
    let x = recv(inp);
    send(out, x * x);
  }
  close(inp);
  close(out);
}

checked fn main() {
  let k = 10;
  let (atx, arx) = channel[T = int, n = k](4);
  let (btx, brx) = channel[T = int, n = k](4);
  spawn numbers(k, atx);
  spawn squares(k, arx, btx);
  var s = 0;
  for i in 0..k invariant len(brx) == k - i {
    s = s + recv(brx);
  }
  close(brx);
  println(s);  // 385
}
```

</details>

<details><summary>Solution</summary>

The slow task's `send` finds the receiver closed and drops the message;
the task then closes its sender and ends. Nothing leaks and nobody
waits forever.

```tygin
// Two strategies race; the first answer wins and the other is dropped.
// 'checked': the arithmetic may overflow, so it is tested at run time.
checked fn slow(x: int, out: sender[int]) {
  sleep_ms(200);
  send(out, x * 2);  // the receiver is gone by now: the message is dropped
  close(out);
}

checked fn fast(x: int, out: sender[int]) {
  send(out, x + x);
  close(out);
}

fn main() {
  let (tx, rx) = channel[T = int](2);
  spawn slow(21, clone(tx));
  spawn fast(21, tx);
  println(recv(rx));  // 42, from fast
  close(rx);          // slow's send will find no receiver
}
```

</details>

<details><summary>Solution</summary>

```tygin
// The monitor gives up after 3 timeouts in a row.
fn sensor(out: sender[int]) {
  send(out, 21);
  sleep_ms(1000);  // stuck
  send(out, 22);
  close(out);
}

// 'checked': the counter may overflow, so it is tested at run time.
checked fn monitor(inp: receiver[int]) -> int {
  var readings = 0;
  var quiet = 0;
  while quiet < 3 {
    select {
      x = recv(inp) => {
        readings = readings + 1;
        quiet = 0;
        println(f"reading {x}");
      }
      after(100) => {
        quiet = quiet + 1;
      }
      closed(inp) => {
        quiet = 3;
      }
    }
  }
  close(inp);  // the sensor's later send is dropped
  readings
}

fn main() {
  let (tx, rx) = channel[T = int](4);
  spawn sensor(tx);
  println(f"{monitor(rx)} readings, then the sensor went quiet");
}
```

```text
reading 21
1 readings, then the sensor went quiet
```

</details>

## What's next

Part 3 starts with [chapter 15](15-specifications.md): specifications
about the contents of arrays, `spec fn`s, quantifiers and lemmas.

Reference: [Concurrency](../language/concurrency.md) (channels, closing
rules, counted channels in full, select, the runtime),
[Parallel loops](../language/parallel.md),
[Networking](../language/network.md) (a task per connection).
