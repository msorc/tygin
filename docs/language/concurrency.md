# Green threads and channels

`spawn f(args);` runs a call as a *task*. Many tasks run on a small pool
of worker threads, one per core, and they talk over channels. Linearity
makes this race-free: no two tasks can touch the same array or record.

```tygin
fn worker(a: arr(int, n), out: sender[int]) {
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

fn main() {
  let (tx, rx) = channel[T = int](4);
  spawn worker(arr_new(100, 1), clone(tx));
  spawn worker(arr_new(200, 2), clone(tx));
  close(tx);
  println(recv(rx) + recv(rx));  // 500
  close(rx);
}
```

## `spawn`

`spawn f(x, y);` is checked like the call `f(x, y)`, so preconditions are
proved and arguments are moved. In addition:

- `f` must be a function (not a lemma), and it must return nothing,
  since nobody waits for its result. Results come back over channels.
- `f` may not take borrowed parameters (`&arr`, `&T`, `&sender[T]`). The
  task may outlive the caller's values, so it must *own* what it uses.

So an array passed to a task is moved into it. The caller can no longer
touch it (`'a' was already used up`), and that is exactly the guarantee
that rules out data races. Tasks share nothing mutable.

The program ends when `main` and every task it started have finished.

## Channels

| Built-in | Type | Meaning |
|---|---|---|
| `channel[T = int](cap)` | `(sender[int], receiver[int])` | A new channel with room for `cap >= 1` messages (proved) |
| `send(tx, v)` | borrows `tx` | Puts `v` in; waits while the channel is full |
| `recv(rx)` | borrows `rx`, gives `T` | Takes the oldest message; waits while it is empty |
| `clone(tx)` | borrows `tx`, gives `sender[T]` | Another sender for the same channel (many producers) |
| `close(e)` | consumes `e` | Drops a sender or the receiver |
| `sleep_ms(ms)` | `ms >= 0` (proved) | Puts the task to sleep; its worker runs other tasks meanwhile |

- Messages are copyable scalars: `int`, `bool`, `str` or an enum
  (including instances like `option[int]`), or arrays of those (see
  below).
- Endpoints are linear. Every `sender[T]` and `receiver[T]` must be
  closed exactly once, or handed to a task that closes it. A forgotten one
  is a compile error ("channel endpoint 'rx' (receiver[int]) is never
  closed"). The channel is freed when its last endpoint is closed.
- There is one receiver per channel. Senders can be cloned.
- Functions can take endpoints by value (`out: sender[int]`) or borrow
  them (`rx: &receiver[int]`). Generic functions can take `sender[T]`.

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
fn squares(from: int, n: nat, out: sender[arr(int)]) {
  let a = arr_new(n, 0);
  var i = 0;
  while i < n invariant 0 <= i && i <= n decreases n - i {
    a[i] = (from + i) * (from + i);
    i = i + 1;
  }
  send(out, a);  // the array now belongs to whoever receives it
  close(out);
}

fn main() {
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
| `after(ms) => e` | `ms` milliseconds passed and nothing else was ready | at most one; `after(0)` means "do not wait" |

- `select` is an expression. The arms are joined like the arms of a
  `match`: they must have the same type, every arm must use up the same
  linear values, and facts learned in an arm hold afterwards only for
  that arm.
- Endpoints are borrowed while the `select` waits, so an arm may close
  them. Messages to send and the timeout are computed first, in order,
  before waiting.
- If several operations are ready, the **first in source order** wins.
  Put a `stop` channel first to make it take priority, or last to drain
  the work before stopping.
- An array message must be named: `a = recv(rx) => ...` owns `a` and must
  use it up in the arm. `send(tx, a)` moves `a` only if that arm runs,
  so every other arm must use `a` up too:

```tygin
fn offer(tx: &sender[arr(int)], a: arr(int, n)) -> bool =
  select {
    send(tx, a) => true,
    after(0) => {
      free(a);  // nobody had room: drop it instead
      false
    },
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
is in [examples/select.tygin](../../examples/select.tygin).

## Deadlocks

If every live task is waiting on a channel, none can ever proceed. The
runtime then prints `tygin: deadlock: every task is waiting on a channel`
and exits with status 3. This is the one runtime check Tygin programs
have: freedom from deadlock is not proved statically.

A task that sleeps, waits for input or waits in a `select` with an
`after` arm can still wake up by itself, so it does not count as stuck.
A task that sends to a channel whose receiver was closed waits forever.

## Input

`read_int()` in a program with tasks does not hold up its worker thread:
a task that needs more input than has arrived parks on the runtime's
poller and its worker runs other tasks until stdin is readable. Programs
without `spawn` or channels keep the plain blocking `scanf`.

## The runtime

The C runtime is included only in programs that use `spawn` or channels,
and they are linked with `-pthread`.

- **Workers.** There are N worker threads: one per online CPU, or
  `TYGIN_WORKERS=N`.
- **Work stealing.** Each worker keeps a deque of runnable tasks. It runs
  its own newest task first; when it has none, it steals the oldest task
  from another worker.
- **Tasks** are `ucontext` coroutines. Each has a stack reserved with
  `MAP_NORESERVE`, so memory is committed only as the stack is used, and
  a guard page that turns overflow into a crash rather than corruption.
  Spawned tasks get `TYGIN_TASK_STACK` (default 64 MiB), and the task
  running `main` gets `TYGIN_STACK` (default 1 GiB), as `main` does in a
  program without tasks (see [Deep recursion and the
  stack](recursive-types.md#deep-recursion-and-the-stack)).
- **No preemption.** A task keeps its worker until it waits: on a
  channel operation that cannot go ahead, `sleep_ms`, a `read_int` that
  needs more input, or a `select` with nothing ready. A loop that never
  waits (for example a `select` that always finds some arm ready) holds
  its worker, and if every worker runs such a loop, other tasks starve.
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
  needed. On waking, the task removes its remaining waiters.
- **Poller.** A thread started on first use sleeps in `epoll_wait` on
  Linux (`poll(2)` on other systems, such as macOS) until a waited-for
  file is readable or the next timer is due, and wakes those tasks.
  Timers live in a binary heap.

The runtime supports ThreadSanitizer: building the emitted C with
`-fsanitize=thread` annotates every context switch.

`tests/stress/run.sh [RUNS]` exercises the runtime: a 1000-task ring,
64 producers selecting over send arms with array producers, timeouts and
500 sleepers, 100 peers selecting on both ends of their channels, and a
task blocked on stdin while another ticks. Each program is built plain,
with ThreadSanitizer, with AddressSanitizer and UBSan, and with the
`poll(2)` fallback (`-DTLRT_POLL_FALLBACK`), and run with 1, 2 and all
workers. Every run must print the expected output with no sanitizer
report. It takes about a minute with `RUNS=2`, so it is not part of
`tests/run.sh`; run it after changing `internal/cgen/runtime.go`.
