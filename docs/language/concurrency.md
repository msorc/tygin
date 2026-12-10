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

- Messages are copyable scalars: `int`, `bool`, `str` or an enum
  (including instances like `option[int]`).
- Endpoints are linear. Every `sender[T]` and `receiver[T]` must be
  closed exactly once, or handed to a task that closes it. A forgotten one
  is a compile error ("channel endpoint 'rx' (receiver[int]) is never
  closed"). The channel is freed when its last endpoint is closed.
- There is one receiver per channel. Senders can be cloned.
- Functions can take endpoints by value (`out: sender[int]`) or borrow
  them (`rx: &receiver[int]`). Generic functions can take `sender[T]`.

## Deadlocks

If every live task is waiting on a channel, none can ever proceed. The
runtime then prints `tygin: deadlock: every task is waiting on a channel`
and exits with status 3. This is the one runtime check Tygin programs
have: freedom from deadlock is not proved statically.

## The runtime

The C runtime is included only in programs that use `spawn` or channels,
and they are linked with `-pthread`.

- **Workers.** There are N worker threads: one per online CPU, or
  `TYGIN_WORKERS=N`.
- **Work stealing.** Each worker keeps a deque of runnable tasks. It runs
  its own newest task first; when it has none, it steals the oldest task
  from another worker.
- **Tasks** are `ucontext` coroutines. Each has a 4 MiB stack reserved
  with `MAP_NORESERVE`, so memory is committed only as the stack is
  used, and a guard page that turns overflow into a crash rather than
  corruption.
- **Blocking.** A task that must wait is parked on the channel, and its
  worker runs something else.
- **Blocking calls.** `read_int` blocks its worker thread, not just the
  task. There is no I/O poller yet.

The runtime supports ThreadSanitizer: building the emitted C with
`-fsanitize=thread` annotates every context switch.
