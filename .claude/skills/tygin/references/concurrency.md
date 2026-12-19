# Tasks, channels, parallel loops

## Tasks and channels

```tygin
// Tasks and uncounted channels: producers stop, the consumer drains
// until every sender is closed, and select waits on several things.

fn producer(from: int, count: nat, out: sender[int])
  requires 0 <= from && from <= 1000 && count <= 1000
{
  for i in 0..count {
    send(out, from + i);
  }
  close(out);  // every endpoint is closed exactly once
}

// Borrowing an endpoint (&receiver) is fine in a normal call. 'checked':
// nothing is known of a received int, so the sum is tested at run time.
checked fn drain(rx: &receiver[int]) -> int {
  var s = 0;
  var going = true;
  while going {
    select {
      x = recv(rx) => {
        s = s + x;
      }
      closed(rx) => {
        going = false;  // no sender left and nothing buffered
      }
    }
  }
  s
}

// Arrays move through channels: the type leaves the length out.
fn squares(n: nat, out: sender[arr(int)]) requires n <= 1000 {
  let a = arr_new(n, 0);
  for i in 0..n {
    a[i] = i * i;
  }
  send(out, a);
  close(out);
}

fn main() {
  let (tx, rx) = channel[T = int](4);  // capacity >= 1
  spawn producer(1, 10, clone(tx));
  spawn producer(100, 3, tx);  // the last sender is moved, not cloned
  println(drain(rx));          // 55 + 303
  close(rx);

  let (atx, arx) = channel[T = arr(int)](1);
  spawn squares(5, atx);
  let got = recv(arx);  // owned, some length: check before indexing
  if len(got) > 4 {
    println(got[4]);  // 16
  }
  free(got);
  let late = select {
    b = recv(arx) => {  // an array message must be named and used up
      let k = len(b);
      free(b);
      k
    }
    closed(arx) => -1,  // the sender closed: no more arrays
    after(1000) => -2,  // timeout in ms
  };
  println(late);
  close(arx);
}
```

- `spawn f(args);`: `f` returns unit and takes no `&` parameters; its
  arguments are moved into the task. The program ends when every task
  is done.
- Join handles: `let t = spawn f(args);` (any result type a channel can
  carry, or unit) is a linear `task[T]`; `join(t)` waits and gives the
  result (arrays and records move back), with what `f`'s `ensures` says
  for the spawned arguments while `t` is the handle `spawn` made in this
  function; through a `task[int]` parameter/result, a `var` after a loop
  or a join of branches only the type. Join every handle exactly once
  (`task 't' (task[int]) is never joined`); a handle cannot be borrowed,
  stored in a record/array/channel, captured or used in `select`.

```tygin
fn sum_to(n: int) -> (r: int)
  requires 0 <= n && n <= 1000
  ensures 2 * r == n * (n + 1)
{
  var s = 0;
  for i in 0..n invariant 2 * s == i * (i + 1) {
    s = s + i + 1;
  }
  s
}

fn main() {
  let t = spawn sum_to(100);
  let u = spawn sum_to(10);
  let a = join(t);
  let b = join(u);
  assert a == 5050 && b == 55;  // from sum_to's ensures
  println(a + b);
}
```

- `yield_now()`: lets the other tasks queued on this worker run first;
  tasks are never preempted, so call it every so many iterations of a
  long CPU loop.
- Cancellation is cooperative: the worker gets a `done:
  receiver[bool]` and checks `select { closed(done) => true, after(0)
  => false }` between steps (a helper `fn stopped(done:
  &receiver[bool]) -> bool`); the canceller `close`s the sender, then
  `join`s the worker. A worker in a plain `recv`/`send`/`join` does not
  see it: wait in a `select` with a `closed(done)` arm.
- Uncounted channels: a plain `recv` with no sender left and nothing
  buffered stops the program (status 3); use a `closed(rx)` arm or a
  counted channel. A `send` to a closed receiver drops the message.
- `select` arms: `x = recv(rx) => e`, `send(tx, v) => e`,
  `closed(rx) => e`, `closed(tx) => e`, `after(ms) => e`. It is an
  expression; all arms have one type and use up the same linear values.
- Counted channels: `channel[T = int, n = k](cap)`; parameters
  `out: sender[int](k)`; `send`/`recv` prove the count `> 0` and
  decrement it; `close(tx)` proves it is `0`; loop invariants must state
  `len(tx) == ...`. A counted endpoint cannot be borrowed: take it by value
  and return it with its new count, `fn put(tx: sender[int](k), x: int) ->
  sender[int](k - 1) requires k > 0`. A `var` keeps the count: `var tx = out;
  for i in 0..k invariant len(tx) == k - i { tx = put(tx, i); }`. The next
  section has a complete example.

## Parallel sum over a counted channel of records

`slice(a, i, j)` copies a chunk (proved `0 <= i <= j <= len(a)`), which
moves into the task. A counted channel `channel[T = part, n = 4]`
promises exactly 4 messages: each worker's endpoint `sender[part](1)`
owes one, `close(tx)` needs `len(tx) == 0`, and each `recv` is proved to
find a message. Records travel with their invariant, so `p.chunk` is a
safe index.

```tygin
// Parallel sum: 4 tasks each get their own chunk (a slice, moved into
// the task) and send back a record over one counted channel.
type part(k) requires 0 <= k && k < 4 {
  chunk: int(k),
  sum: int,
}

impl part {
  fn mk(k: int, s: int) -> part(k) requires 0 <= k && k < 4 =
    part { chunk: k, sum: s }
}

// A spawned function owns its arguments (no & params) and returns nothing.
// sender[part](1): this endpoint must send exactly one message.
// 'checked': the sum of any ints may overflow; the rest is proved.
checked fn worker(k: int, a: arr(int, n), out: sender[part](1))
  requires 0 <= k && k < 4
{
  var s = 0;
  for i in 0..n {
    s = s + a[i];
  }
  free(a);
  send(out, mk(k, s));  // moves the record; the count drops to 0
  close(out);           // allowed only when the count is 0
}

checked fn main() {
  let a = arr_new(100, 0);
  for i in 0..100 {
    a[i] = i;
  }
  // Messages are written without indices: T = part, not part(k).
  let (tx, rx) = channel[T = part, n = 4](4);
  for k in 0..4 invariant len(tx) == 4 - k {
    spawn worker(k, slice(a, 25 * k, 25 * k + 25), clone[n = 1](tx));
  }
  close(tx);  // len(tx) == 0 now
  let sums = arr_new(4, 0);
  for got in 0..4 invariant len(rx) == 4 - got {
    let p = recv(rx);       // proved: a message is still owed
    sums[p.chunk] = p.sum;  // in bounds: the invariant came with the record
    free(p);
  }
  close(rx);
  println(sums[0] + sums[1] + sums[2] + sums[3]);  // 4950
  free(sums);
  free(a);
}
```

- Spawned functions take every argument by value (no `&` parameters)
  and return nothing; results come back over channels.
- `clone[n = 1](tx)` splits one message off `tx`'s count; the loop
  invariant must track `len(tx)` (and `len(rx)`), or the loop forgets it.
- For an unknown number of messages use an uncounted channel and a
  `select` with a `closed(rx)` arm ([Tasks and channels](#tasks-and-channels)).

## Parallel loops over shared arrays

`owns` names what an iteration may touch; the parts are proved disjoint.
`ensures` is per iteration and holds for all of them afterwards. A sum,
count, minimum or maximum is a `reduce` clause; anything else goes
through one element per row or block.

- `parallel for i in 0..n owns
  out[i] ensures Q(i) { out[i] = f(a[i]); }` runs them on every core, same
  bits as the plain loop. `owns` (required) lists cells or ranges
  (`img[y * w..(y + 1) * w]`, `r.xs[i]`, whole rows `g[y]`), proved in
  bounds and disjoint between iterations; each iteration may read and
  write only its own part of those arrays (not `a[i - 1]`, not `f(a)`,
  only `len(a)`), everything else outside is read-only except a
  reduction: `parallel for i in 0..n reduce s with + ensures 0 <= s &&
  s <= 1 { if p(a[i]) { s += 1; } }` (ops `+ * min max & | ^ && ||`;
  `s = max(s, e)` needs no import). In the body (and its `ensures`) `s`
  is the iteration's share from the identity, updated only as `s = s op
  e`, never read; int `+` proves `n * share` and `s + n * share` fit;
  afterwards `ensures` bounds on the share bound the sum (`0 <= s <= n`
  here), min/max/&&/|| are exact, a float sum is only a float (the same
  bits with any thread count, not the sequential loop's rounding). No `invariant`, `break`,
  `?`, `rev`, `step`, printing, I/O, clocks, random, tasks, closures, fn
  values or `dyn` in the body or its callees; extern fns only if declared
  `parallel`. `old(a)` there is `a` at the loop's start; after the loop
  `Q` holds for all `i`.

```tygin
// Fills an image row by row and sums it by blocks, on every core.
fn fill(img: &arr(int, n), w: int, h: int)
  requires 0 < w && w <= 10_000 && 0 <= h && h <= 10_000 && n == w * h
{
  parallel for y in 0..h owns img[y * w..(y + 1) * w] {
    for x in 0..w {
      assert y * w + x < (y + 1) * w;  // the hint the range proof needs
      img[y * w + x] = x & 255;
    }
  }
}

fn row_sums(img: &arr(int, n), w: int, sums: &arr(int, h))
  requires 0 < w && w <= 10_000 && h <= 10_000 && n == w * h
  ensures forall y :: 0 <= y && y < h ==> 0 <= sums[y] && sums[y] <= 2_550_000
{
  parallel for y in 0..h owns sums[y]
    ensures 0 <= sums[y] && sums[y] <= 2_550_000
  {
    var s = 0;
    for x in 0..w invariant 0 <= s && s <= 255 * x {
      assert y * w + x < (y + 1) * w && (y + 1) * w <= h * w;
      s = s + (img[y * w + x] & 255);
    }
    sums[y] = s;
  }
}

// A reduction: in the body 'bright' is this row's share (from 0), which
// the 'ensures' bounds; after the loop the count is at most h * w.
fn count_bright(img: &arr(int, n), w: int, h: int) -> (c: int)
  requires 0 < w && w <= 10_000 && 0 <= h && h <= 10_000 && n == w * h
  ensures 0 <= c && c <= h * w
{
  var bright = 0;
  parallel for y in 0..h reduce bright with +
    ensures 0 <= bright && bright <= w
  {
    for x in 0..w invariant 0 <= bright && bright <= x {
      assert y * w + x < (y + 1) * w && (y + 1) * w <= h * w;
      if img[y * w + x] > 200 {
        bright += 1;
      }
    }
  }
  bright
}

fn main() {
  let img = arr_new(640 * 480, 0);
  fill(img, 640, 480);
  println(count_bright(img, 640, 480));
  let sums = arr_new(480, 0);
  row_sums(img, 640, sums);
  var total = 0;
  for s in sums invariant 0 <= total && total <= 2_550_000 * 480 {
    total = (total + (s & 0x3f_ffff)) % 1_000_000_007;
  }
  println(total);
  free(img);
  free(sums);
}
```
