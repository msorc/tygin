# 8. Lists and recursion

**Goal:** build linked lists and trees whose sizes live in their types,
walk them by recursion and by loops, and free them exactly once.

Arrays have a length fixed when they are made. Many programs need data
that grows one piece at a time, or has a shape: a playlist, an
expression, a directory tree. In Tygin these are *recursive enums*: an
enum whose variant holds another value of the same enum. You met enums
and `match` in [chapter 6](06-enums-and-match.md) and linear values in
[chapter 5](05-ownership.md); this chapter puts the two together.

## A list with its length in the type

Here is a list of ints, indexed by its length `n`:

```
enum list(n: nat) {
  Nil where n == 0,
  Cons(head: int, tail: list(m)) where n == m + 1,
}
```

Read it as two facts. An empty list (`Nil`) has length 0. A `Cons`
holds a head and a tail of some length `m`, and the whole list is one
longer. `m` is not one of the enum's indices: it is the variant's *own*
index, and the `where` clause ties it to `n`. When you build
`Cons(1, Nil)`, `m` is taken from the tail (0) and `n` follows (1). When
you `match` a `list(n)` and land in the `Cons(h, t)` arm, `t` is a
`list(m)` for a fresh `m`, and the checker knows `n == m + 1`.

`n: nat` says the index is never negative. It is proved where a list is
built and known everywhere else, and recursion depends on it, as you
will see below.

A playlist, with tracks as lengths in seconds:

```tygin
// Track lengths of a playlist, in seconds.
enum list(n: nat) {
  Nil where n == 0,
  Cons(head: int, tail: list(m)) where n == m + 1,
}

// 'checked': the sums may overflow, so they are tested at run time.
checked fn length(l: &list(n)) -> int(n) decreases n =
  match l { Nil => 0, Cons(_, t) => 1 + length(t) }

checked fn total(l: &list(n)) -> int decreases n =
  match l { Nil => 0, Cons(h, t) => h + total(t) }

fn append(a: list(n), b: list(k)) -> list(n + k) decreases n =
  match a { Nil => b, Cons(h, t) => Cons(h, append(t, b)) }

fn main() {
  let side_a = Cons(215, Cons(184, Cons(302, Nil)));
  let side_b = Cons(251, Cons(199, Nil));
  let album = append(side_a, side_b);
  assert album.n == 5;
  println(length(album));
  println(total(album));
  println(album);
  free(album);
}
```

```text
5
1151
Cons(215, Cons(184, Cons(302, Cons(251, Cons(199, Nil)))))
```

Four things to notice:

- `length` returns `int(n)`: the checker proves it counts exactly the
  nodes. In the `Cons` arm it knows `length(t)` is `m` and `n == m + 1`,
  so `1 + length(t)` is `n`.
- `append` returns `list(n + k)`. That is a real promise: `main` can
  `assert album.n == 5`. `album.n` names the index `n` of the variable
  `album`. It exists only in proofs (asserts, invariants, contracts),
  since indices are erased.
- `decreases n` proves each function terminates: every recursive call is
  on the tail, whose length `m` is smaller than `n`, and `n >= 0` because
  of `nat`.
- `println` prints a list as you would write it.

## Lists are linear

A value that names its own enum lives on the heap, so the enum is
*linear*, like an array: every list must be used up exactly once.
Using one up means one of:

- `free(l)`, which frees every node (in a loop, so even a list of a
  million elements needs no stack to free);
- passing it by value to a function that takes `list(n)`, like `append`
  above;
- returning it;
- matching it as an owned value, which takes the node apart.

Forget all of these and the program does not compile. Use a list twice
and it does not compile either ("'side_a' was already used up").

## Borrowed and owned `match`

`match` on a list does one of two different things, depending on
whether you own the value.

**A borrowed match** looks inside without taking anything. `length` and
`total` take `l: &list(n)`, so `match l` binds `t` as a *borrow* of the
tail: it can be read, passed to another `&list` parameter, or matched
again, but not moved, returned or freed. `_` arms and `_` fields are
fine, since nothing is being dropped.

**An owned match** takes the value apart. `append` owns `a`, so
`match a` moves the fields out and frees the node itself before the arm
runs. Each arm now owns the fields it bound and must use them up: in
`Cons(h, t) => Cons(h, append(t, b))`, `t` moves into the recursive
call. Here `_` is forbidden for a linear field and as a catch-all arm,
because it would drop data without freeing it; bind the field and
`free` it.

Both kinds follow the rule you know from `if`: every arm must use up the
same outside linear values. In `append`, `b` is used up in both arms.

## Walking a list with a loop

Recursion takes a stack frame per element, unless the C compiler can
turn it into a loop (more on that below). A `while` loop takes none. Two
kinds of cursor make loops over lists work:

```tygin
enum list(n: nat) {
  Nil where n == 0,
  Cons(head: int, tail: list(m)) where n == m + 1,
}

// The longest track, walking a borrowed list with a cursor.
fn longest(l: &list(n)) -> int requires n > 0 {
  var p = l;
  var best = 0;
  while p != Nil decreases p.n {
    match p {
      Cons(h, t) => {
        if h > best {
          best = h;
        }
        p = t;
      }
    }
  }
  best
}

// Drops the first k tracks: each node is freed as it is matched.
fn skip(l: list(n), k: nat) -> list(n - k) requires k <= n {
  var cur = l;
  for i in 0..k invariant cur.n == n - i {
    match cur {
      Cons(_, t) => {
        cur = t;
      }
    }
  }
  cur
}

// Reverses in place: no new nodes, no stack.
fn reverse(l: list(n)) -> list(n) {
  var cur = l;
  var out = Nil;
  while cur != Nil invariant cur.n + out.n == n decreases cur.n {
    match cur {
      Cons(h, t) => {
        out = Cons(h, out);
        cur = t;
      }
    }
  }
  match cur { Nil => out }
}

fn main() {
  let album = Cons(215, Cons(184, Cons(302, Cons(251, Cons(199, Nil)))));
  println(longest(album));
  let rest = skip(album, 2);
  println(rest);
  let back = reverse(rest);
  println(back);
  free(back);
}
```

```text
302
Cons(302, Cons(251, Cons(199, Nil)))
Cons(199, Cons(251, Cons(302, Nil)))
```

- **A borrowing cursor.** In `longest`, `l` is a `&` parameter, so
  `var p = l;` borrows. `p` can be matched (its fields are borrowed too)
  and moved along with `p = t;`, but never freed. This is sound because
  everything reachable from a `&` parameter belongs to the caller and
  lives for the whole call.
- **An owned cursor.** In `skip` and `reverse`, `var cur = l;` owns the
  list. Matching `cur` uses it up, and `cur = t;` refills it with the
  tail before the iteration ends, which is what lets a loop body use up a
  `var` it did not create.
- **`p != Nil`** tests the variant without moving anything. The checker
  learns from it: inside the loop `p` is a `Cons`, so the `match` needs
  no `Nil` arm; after the loop `p` is `Nil`.
- **`p.n`** names the length of the cursor in invariants and
  `decreases`. `reverse`'s invariant `cur.n + out.n == n` is what proves
  its result is a `list(n)`.
- **After the loop**, an owned cursor still holds a `Nil` that must be
  used up: `match cur { Nil => out }` does it (`free(cur)` would too).
  In `skip` the cursor is the result.

`skip` uses a `for` loop: its invariant `cur.n == n - i` says the
cursor is the list with `i` nodes dropped. Inside the loop, `i < k <= n`
means `cur.n > 0`, so `cur` cannot be `Nil` and the `match` needs one
arm only.

A loop that only reads every element needs no cursor of its own:
`for x in l` walks a list like an array, borrowing it (owned or not)
for the loop. `for i, x in l` also counts, and since `list(n)` carries
its length the loop knows `i < n` inside and `i == n` after it, with no
`decreases`:

```
fn length(l: &list(n)) -> int(n) {
  var k = 0;
  for i, x in l invariant k == i {
    k = k + 1;
  }
  k
}
```

The details are in [Loops: over lists](../language/loops.md#over-lists-for-x-in-l).

## Trees

The same idea gives trees. A binary search tree whose index counts its
nodes:

```tygin
// A binary search tree of ints; the index s counts the nodes.
enum tree(s: nat) {
  Leaf where s == 0,
  Node(left: tree(a), key: int, right: tree(b)) where s == a + b + 1,
}

// 'checked': the sum may overflow, so it is tested at run time.
checked fn size(t: &tree(s)) -> int(s) decreases s =
  match t { Leaf => 0, Node(l, _, r) => size(l) + 1 + size(r) }

fn contains(t: &tree(s), x: int) -> bool decreases s =
  match t {
    Leaf => false,
    Node(l, k, r) => if x < k {
      contains(l, x)
    } else if x > k {
      contains(r, x)
    } else {
      true
    },
  }

// Inserting a key that is already there leaves the size unchanged.
fn insert(t: tree(s), x: int) -> (r: tree)
  ensures s <= r.s && r.s <= s + 1
  decreases s
= match t {
  Leaf => Node(Leaf, x, Leaf),
  Node(l, k, r) => if x < k {
    Node(insert(l, x), k, r)
  } else if x > k {
    Node(l, k, insert(r, x))
  } else {
    Node(l, k, r)
  },
}

// Prints the keys in order.
fn walk(t: &tree(s)) decreases s {
  match t {
    Leaf => {}
    Node(l, k, r) => {
      walk(l);
      print(k);
      print(" ");
      walk(r);
    }
  }
}

fn main() {
  var t = Leaf;
  for x in 0..10 invariant t.s <= x {
    t = insert(t, x * 7 % 10);
  }
  t = insert(t, 3);
  walk(t);
  println();
  println(size(t));
  println(contains(t, 4));
  println(contains(t, 42));
  free(t);
}
```

```text
0 1 2 3 4 5 6 7 8 9 
10
true
false
```

- `Node` has two own indices, `a` and `b`, one per subtree, and its
  `where` says the size is `a + b + 1`. In the `Node` arm both `a` and `b`
  are smaller than `s`, so `decreases s` works for calls on either side.
- `insert` cannot promise an exact size: inserting a key that is already
  there changes nothing. Its result type `(r: tree)` means "a tree of some
  size", and the `ensures` bounds that size with `r.s`. The loop in
  `main` uses the same name, `t.s`, in its invariant.
- `var t = Leaf;` holds a tree like a `var` holds an array.
  `t = insert(t, x)` moves the old tree into the call and stores the new
  one.
- `if r == Leaf` in [exercise 3](#exercises) below shows the same
  variant test on a borrowed field.

An enum without indices can be recursive too
(`enum tree { Leaf, Node(left: tree, key: int, right: tree) }`): it is
just as linear, but recursion over it cannot use `decreases`.

## Deep recursion and the stack

Two things keep deep recursion from crashing:

- **Tail calls and accumulations are loops.** gcc and clang at `-O2`
  turn a call in tail position into a jump, and also accumulations like
  `1 + length(t)` and `h + total(t)`. These run in constant stack. (In
  a `checked fn` an accumulation whose overflow is tested at run time
  stays a recursive call.)
- **`main` runs on a 1 GiB stack** that costs memory only for the pages
  it touches. A call that is not a tail call, such as
  `Cons(lo, range(lo + 1, n - 1))` (the node is built after the call
  returns), takes about 32 bytes per element, so a million elements are
  fine.

```tygin
overflow off
// (kept off: a runtime overflow test would keep 'sum' from becoming a loop)

enum list(n: nat) {
  Nil where n == 0,
  Cons(head: int, tail: list(m)) where n == m + 1,
}

// lo, lo + 1, ..., lo + n - 1: Cons is built after the call returns,
// so this takes one stack frame per element.
fn range(lo: int, n: nat) -> list(n) decreases n =
  if n == 0 { Nil } else { Cons(lo, range(lo + 1, n - 1)) }

// The accumulation h + sum(t) is turned into a loop by the C compiler.
fn sum(l: &list(n)) -> int decreases n =
  match l { Nil => 0, Cons(h, t) => h + sum(t) }

fn main() {
  let l = range(1, 1000000);
  println(sum(l));
  free(l);
}
```

```text
500000500000
```

The size comes from the environment variable `TYGIN_STACK` (spawned
tasks use `TYGIN_TASK_STACK`, 64 MiB by default). Shrink it and the
program stops cleanly instead of corrupting memory:

```text
$ TYGIN_STACK=8M ./tygin run range.tgn
tygin: stack overflow (set TYGIN_STACK to a larger size, e.g. TYGIN_STACK=4G)
```

For lists of unbounded length, prefer the loops of the previous
section; they need no stack at all.

## When it goes wrong

Returning a borrowed tail:

```
fn tail_of(l: &list(n)) -> list = match l { Nil => Nil, Cons(_, t) => t }
```

```text
error: cannot move borrowed list 't'
  --> playlist.tgn:6:71
  |
6 | fn tail_of(l: &list(n)) -> list = match l { Nil => Nil, Cons(_, t) => t }
  |                                                                       ^
  = 't' is a part of a borrowed value (bound by a borrowed 'match' or a 'for' over a list): you may read it, but its owner keeps it
```

`t` is part of a value the caller owns. Take `l: list(n)` by value
instead (then free the head node's other fields), or return something
computed from `t`, such as its length.

A catch-all arm on an owned list:

```
fn first(l: list(n)) -> int = match l { Cons(h, _) => h, _ => 0 }
```

```text
error: a '_' arm would drop this list without freeing it
  --> playlist.tgn:8:58
  |
8 | fn first(l: list(n)) -> int = match l { Cons(h, _) => h, _ => 0 }
  |                                                          ^
  = matching an owned list uses it up, so write an arm for each variant, which uses up its fields: Nil => { ... }
  = to keep 'l' and only look at it, borrow it: a function with a parameter 'l: &list' may match it with '_'
```

Write `Nil => 0, Cons(h, t) => { free(t); h }`, or borrow: `l: &list(n)`.

A list that is never used up:

```text
error: list 'album' is never used up
  --> playlist.tgn:11:7
   |
11 |   let album = Cons(215, Cons(184, Nil));
   |       ^
  = 'list' values are linear: free(album), take it apart with 'match', pass it on or return it
```

An index declared `n` instead of `n: nat`:

```text
error: cannot show this recursive call terminates
  --> playlist.tgn:7:41
  |
7 |   match l { Nil => 0, Cons(_, t) => 1 + length(t) }
  |                                         ^
  = at each recursive call the 'decreases' measure must be >= 0 and shrink: its value for the call, t.n, must be less than its value on entry, n
  = cannot prove: n >= 0 on entry, and t.n for this call < n on entry
  = counterexample: t.n = -2, n = -1
  = the measure n is -1 on entry, but it must be >= 0 where the function recurses
```

The counterexample is a "list" of length -1: nothing rules it out. Make
the index `n: nat`.

## Exercises

1. Write `count_over(l: &list(n), limit: int)`, the number of tracks
   longer than `limit` seconds, and prove the result is between 0 and
   `n`.
2. Write `take(l: list(n), k: nat) -> list(k)` with `requires k <= n`:
   the first `k` elements, freeing the rest.
3. Write `max_key(t: &tree(s)) -> int` for a non-empty search tree (the
   largest key is the rightmost one).
4. Rewrite `total` from the first program as a loop, and run it on a
   list of a million elements built by a loop.

<details><summary>Solution</summary>

```tygin
enum list(n: nat) {
  Nil where n == 0,
  Cons(head: int, tail: list(m)) where n == m + 1,
}

// How many tracks are longer than limit seconds.
checked fn count_over(l: &list(n), limit: int) -> (k: int)
  ensures 0 <= k && k <= n
  decreases n
= match l {
  Nil => 0,
  Cons(h, t) => if h > limit {
    1 + count_over(t, limit)
  } else {
    count_over(t, limit)
  },
}

fn main() {
  let album = Cons(215, Cons(184, Cons(302, Nil)));
  println(count_over(album, 200));  // 2
  free(album);
}
```

</details>

<details><summary>Solution</summary>

When `k` is 0 the rest of the list is freed; the arm `Nil` is reached
only with `k == 0`, since `k <= n`.

```tygin
enum list(n: nat) {
  Nil where n == 0,
  Cons(head: int, tail: list(m)) where n == m + 1,
}

// The first k elements; the rest are freed.
fn take(l: list(n), k: nat) -> list(k) requires k <= n decreases n =
  match l {
    Nil => Nil,
    Cons(h, t) => if k == 0 {
      free(t);
      Nil
    } else {
      Cons(h, take(t, k - 1))
    },
  }

fn main() {
  let album = Cons(215, Cons(184, Cons(302, Nil)));
  let first = take(album, 2);
  println(first);  // Cons(215, Cons(184, Nil))
  free(first);
}
```

</details>

<details><summary>Solution</summary>

`r == Leaf` tests the variant of the borrowed right subtree without
moving it. There is no `Leaf` arm: `requires s > 0` rules it out.

```tygin
enum tree(s: nat) {
  Leaf where s == 0,
  Node(left: tree(a), key: int, right: tree(b)) where s == a + b + 1,
}

// The largest key of a search tree is its rightmost one.
fn max_key(t: &tree(s)) -> int requires s > 0 decreases s =
  match t {
    Node(_, k, r) => if r == Leaf { k } else { max_key(r) },
  }

fn main() {
  let t = Node(Node(Leaf, 1, Leaf), 5, Node(Leaf, 8, Leaf));
  println(max_key(t));  // 8
  free(t);
}
```

</details>

<details><summary>Solution</summary>

```tygin
enum list(n: nat) {
  Nil where n == 0,
  Cons(head: int, tail: list(m)) where n == m + 1,
}

// The total length, with a cursor instead of recursion.
checked fn total(l: &list(n)) -> int {
  var p = l;
  var s = 0;
  while p != Nil decreases p.n {
    match p {
      Cons(h, t) => {
        s = s + h;
        p = t;
      }
    }
  }
  s
}

// A million tracks of one second each, built back to front.
fn ones(n: nat) -> list(n) {
  var out = Nil;
  for i in 0..n invariant out.n == i {
    out = Cons(1, out);
  }
  out
}

fn main() {
  let l = ones(1000000);
  println(total(l));  // 1000000
  free(l);
}
```

</details>

## What's next

Every list in this chapter holds ints. [Chapter 9](09-generics-and-traits.md)
makes types and functions generic, so one `stack[T]` serves ints,
enums and records alike.

Reference: [Recursive enums](../language/recursive-types.md) (mutual
recursion, payloads that own arrays and records, how lists look in C),
[Loops](../language/loops.md), [Proofs: termination](../language/proofs.md).
