# Recursive enums: lists and trees

An enum may name itself in a payload. Its values then live on the heap,
and the enum is **linear**: like an array, every value must be used up
exactly once.

```tygin
enum list(n: nat) {
  Nil where n == 0,
  Cons(head: int, tail: list(m)) where n == m + 1,
}

// 'checked': the '+' may overflow, so it is tested at run time. The
// result int(n) is still proved.
checked fn length(l: &list(n)) -> int(n) decreases n =
  match l { Nil => 0, Cons(_, t) => 1 + length(t) }

fn append(a: list(n), b: list(k)) -> list(n + k) decreases n =
  match a { Nil => b, Cons(h, t) => Cons(h, append(t, b)) }

fn main() {
  let a = Cons(1, Cons(2, Nil));
  let b = Cons(3, Nil);
  let c = append(a, b);
  println(length(c));  // 3
  free(c);
}
```

The checker proves that `length` returns exactly `n`, that `append`
returns a list of length `n + k`, and that both terminate.

## Indices through the recursion

- A name in a payload type that is not one of the enum's indices, like
  `m` in `tail: list(m)`, is the variant's **own index**. Its `where`
  clause relates it to the enum's indices (`n == m + 1`).
- When a `Cons(h, t)` is built, `m` is taken from the type of `t`, and
  `n` follows from the `where` clause: `Cons(1, Nil)` is a `list(1)`.
- In a `match` arm, the variant's own indices are fresh names and its
  `where` clause is known: in the `Cons(h, t)` arm of a `list(n)`, `t` is
  a `list(m)` with `n == m + 1`. That is what makes `decreases n` work.
- `n: nat` declares an index that is never negative. It is proved when a
  value is built and known for every value. Without it, `decreases n`
  could not show `n >= 0`, since nothing says a list has a length of at
  least zero.
- `list` without arguments means "a list of some length", as with other
  indexed types.

An enum without indices can be recursive too: `enum tree { Leaf,
Node(l: tree, v: int, r: tree) }`. Its recursive fields are written bare
(`tree`) and can hold any variant.

## Mutual recursion

Types may refer to each other in any order. A tree whose children are a
list of trees is two enums, each naming the other:

```tygin
enum tree(s: nat) {
  Node(v: int, kids: forest(k)) where s == k + 1,
}

enum forest(s: nat) {
  Nil where s == 0,
  Cons(t: tree(a), rest: forest(b)) where s == a + b && a > 0,
}

// 'checked' fns: the sums may overflow, so they are tested at run time.
checked fn size(t: &tree(s)) -> int(s) decreases 2 * s =
  match t { Node(_, kids) => 1 + count(kids) }

checked fn count(f: &forest(s)) -> int(s) decreases 2 * s + 1 =
  match f { Nil => 0, Cons(t, rest) => size(t) + count(rest) }

checked fn sum(t: tree(s)) -> int =
  match t {
    Node(v, kids) => v + sums(kids),
  }

checked fn sums(f: forest(s)) -> int =
  match f { Nil => 0, Cons(t, rest) => sum(t) + sums(rest) }

fn main() {
  let leaf = Node(3, Nil);
  let t = Node(1, Cons(Node(2, Nil), Cons(leaf, Nil)));
  println(size(t));  // 3
  println(sum(t));   // 6: sum takes the tree apart and frees every node
}
```

Every enum on a cycle of types is linear. Records may be on the cycle
too (`type node { kids: nodes } enum nodes { ..., Nodes(n: node, rest:
nodes) }`), but a record cannot contain itself through records alone;
see [Records that own values](records.md#records-that-own-values). The
checker proves `size` returns exactly `s` for both types, and that
`size` and `count` terminate: they call each other, so every call
between them must shrink the measure (see
[mutual recursion](proofs.md#mutual-recursion)). `a > 0` in `Cons`
records that a tree has a node, so `rest` is smaller than the forest;
the offset in `2 * s + 1` lets `count` call `size` on a tree as large
as the whole forest. `sum` and `sums` have no `decreases`, so they are
not checked to terminate (a group of functions either all have one or
none do).

## Payloads that own values

A payload may hold an array or a record, which the node then owns. A
list of customer records:

```tygin
type customer(s) requires 0 <= s && s <= 100 {
  id: int,
  score: int(s),
}

impl customer {
  fn new_customer(id: int, score: int) -> customer
    requires 0 <= score && score <= 100
  = customer { id: id, score: score }
}

enum roster(n: nat) {
  Done where n == 0,
  Next(c: customer, rest: roster(m)) where n == m + 1,
}

// Each customer's invariant is known when it is read, so the total is
// at most 100 per customer.
fn exposure(r: &roster(n)) -> (e: int)
  requires n <= 1000
  ensures 0 <= e && e <= 100 * n
  decreases n
= match r { Done => 0, Next(c, rest) => c.score + exposure(rest) }

fn main() {
  let r = Next(new_customer(1, 20), Next(new_customer(2, 40), Done));
  println(exposure(r));  // 60
  free(r);               // frees the nodes and the records in them
}
```

An array payload's length can be an index or a variant's own index
(`Chunk(data: arr(int, k), rest: chunks(m)) where n == m + 1 && k > 0`).
A borrowed `match` binds such parts as read-only borrows; an owned
`match` moves them out, to be used up in the arm.

## Linearity

An enum is linear when a payload holds the enum itself, an array, a
record, or another linear enum, or when it is on a cycle of types.
Linear enum values follow the rules for arrays:

- Passing one by value, returning it, or matching it **moves** it. Using
  it again is an error ("'l' was already used up").
- A value that goes out of scope without being used up is an error
  ("list 'l' is never used up").
- `free(l)` frees a whole value: every node, in a loop, so long lists
  need no stack.
- `&list(n)` borrows. The function may read it, and the caller still owns
  it.

`match` behaves in one of two ways:

- **Matching an owned value** takes it apart. Each arm binds the payload
  fields as owned values, and the node is freed. The fields must be used
  up in the arm, as in `Cons(h, t) => Cons(h, append(t, b))`. A `_` arm, or
  a `_` in place of a linear field, would drop data without freeing it, so
  both are errors: bind the field and `free` it.
- **Matching a borrowed value** (a `&` parameter, or a field from a
  borrowed match) looks inside it. Linear fields are bound as borrows, so
  they can be read or passed to `&` parameters but not moved: `match l {
  Cons(_, t) => t }` is "cannot move borrowed list 't'". `_` arms and `_`
  fields are allowed.

As with `if`, every arm must use up the same outside linear values.

## Walking a list in a loop

Recursion over a list takes one stack frame per element (unless it is a
tail call, see [Deep recursion](#deep-recursion-and-the-stack)). A
`while` loop takes none:

```tygin
enum list(n: nat) {
  Nil where n == 0,
  Cons(head: int, tail: list(m)) where n == m + 1,
}

// A borrowed walk: 'p' steps through a list the caller still owns.
checked fn length(l: &list(n)) -> int(n) {
  var p = l;
  var k = 0;
  while p != Nil invariant k + p.n == n decreases p.n {
    match p {
      Cons(_, t) => {
        k = k + 1;
        p = t;
      }
    }
  }
  k
}

// An owned walk: each node is taken apart and freed on the way.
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
  match cur { Nil => out }  // cur is Nil here; matching it uses it up
}

fn main() {
  let r = reverse(Cons(1, Cons(2, Cons(3, Nil))));
  println(length(r));  // 3
  free(r);
}
```

Four pieces make this work:

- **`cur != Nil`** (or `==`) tests the variant of a variable without
  moving it ([Testing the variant](enums.md#testing-the-variant)). The checker
  learns that variant's `where` clause (`cur.n == 0`) or, for `!=`, that
  one of the other variants' holds (`cur.n == m + 1` for some `m >= 0`),
  so the `match` in the body needs no `Nil` arm and the code after the
  loop knows `cur` is a `Nil`.
- **`cur.n`** names the index `n` of an enum variable in static
  positions: invariants, `decreases`, `assert`, `requires`/`ensures`
  (`-> (r: list) ensures r.n <= n`). Indices are erased, so `cur.n` is not
  a runtime value: "'cur.n' is an index of 'cur': it exists only in
  proofs".
- **An owned `var`** holds a list like a `var` holds an array: matching
  `cur` uses it up, and `cur = t;` gives it the tail. Assigning while the
  old list is still there is "assigning to 'cur' would leak the list it
  holds". At the loop head the checker forgets everything about `cur`
  except the invariant: it is a `list(cur.n)` for a fresh `cur.n >= 0`.
  The body may use `cur` up only if it refills it before the iteration
  ends ("'cur' is used up inside the loop, which may run many times"),
  and after the loop the final `Nil` in `cur` must be used up too
  (`free(cur)` or `match cur { Nil => ... }`).
- **A borrowing `var`**: `var p = l;` where `l` is a `&` parameter (or a
  field bound by matching one) borrows instead of moving. `p` can be
  matched (its fields are borrowed too) and set to another borrowed list
  (`p = t;`), but not moved or freed, and it cannot be given an owned
  list. This is sound because everything reachable from a `&` parameter
  belongs to the caller and stays alive for the whole call, so `p` never
  points to a freed node.

The full set, with `sum`, `contains` (with `break`), `append`, a filter
and lists of a million elements, is
[examples/list_loops.tgn](../../examples/list_loops.tgn).

A walk that only reads the list is shorter as a `for` loop, which
borrows the list (owned or not) for the loop and needs no `var`,
`match` or `decreases` ([Loops: over
lists](loops.md#over-lists-for-x-in-l)):

```
fn length(l: &list(n)) -> int(n) {
  var k = 0;
  for i, x in l invariant k == i {
    k = k + 1;
  }
  k
}
```

## Deep recursion and the stack

Two things keep deep recursion from crashing:

- **Tail calls are loops.** The C compiler (gcc and clang at `-O2`)
  turns a call in tail position into a jump, and also an accumulation
  like `1 + length(t)` or `h + sum(t)`. Matching an owned node frees it
  before the arm runs, so `rev_onto(t, Cons(h, acc))` is a tail call too.
  These run in constant stack. (Not an accumulation in a `checked fn` whose
  overflow is tested at run time: the test comes after the call.)
- **main has a 1 GiB stack.** Calls that are not tail calls, such as
  `Cons(h, append(t, b))` (the node is built after the call returns) or
  `Cons(lo, range(lo + 1, n - 1))`, take a frame per element: about 32
  bytes at `-O2`, so a million elements need some 32 MiB. The program
  runs `main` on a stack reserved with `mmap(MAP_NORESERVE)`, which costs
  address space but memory only for the pages it uses. Its size is
  `TYGIN_STACK` (bytes, or `512M`, `4G`; default `1G`; `0` or a malformed value gives the default; no
  8 MiB system-stack mode). A guard page below it turns an overflow into
  "tygin: stack overflow" and a crash, never corruption. Spawned tasks
  get `TYGIN_TASK_STACK` (default `64M`), and `main` keeps `TYGIN_STACK`
  when the program uses tasks.

Freeing never needs the stack: `free(l)` loops along the last recursive
field.

## Generic recursive enums

```tygin
enum stack[T: type](n: nat) {
  Empty where n == 0,
  Push(top: T, rest: stack[T](m)) where n == m + 1,
}

checked fn depth[T: type](s: &stack[T](n)) -> int(n) decreases n =
  match s { Empty => 0, Push(_, r) => 1 + depth(r) }

fn main() {
  let s = Push("b", Push("a", Empty));
  println(depth(s));  // 2
  free(s);
}
```

A generic enum refers to itself with its own parameters only
(`stack[T]` inside `stack[T]`), so `stack[int]` has finitely many
instances under it. A linear enum can also be a type argument:
`option[list]` is then linear too.

## Restrictions

- Arrays can hold linear enums (`arr(list, n)`: `a[i]`
  borrows an element in place and `replace(a, i, v)` swaps one out; see
  [Arrays of linear values](arrays.md#arrays-of-linear-values)), records
  can (a field read borrows it; see [Records](records.md#records-that-own-values)),
  and so can a `var` (see [Walking a list in a loop](#walking-a-list-in-a-loop)).
  Channels carry them as messages, moved like arrays (`channel[T = list]`;
  see [Concurrency](concurrency.md#sending-records-and-lists)).
- Parts of a borrowed value are read-only: an array bound by a borrowed
  `match` cannot be written or passed to a function that writes it.
- Mutually recursive functions are checked to terminate only when all
  of them have `decreases` (tuples must have the same length in a group).
- Lemmas and axioms cannot take linear enums. State facts about their
  indices instead.
- A borrowing `var` can start only from a `&` parameter or from a field
  bound by matching one, and it walks one way: there is no pointer back
  to a node already passed.
- `print`/`println` and `==` work on linear enums structurally
  (`Cons(1, Cons(2, Nil))`; both sides are only borrowed, see
  [Enums and match](enums.md)); `x == V` with only the name of
  a variant is the cheap tag test (`cur != Nil`, `cur == Cons`).

## In C

A linear enum is a pointer to a heap node holding the tag and a union of
payloads. A variant with a payload is a `malloc`ed node (out of memory
stops the program). A variant without a payload is a shared static node
that is never freed. An owned `match` frees the node after moving its
fields out, before the arm runs. `cur != Nil` reads the node's tag. A
`var` holding a list is a pointer local. `free(l)` calls a generated `tl_drop_list` that walks the
value. The last field of the same enum is followed in a loop, and the
others are dropped recursively: arrays are freed, records go through
their `tl_drop_rec_R`, and nodes of other linear enums through their own
`tl_drop_E` (mutually recursive types call each other). All node types
are declared before any is defined, so types can point to each other. No runtime checks are added: the checker has already
proved that every node is freed exactly once.

The full example, with `reverse`, a binary search tree and a stack, is
[examples/lists.tgn](../../examples/lists.tgn).
