# Recursive enums: lists and trees

An enum may name itself in a payload. Its values then live on the heap,
and the enum is **linear**: like an array, every value must be used up
exactly once.

```tygin
enum list(n: nat) {
  Nil where n == 0,
  Cons(head: int, tail: list(m)) where n == m + 1,
}

fn length(l: &list(n)) -> int(n) decreases n =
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

## Linearity

An enum is linear when a payload holds the enum itself or another linear
enum. Linear enum values follow the rules for arrays:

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
fn length(l: &list(n)) -> int(n) {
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
  moving it. The other side must be a variant without fields. The checker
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
[examples/list_loops.tygin](../../examples/list_loops.tygin).

## Deep recursion and the stack

Two things keep deep recursion from crashing:

- **Tail calls are loops.** The C compiler (gcc and clang at `-O2`)
  turns a call in tail position into a jump, and also an accumulation
  like `1 + length(t)` or `h + sum(t)`. Matching an owned node frees it
  before the arm runs, so `rev_onto(t, Cons(h, acc))` is a tail call too.
  These run in constant stack.
- **main has a 1 GiB stack.** Calls that are not tail calls, such as
  `Cons(h, append(t, b))` (the node is built after the call returns) or
  `Cons(lo, range(lo + 1, n - 1))`, take a frame per element: about 32
  bytes at `-O2`, so a million elements need some 32 MiB. The program
  runs `main` on a stack reserved with `mmap(MAP_NORESERVE)`, which costs
  address space but memory only for the pages it uses. Its size is
  `TYGIN_STACK` (bytes, or `512M`, `4G`; default `1G`; `0` runs on the
  system's 8 MiB stack). A guard page below it turns an overflow into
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

fn depth[T: type](s: &stack[T](n)) -> int(n) decreases n =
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

- Recursion is direct: an enum can name itself and earlier types, so
  two enums cannot refer to each other.
- Arrays, channels and records cannot hold linear enums. A `var` can
  (see [Walking a list in a loop](#walking-a-list-in-a-loop)).
- Lemmas and axioms cannot take linear enums. State facts about their
  indices instead.
- A borrowing `var` can start only from a `&` parameter or from a field
  bound by matching one, and it walks one way: there is no pointer back
  to a node already passed.
- `print` does not work on linear enums, and `==` only tests the variant
  of a variable against a variant without fields (`cur != Nil`). Use
  `match` to look inside.

## In C

A linear enum is a pointer to a heap node holding the tag and a union of
payloads. A variant with a payload is a `malloc`ed node (out of memory
stops the program). A variant without a payload is a shared static node
that is never freed. An owned `match` frees the node after moving its
fields out, before the arm runs. `cur != Nil` reads the node's tag. A
`var` holding a list is a pointer local. `free(l)` calls a generated `tl_drop_list` that walks the
value. The last recursive field is followed in a loop, and the others are
dropped recursively. No runtime checks are added: the checker has already
proved that every node is freed exactly once.

The full example, with `reverse`, a binary search tree and a stack, is
[examples/lists.tygin](../../examples/lists.tygin).
