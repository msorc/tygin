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
- Arrays, channels, records and `var`s cannot hold linear enums.
- Lemmas and axioms cannot take linear enums. State facts about their
  indices instead.
- Loops cannot walk a list, because a loop body may not consume outside
  linear values and a `var` cannot hold a list. Use recursion.
- `==` and `print` do not work on linear enums. Use `match`.

## In C

A linear enum is a pointer to a heap node holding the tag and a union of
payloads. A variant with a payload is a `malloc`ed node (out of memory
stops the program). A variant without a payload is a shared static node
that is never freed. An owned `match` frees the node after moving its
fields out. `free(l)` calls a generated `tl_drop_list` that walks the
value. The last recursive field is followed in a loop, and the others are
dropped recursively. No runtime checks are added: the checker has already
proved that every node is freed exactly once.

The full example, with `reverse`, a binary search tree and a stack, is
[examples/lists.tygin](../../examples/lists.tygin).
