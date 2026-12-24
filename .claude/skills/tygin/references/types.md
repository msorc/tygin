# Enums and records

Generics and traits are in [traits.md](traits.md), tuples and arrays of
records in [arrays.md](arrays.md).

## Types

```tygin
// Enums, indexed enums, generics and records that own arrays.

// A simple enum is indexed by its variant: Color(c) is "a Color that is c".
enum Color { Red, Green, Blue }

fn next(c: Color) -> Color requires c != Blue =
  match c { Red => Green, Green => Blue }  // Blue is unreachable: no arm needed

// Payloads: copyable unless they hold arrays, records or linear enums.
enum shape { Circle(r: nat), Rect(w: nat, h: nat), Dot }

// 'checked': the sides have no bound, so '*' is tested at run time.
checked fn area3(s: shape) -> (a: int) ensures a >= 0 =
  match s {
    Circle(r) => 3 * r * r,
    Rect(w, h) => w * h,
    Dot => 0,
  }

// An array in a payload keeps its contents (and a length left out of
// its type) from the constructor to the match; a borrowed match binds
// it read-only, an owned one moves it out.
enum parcel { NoParcel, Numbers(a: arr(int)) }

fn third() -> int {
  let p = Numbers(arr_new(3, 7));
  match p {
    Numbers(a) => {
      let x = a[2];  // in bounds, and x == 7: known from the constructor
      free(a);
      x
    }
    NoParcel => 0,
  }
}

// Contracts name a payload's array: 'c.a' (or 'c.Numbers.a'), meaningful
// when 'c' is that variant, so state the variant beside it.
fn first_of(c: &parcel) -> int
  requires c == Numbers && len(c.a) > 0
  ensures result == c.a[0]
{
  match c {
    Numbers(a) => a[0],
  }
}

// A scalar payload is part of the value too: 'r.at' in a contract.
enum found { At(at: int), Missing(code: u8) }

fn find(a: &arr(int, n), x: int) -> (r: found)
  ensures r == At ==> 0 <= r.at && r.at < n && a[r.at] == x
{
  var r = Missing(4);
  for i in 0..n rev invariant r == At ==> i < r.at && r.at < n && a[r.at] == x {
    if a[i] == x {
      r = At(i);
    }
  }
  r
}

// An indexed enum: each variant's 'where' is proved when it is built
// and known in its match arm.
enum reply(ok: bool) {
  Fail(code: int) where !ok,
  Done(value: int) where ok,
}

fn safe_div(a: int, b: int) -> reply(b != 0) requires a >= 0 =
  if b == 0 { Fail(1) } else { Done(a / b) }

fn div_nz(a: int, b: int) -> int requires a >= 0 && b != 0 =
  match safe_div(a, b) { Done(v) => v }  // Fail is impossible here

// Generics: monomorphized; T is inferred from the arguments.
enum option[T: type] { None, Some(value: T) }

fn find_first[T: Eq](a: &arr(T, n), x: &T) -> option[int] {
  var r = -1;
  for i in 0..n {
    if a[i] == x {
      r = i;
      break;
    }
  }
  if r < 0 { None } else { Some(r) }  // None typed by the result type
}

fn unwrap_or[T: type](o: option[T], d: T) -> T =
  match o { Some(v) => v, None => d }

// Texts and records are type arguments too; the instance is linear.
fn prefix(t: &text(n), k: int) -> option[text] =
  if 0 < k && k <= n { Some(slice(t, 0, k)) } else { None }

// Bounds: what the body needs from T, checked in the declaration and
// at each call (max("a", "b") is rejected: str has no order). Only Copy
// lets a T be copied or dropped (texts and records are Ord too): add
// '+ Copy', or free what is not returned as here (works for texts too).
fn larger[T: Ord](a: T, b: T) -> T {
  if b < a {
    free(b);
    a
  } else {
    free(a);
    b
  }
}

// A record owning an array; its index is the array's length, and its
// invariant may talk about the array's contents by field name.
type scores(n)
  requires n > 0 && (forall i :: 0 <= i && i < n ==> items[i] >= 0)
{
  owner: str,
  items: arr(int, n),
}

impl scores {
  // Constructors must say what callers may know about the contents.
  fn open(owner: str, n: int) -> scores(n)
    requires n > 0
    ensures forall i :: 0 <= i && i < n ==> result.items[i] == 0
  = scores { owner: owner, items: arr_new(n, 0) }
}

// Field reads borrow (s.items[i]); writes through a field re-prove the
// invariant right there (here: v >= 0 keeps items non-negative).
fn set_score(s: &scores(n), i: int, v: nat)
  requires 0 <= i && i < n
  ensures s.items == old(s.items)[i := v]
{
  s.items[i] = v;
}

fn best(s: &scores(n)) -> (b: int) ensures b >= 0 {
  var b = 0;
  for i in 0..n invariant b >= 0 {
    if s.items[i] > b {
      b = s.items[i];
    }
  }
  b
}

fn main() {
  println(next(Red));  // prints the variant name: Green
  println(area3(Rect(2, 3)));
  println(div_nz(7, 2));
  let cs = arr_new(3, Red);
  cs[2] = Blue;
  println(unwrap_or(find_first(cs, Blue), -1));  // 2 (Eq: ints, bools, simple enums; not str)
  println(larger(Red, Blue));                    // Blue: simple enums are Ord by declaration order
  free(cs);
  let s = open("ann", 3);
  set_score(s, 1, 40);
  assert s.items[1] == 40 && s.items[0] == 0;
  println(best(s));
  println(s.owner);
  free(s);  // frees the record and its array
}
```

- Simple enums and enums with only copyable payloads are copied freely.
- `==`, `!=`, `print`, `println` and `f"{x}"` work on records and enums
  with payloads when all fields do (not `str` for `==`; not files, conns,
  functions): `order { id: 3, price: 10 }`, `Cons(1, Cons(2, Nil))`,
  arrays `[1, 2]`, texts quoted. Operands are borrowed, never moved, but
  a linear temporary (`l == make()`) is rejected as a leak: bind it.
  An enum that holds an array, record, text or linear enum, or is
  recursive, is linear.
- `x == V`, `x != V` with only the variant's name test which variant `x` is
  (`r == Ok`, `o == Some`, `s.state == Failed`), without moving it: do not
  write a `match` that gives `true` and `false`. Both branches know the
  answer: `if r == Ok { match r { Ok(v) => v } } else { 0 }`. To take one
  variant of an owned enum and pass the others on: `if j == Failed { match j
  { Failed(w) => { free(w); Waiting } } } else { j }`. A field is still read
  by `match`, not `r.value`. Name an array element first (`let e = &a[i];`),
  and a call that gives a linear value (`let r = parse(t);`).
- `match` must cover every variant that is not *proved* impossible; `_`
  is a catch-all (not allowed on owned linear enums, which must list
  every variant and use up the fields).
- Records: construction and `let T { f, g: x } = v;` only inside
  `impl T`. A destructuring must name every linear field; scalar fields
  may be left out. `v.f` reads (borrows) anywhere.
- Indices and lengths left out of a field's type (`words: vec[text]`,
  `opts: arr(opt)`) are fixed for each record value: `for i in
  0..vec_len(p.words)` proves `p.words.data[i]`, and contracts name
  `p.words.n` and `len(p.opts)` (of arrays of records too). Those of an
  indexed enum in a field (`r: reply`) are not recorded.
- The bytes of a `text` field are known like the elements of an `arr(int)`
  field: `type code(n) requires up(name, n) { name: text(n) }`, `ensures
  r.name[0] == t[0]`, `p.unit.code[k]`. A test on them is remembered, writes
  into other fields, calls and loops keep them, and `a.name == b.name` gives
  equal bytes. Test the bytes of an f-text or of input before they go into
  such a record. Not known: the texts in an `arr(text)` (lengths only) and a
  text in a variant (`match` on it, or put it in a record).
- Writes through fields (`s.items[i] = v`) are allowed outside the impl
  when the root is owned or a `&` parameter; the record invariant is
  re-proved at once.
- Copyable fields are assigned with `x.f = v`. In an element of an
  array of records (`a[i].price = v`, `v.data[i].price = v`,
  `m.vals[i].price = v`) any index only that field carries takes the
  new value, and the invariant is proved; `a[i].items[k] = v` writes an
  array inside an element, and a call may write one too
  (`fill(a[i].items, 0)`). On a local record the type follows the
  write: `o.price = 40` makes `o` an `order(40)`, `o.state = Paid` an
  `order(Paid, p)` (invariant proved; after a loop that assigns it,
  only the `invariant` is known). A `&` record parameter's own fields
  can be assigned too (the caller sees the write), but an indexed one
  keeps its value (the caller keeps the type); a linear field never.
- Generic records: `type pair[A: type, B: type] { first: A, second: B }`
  with constructors in `impl pair`.

## Modelling domain rules

- **State machines**: a simple enum (`enum State { Created, Paid }`) is
  indexed by its variant, so a record `type order(s: State, p)` with a
  field `state: State(s)` carries its state in its type. Transition
  functions in `impl order` take `order(Created, p)` and return
  `order(Paid, p)`; a guard like `requires s != Shipped` restricts a
  generic transition. Calling a transition in the wrong state is a type
  error. Reading `o.state == Created` in an `if` refines `s` in that
  branch.
- **Invariants on data**: `type t(n) requires P { fields }` proves `P`
  at every construction and every write through a field, and assumes it
  everywhere else. `P` may mention array fields by name (`sorted(items, n)`).
- **Decisions that carry their reason**: `enum reply(ok: bool) {
  Fail(code: int) where !ok, Done(value: int) where ok }` and a result
  type `reply(b != 0)`; a `match` under `requires b != 0` needs no
  `Fail` arm.
- A constructor takes indices its payload and `where` don't fix from the
  expected type: in `fn p(..) -> pval(i, n)`, `PFail(e)` is a
  `pval(i, n)`; elsewhere annotate (`let r: pval(i, n) = ...`) or write
  `PFail[i = i, n = n](e)`.

## Fields and payloads in contracts

- Plain **int, nat, fixed-width, u64, i128 and bool fields** (no index
  in their type: `id: int`, `qty: u8`) carry their values: `o.id = 7; assert o.id == 7`, `ensures o.id
  == old(o.id) + 1`, `d.cur.tries`. So does an **enum in a field**: its
  variant and scalar/float payloads (`requires j.st == Failed &&
  j.st.code > 0`; after `j.st = Running(40)`, `match j.st { Running(p)
  => .. }` needs no other arm). A `&` callee states what it writes in
  `ensures` (the fields it never writes are kept); elements of arrays of
  records are known the same way ([arrays.md](arrays.md)), unless the record holds a
  `str` or a payload enum: then each read is fresh.
- **`==` and `<` on whole records and enums** are known through these
  parts: `a == b` is `a.x == b.x && a.y == b.y` (floats IEEE, so a NaN
  field makes `a == a` false; arrays and texts by length and a `forall`
  over tracked contents; an enum by variant, then that variant's
  payloads), `a < b` compares field by field like the run time (`a.x <
  b.x || a.x == b.x && a.y < b.y`). Contracts compare named values:
  `ensures result == p`, `requires old(r) != r`, `same_value(r, old(r))`
  (NaN equal to itself). Indices no field carries are not compared. A
  part with no static value (an array of records with a `str` or a payload enum, a text in a variant,
  the tail of a list, an indexed enum like `reply(ok)`) makes the
  comparison an error in a contract or `assert` ("'r == a' has no
  static value: 'r.orders' is an array of order, whose contents are not
  tracked"); in code it only leaves the result partly unknown.
- Contents are tracked for `int`, `bool`, `float`, `f32`, extern struct (`a[k].x`) and *simple enum* arrays
  (`enum Color { Red, Green }`: no payloads; contents are the tags, so
  `a[1] = Blue; assert a[1] == Blue;`, `spec fn f(a: arr(Color), n:
  int)`, `perm`/`swap` and `map[Color, V]` membership all work); a read
  from a str or payload-enum array is "some value". Lemmas take
  contents `arr(int)` (or `arr(Color)`, which knows nothing of the tag
  range) plus a separate length, never arrays or lists. An array
  *inside* a payload (`Numbers(a: arr(int))`, a record payload,
  `Some(a)`) keeps its contents and length from the constructor to the
  `match` that takes it out, also through a record's field; a payload
  changes only by an owned `match` and a new value. Contracts name it by
  a path: `requires c == Full && len(c.xs) > 0`, `ensures r == Full &&
  r.xs[0] == 7` (`c.Full.xs` when several variants have `xs`; nested
  `h.b.items`, `o.value` of an `option[arr(int)]`); int, bool and float
  payloads and the indices of a record payload are named too: `ensures
  r == At ==> r.at < n`, `o.value.n` of an `option[box]`; proofs only (at run
  time `match`), and meaningless unless the variant is stated beside it.
  Without one, a `&parcel` parameter may hold any array: check `len(a)`.
