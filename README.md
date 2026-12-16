# Tygin

Tygin is a small systems language with dependent
types over integers, linear (use-exactly-once) arrays, and proofs that
are checked and then erased. Programs compile to plain C with no runtime
checks (unless you ask for them in code that is not proved yet). Proof obligations go to an SMT solver (Z3), so most of the
arithmetic proofs happen automatically.

Tygin is an independent, clean-room implementation and is
licensed under **MIT**.

```tygin
fn search(a: &arr(int, n), key: int, lo: nat, hi: int) -> (r: int)
  requires lo <= hi && hi <= n
  ensures -1 <= r && r < n
  decreases hi - lo
{
  if lo == hi {
    -1
  } else {
    let mid = lo + (hi - lo) / 2;
    let v = a[mid];  // proven in bounds; no runtime check
    if v == key {
      mid
    } else if v < key {
      search(a, key, mid + 1, hi)
    } else {
      search(a, key, lo, mid)
    }
  }
}
```

## Quick start

Requirements: Go 1.22+, a C compiler (gcc or clang) and `z3` on PATH
(`pip install z3-solver` installs the binary).

```sh
go build -o tygin ./cmd/tygin
./tygin run examples/arrays.tgn
./tygin check examples/bsearch.tgn     # verify only
./tygin emit-c examples/hello.tgn      # inspect the generated C
./tygin run -g examples/hello.tgn      # debug build: gdb/lldb see .tgn lines
./tygin run apps/scores.tgn           # a program that imports two library files
./tygin run apps/inventory.tgn        # qualified imports: import "lib/stock" as stock
./tygin test examples/testing.tgn       # run the file's `test fn`s
./tygin bench examples/kernels.tgn   # time the file's `bench fn`s (ns/op)
./tygin run apps/mesh_stl.tgn -- ring.stl  # a torus as a binary STL file, sizes and offsets proved
./tygin fmt -check apps/scores.tgn    # canonical formatting (tygin fmt FILE rewrites)
./tygin lsp                             # language server for your editor
tests/run.sh                            # examples + rejection tests
go test ./...
```

## Language tour

| Feature | Syntax |
|---|---|
| Indexed ints | `int(n + 1)`; plain `int` means "some int"; `nat` means `int` with a value ≥ 0 |
| Constants | `const CELLS = WIDTH * HEIGHT`, `const SEED: u64 = 7`: in code, contracts and types (`&arr(u8, CELLS)`) ([docs/language/basics.md](docs/language/basics.md#constants)) |
| Program variables in types | `fn get(a: &arr(int, n), i: int) requires i < n` (`i` refers to its value) |
| Implicit indices | an unbound name in a parameter type, like `n` above, becomes a universally quantified index |
| Pre/postconditions | `requires P`, `ensures Q`, named results `-> (r: int)`, or `result` |
| Existential results | `-> arr(int, m) ensures m == 2 * n` |
| Termination | `decreases e`, checked at every recursive call, including calls between mutually recursive functions and lemmas; `decreases m, n` is a lexicographic tuple (Ackermann), also for loops ([docs/language/proofs.md](docs/language/proofs.md#termination)) |
| Linear arrays | `arr(T, n)` is owned and must be freed, returned or passed on exactly once |
| Borrowing | `&arr(T, n)` lets a function read and write an array without consuming it |
| Proofs | `lemma` (checked, erased), `axiom` (trusted), `assert` (static, erased) |
| Proof hints | `assert P by { lemma(x); }` (the lemma's facts prove `P`, then are dropped), triggers `forall i {a[i]} :: ...`, `opaque spec fn` + `reveal f;`; `tygin check -stability 5 f.tgn` finds proofs that depend on the solver's luck ([docs/language/specs.md](docs/language/specs.md#proof-hints)) |
| Path sensitivity | `if`, `&&` and `||` add facts on each path, so `i < n && a[i] > 0` is safe |
| Static arguments | `f[k = 3]()` when an index can't be inferred |
| Linear records | `type order(s: State, p) requires p >= 0 { id: int, state: State(s), price: int(p) }`, with indices, an invariant, and use-exactly-once semantics; plain fields carry their values (`o.id = 7; assert o.id == 7`, `ensures j.st == Failed && j.st.code == c`) ([examples/plain_fields.tgn](examples/plain_fields.tgn)) |
| Encapsulation | only functions in `impl order { ... }` can build `order { ... }` or take it apart with `let order { id } = o;` |
| Fields | `o.price` reads a field without consuming `o` |
| Tuples | `-> (paid: order(Paid, p), left: nat)`, `(a, b)`, `let (o, b) = pay(o, bal);`; parameters `fn span(r: (int(lo), int(hi)))` with an index per part, nested `let ((a, b), c) = e;`, and tuples holding arrays or records (linear: taken apart to be used up); `var`s hold tuples (`st = (st.1, st.0 + st.1);`) and `t.0` names a part, also in invariants |
| Enums | `enum State { Created, Paid, Shipped }`; `State(s)` is indexed by its variant, and `type order(s: State, p)` uses an enum as an index sort |
| Payloads and indexed variants | `enum reply(ok: bool) { Fail(code: int) where !ok, Done(value: int) where ok }`; a constructor's indices come from its fields, its `where`, or the expected type (`fn advance(i: int, n: int) -> step(i, n) = ... Stop(0)`), else `Stop[i = 0, n = 5](1)` |
| Specifications | `spec fn sorted(a: arr(int), n: int) -> bool = forall i, j :: ...`; `a[i]`, `old(a)`, updates `a[i := v]` and slices `a[lo..hi]`, proved in bounds (`sorted(a[lo..hi])` with `spec fn sorted(s: seq(int))`, `perm_seq(a[lo..hi], old(a)[lo..hi])`) in contracts; a verified sort and binary search; arrays of simple enums (`arr(Color, n)`) have tracked contents too, their tags (`a[1] = Blue; assert a[1] == Blue;`, `perm`, `map[Color, V]` membership); specifications for any element type: `spec fn count[T: type](a: arr(T), n: int, x: T) -> int`, also `lemma` and `axiom` |
| Lemmas over arrays | `lemma l(a: arr(int), n: nat) requires ... ensures ... decreases n`, called as `l(xs, n)` with the array's current contents |
| Permutations | `import "std/mset"`; `ensures sorted(a, n) && perm(a, old(a), n)`, proved with `swap` and multiset lemmas; `bperm`/`trues` for bool arrays; `import "std/perm"` for floats, structs and generic code: `ensures perm_of(a, old(a), n)`, which `std/order`'s `sort` gives |
| Ghosts | `ghost let s = a;` names a's contents here (a snapshot later writes don't change), `ghost let k = n + 1;` an int, for asserts, invariants and lemma arguments; `ghost var steps = 0;` changes by `ghost steps = steps + 1;` (joined at branches, kept by loop invariants); erased |
| Floats | `fn mean(a: &arr(float, n)) -> float requires n > 0`; `1.5`, `2.0e10`, `sqrt(x)`, `to_float(n)`, `to_int(x)` (truncating, saturating); IEEE doubles, also for the solver: `requires x >= 0.0`, `ensures lo <= r && r <= hi` with NaN, infinities and rounding as IEEE (never assumed away), `inf()`, `-inf()`, `nan()` as exact values, `is_nan(x)`, `x % y` as C's `fmod` (sign of `x`, smaller than `y`), `to_int` of a bounded float as an index; `real(x)` is its exact value in proofs, so a contract can bound the rounding error ([docs](docs/language/floats.md#exact-values-real)); `sin`/`cos`/`atan2` results in their ranges, `a - b != 0.0` for different finite numbers; float fields, payloads and array elements carry their values (`forall k :: 0 <= k && k < n ==> a[k] <= 1.0`, `p[k].x` of an array of C structs, `ensures r.x == a.x + b.x`, `old(p.x)`, invariants like `requires mass > 0.0`); never indices themselves, no implicit int/float mixing; `f32` is the 32-bit C `float` (`0.5f32`, `arr(f32, n)`, `to_f32(x)` rounds, `to_float(x)` widens exactly), modelled with binary32 rounding and never mixed with `float` ([docs/language/floats.md](docs/language/floats.md#f32-32-bit-floats)) |
| Fixed-width integers | `fn luma(c: &rgb) -> u8 = (c.r + c.g + c.b) / 3`: `u8`, `u16`, `u32`, `i8`, `i16`, `i32` are ints with a range, proved where a value is stored as one and known where it is received; arithmetic is on ints and never wraps unless asked (`wrap_u32(h * 33 + c)`; `to_u8(x)` proves the fit); `arr(u8, n)` and fields are stored compactly, and the FFI passes them as `uint8_t`, `int32_t`, ...; a `var` set from a `u8` stays a `u8`; `wrap_u8`/`to_u8` also in specs ([docs/language/overflow.md](docs/language/overflow.md)) |
| u64 | `fn mix(h: u64, b: u64) -> (r: u64) ensures r == wrap_u64((h ^ b) * 1099511628211) = wrap_u64((h ^ b) * 1099511628211)`: unsigned 64-bit integers with C's arithmetic, never mixed with `int` (`to_u64` proves `>= 0`, `to_int` proves `< 2^63`); `+ - * <<` are proved in `0..2^64 - 1` by the overflow mode unless wrapped on purpose with `wrap_u64`, whose value the solver knows exactly (`x mod 2^64`); `>>` is logical; literals above `2^63 - 1` are `u64`; `u64(e)` names the value in a type; `parse_u64`, `u64_to_text`, `to_float`; arrays, fields, `vec[u64]`, `hashmap[u64, V]`, the FFI ([docs/language/overflow.md](docs/language/overflow.md#u64-unsigned-64-bit-integers)) |
| i128 | `fn mul(a: int, b: int) -> (r: i128) ensures r == a * b = to_i128(a) * to_i128(b)`: signed 128-bit integers for exact products and sums, with nothing to bound; `to_int(w)` is proved to fit; `__int128` in C ([docs/language/overflow.md](docs/language/overflow.md#i128-signed-128-bit-integers)) |
| Bitwise operators | `fn low(x: int) -> u8 ensures result == wrap_u8(x) = x & 0xff`; `& \| ^ ~ << >> >>>` on ints with Rust's precedence (`>>>`: the logical shift), hex and binary literals (`0x811c_9dc5`, `0b1010`); literal masks and shifts are exact for the solver (linear `mod`/`div`), `x & y` of two unknowns comes with facts (`0 <= x & m <= m` for `m >= 0`) and identities (`(x ^ y) ^ y == x`, the xor swap) are proved over 64-bit vectors, shift amounts are proved in `0..63`, and the C has no undefined behavior ([docs/language/overflow.md](docs/language/overflow.md#bitwise-operators)) |
| Overflow safety | every runtime operation is proved to stay in int64 (u64: `0..2^64 - 1`, i128: 128 bits); a possible overflow is an error. `overflow warn` in a file (or `--warn-overflow`) makes it a warning, `overflow off` (or `--no-check-overflow`) turns the check off ([docs/language/overflow.md](docs/language/overflow.md#overflow-checking)) |
| Loops | `var i = 0; while i < n invariant i <= n decreases n - i { ...; i = i + 1; }`, with `break` and `continue` |
| Compound assignment | `i += 1;`, `a[k] *= 2;`, `o.n <<= 1;` (`+= -= *= /= %= &= \|= ^= <<= >>= >>>=`): sugar for `x = x op e;`, the same proofs and overflow checks; the place may not contain a call |
| Counted loops | `for i in 0..n invariant s >= 0 { ... }`: bounds evaluated once, `i` immutable and stepped by the loop, bounds invariant and termination supplied; after the loop the invariants hold at `i == n` (for `n >= 0`); `for i in 0..n rev`, `for i in 0..n step 2` (step proved positive) and `for x in a` / `for i, x in a` over arrays and texts, `for x in l` over lists (borrowed; total with a length index) ([docs/language/loops.md](docs/language/loops.md)) |
| Growing buffers | `var buf = arr_new(4, 0); ... buf = grow(buf);`: a `var` can hold an array, which stays linear |
| Collections | `import "std/vec"`; `var v = vec_new(0); for i in 0..n invariant v.n == i { v = vec_push(v, i); }`: a growable `vec[T](n, c)` (also of records and texts), an ordered `map[K, V]` (keys also texts and records, `Ord` by bytes / field by field; values of any type: `map_put` moves in, `map_take` moves out), `set[T]`, a `deque[T]` (also of records and texts) and a `hashmap[K: Hash + Eq, V]` (keys also texts and records, values of any type) in `std/`, verified Tygin code with proved sizes (`vec_get(v, i)` needs `i < n`) and, for int and simple-enum keys, proved membership and sorted keys (`map_has` after `map_insert` is true); every `impl Hash` is checked to hash equal keys alike; a `var` holds the record, `v.n` names its length ([docs/language/collections.md](docs/language/collections.md)); a `slotmap[T](n, c)` names its values by copyable handles that are noticed as stale once the value is removed (`let (h, m) = slotmap_insert(m0, x);`, `slotmap_get(m, h)`; [`examples/slotmap.tgn`](examples/slotmap.tgn)) |
| Generics | `fn last[T: type](a: &arr(T, n)) -> T requires n > 0`, with `T` inferred, or `last[T = int](a)`; checked and compiled once per type (monomorphization) |
| Function values | `fn sort_by[T: Copy](a: &arr(T, n), before: fn(T, T) -> bool)`, called as `sort_by(xs, less)`; values are top-level functions or closures, copied freely (or linear, below), stored in records, enums, arrays (`arr(fn(int) -> int, n)`) and channel messages (`b.on_click(x)` calls through a field), sent to tasks. A type may carry a contract, `fn(x: int) -> (r: int) requires x > 0 ensures r > x`, and a named function becomes a value only where it is proved to fit: `let f: fn(int) -> int = half;` is rejected when `half` takes a `nat` ([docs/language/functions.md](docs/language/functions.md)) |
| Closures | `let k = 10; vec_map(v, \|x\| x * k); climb(\|x\| x + k, 0)`: a closure keeps a copy of the locals it uses, and what is known about them there (`k == 10`) is known in its body, which is checked against the expected function type's contract (`fn(x: int) -> (r: int) ensures r > x`); with at most four small copyable captures (a tuple of them counts per part) a closure is an ordinary copyable `fn`; one that captures an array, a record, a function value or more is linear: an `own fn` (the values move in, its body reads them, it is called through a borrow and `free`d; it may keep state in its own copies of captured `var`s and change the arrays and records it captured) or a `once fn` (its one call uses it up, and its body owns what it captured); a `fn` converts to `own fn`/`once fn` and an `own fn` to `once fn`, and function types are type arguments, contracts included (`option[fn() -> int]`, `vec[own fn(int) -> int]`, `option[fn(x: int) -> int requires x > 0]`) ([docs/language/functions.md](docs/language/functions.md#closures)) |
| Bounds | `fn max[T: Ord + Copy](a: T, b: T) -> T`, `[T: Eq]`, `[T: Copy]`, `[T: Ord + Show]`: a bounded generic is checked once against its bounds (`<` on a `T: Eq` is an error in the declaration; only `Copy` lets it copy or drop a `T`, since texts and records are `Ord` too), and `max("a", "b")` is rejected at the call: "type 'str' does not satisfy 'Ord'". `std/order.tgn` has generic `max`, `min`, `clamp` (texts too), `max_of`, and `sort`, which ensures its result is in order (`in_order(a, n)`; floats when none is a NaN) and a permutation |
| Traits | `trait Shape { fn area(s: &Self) -> int ensures result >= 0 }`, `impl Shape for rect { fn area(r: &rect(w, h)) -> int ensures result == w * h = r.w * r.h }`, `fn total[T: Shape + Eq](...)`: user-defined bounds whose impls are proved to refine the trait's contract (require less, ensure more); `area(x)` resolves at compile time to the impl for the concrete type; methods may have default bodies (checked once against the trait), static methods make values (`fn zero() -> Self`, called as `zero[Self = int]()`, from the expected type `let z: int = zero();`, or `T.zero()` in a generic; `std/default` has `Default`), contracts may speak about `Self` values (held by every impl, proved at each concrete use), associated types let each impl choose a type (`trait Iter { type Item; fn next(it: &Self) -> option[Self.Item] }`, `impl Iter for countdown { type Item = int; .. }`, `fn sum[I: Iter, I.Item: Add + Copy](it: &I) -> I.Item`, or fixed: `fn total[I: Iter[Item = int]](it: &I) -> int`, `arr(dyn Iter[Item = int], n)`), `trait Sub: Super` declares supertraits, and `impl[T: Hash] Hash for option[T]` implements a trait for every instance at once (no overlapping impls); generic types take bounds too (`type map[K: Ord, V: Copy]`); trait objects `dyn Shape` dispatch at run time: `dyn Shape(r)` packs any value whose type has the impl, so `arr(dyn Shape, n)` (built with `arr_empty`/`arr_push`) is a mixed array of shapes, and each call is checked against the trait's contract ([docs/language/traits.md](docs/language/traits.md#trait-objects)) |
| Green threads | `spawn worker(chunk, clone(tx));` with linear `sender[T]`/`receiver[T]` channels; arrays move into tasks, so no data races; M:N work-stealing runtime; `main` keeps the process's main thread (OpenGL, windows) |
| Join handles | `let t = spawn squares(10); ... let a = join(t);`: `spawn f(x)` gives a linear `task[T]` that must be joined exactly once, and `join` gives `f`'s result (arrays and records move back) with what `f`'s `ensures` says about it for the arguments it was spawned with ([docs/language/concurrency.md](docs/language/concurrency.md#join-handles)) |
| Cancellation, `yield_now` | a worker stops when its `done` receiver's sender is closed, checked between steps with `select { closed(done) => .., after(0) => .. }`; `yield_now()` lets a long loop give way to its worker's other tasks (tasks are still not preempted) ([docs/language/concurrency.md](docs/language/concurrency.md#cancellation)) |
| `select` | `select { x = recv(rx) => x, send(tx, v) => 0, after(100) => -1 }`: a fair choice among the operations that are ready; arms join like `match` arms |
| Closing | `select { x = recv(rx) => x, closed(rx) => 0 }`: `closed(rx)` is ready once every sender is closed and nothing is left, `closed(tx)` once the receiver is gone; a plain `send` with no receiver drops its message |
| Counted channels | `channel[T = int, n = w * k](4)` gives `sender[int](w * k)` and `receiver[int](w * k)`: each `send`/`recv` proves a message is left, `clone[n = k](tx)` splits the count, and a sender closes only at 0, so a plain `recv` provably never finds the channel empty with no sender left; a `var` holds an endpoint, so `tx = put(tx, x)` runs in a loop with `len(tx)` in its invariant |
| Arrays over channels | `channel[T = arr(int)](4)`: `send(tx, a)` moves `a`, `recv(rx)` gives an owned array of some length; workers return results in arrays |
| Records and lists over channels | `channel[T = part, n = 4](4)`: `send(tx, mk(k, s))` moves a record (with the arrays and lists it owns), `recv(rx)` gives an owned one with fresh indices and the record's invariant, so `parts[p.k] = p.sum` needs no check; linear enums (`channel[T = list]`) move the same way |
| Generic types | `enum option[T: type] { None, Some(value: T) }`, `type pair[A: type, B: type] { ... }`; `None` typed from context; records, texts and arrays as type arguments (`option[text]`, `result[order, E]`, `option[arr(int)]`: linear like what they hold; a text's or array's length comes through as an index) |
| Errors as values | `fn sum(a: &text(i), b: &text(j)) -> result[int, parse_error] { let x = number(a)?; let y = number(b)?; Ok(x + y) }`: `result[T, E]` and `option[T]` are built in, `e?` returns the `Err` (`None`) from the function, also from inside loops; `convert fn from_perr(e: perr) -> app_error = Parse(e)` lets `?` turn one error type into another; an owned linear value alive at a `?` is an error ("'buf' would leak if this '?' returns early") ([docs/language/errors.md](docs/language/errors.md)) |
| Deferred cleanup | `let buf = arr_new(n, 0); defer free(buf);` frees `buf` at every exit of its block (its end, `break`, `continue`, a `?`'s early return); `errdefer free(v);` only when a `?` returns early, for a value returned on success. The checker writes the copies in for you and checks them like hand-written frees: no run-time cost, and a value used up before its deferred free is an error ([docs](docs/language/errors.md#cleanup-with-defer-and-errdefer)) |
| Method calls | `r.area()`, `a.len()`, `v = v.vec_push(x)`, `5.twice().twice()`: `x.f(a)` is `f(x, a)`, with `x` borrowed or moved as `f`'s first parameter says, for any function, trait method, generic or built-in; a record field of function type is still called as `b.on_click(x)`, and a name that is both is an error ([docs/language/basics.md](docs/language/basics.md#method-calls)) |
| Indices through `T` | a result that is one of the inputs keeps its index: `id(5)` is an `int(5)`, `unwrap_or(Some(3), 0)` is an `int(3)` (inferred from the body, then proved per instance) |
| Array slices | `spawn work(slice(a, 0, n / 2), clone(tx));`: `slice(a, i, j)` copies a range of a borrowed array into a new `arr(T, j - i)`, with `0 <= i <= j <= n` proved and element `k` known to be `a[i + k]` |
| Arrays of enums and strings | `arr_new(n, Red)` has type `arr(Color, n)`; `arr(str, n)` |
| Arrays of linear values | `enum slot { Empty, Full(o: order) }`, `let book = arr_new(100, Empty);`: an element is never copied; `book[i]` borrows it (`match book[i] { ... }`, `book[i] == Empty`), `replace(book, i, Full(o))` swaps a new one in and returns the old one, owned; `free(book)` frees every element. `apps/order_book.tgn` keeps 100 state-indexed orders this way |
| Arrays of records and texts | `var book = arr_empty[T = order](8); book = arr_push(book, new_order(1, 30));`: `arr(order, n)` and `arr(text, n)` hold the values themselves; they start empty and grow with `arr_push` (moves the record in) and shrink with `arr_pop` (any array can), `book[i].price` reads in place with the record's invariant, `book[i].price = 5` writes in place (the invariant proved for the new value; `o.state = Paid` on a local record changes its type, `r.id = 7` on a `&` record reaches the caller), `replace` swaps; `vec[order]` and `vec[text]` work the same way (`vec_empty[T = order]()`, `vec_push`, `v.data[i].price`, `vec_replace`) |
| Arrays of arrays | `var g = arr_empty[T = arr(int)](h); g = arr_push(g, arr_new(w, 0));`: rows of any lengths, `g[i][j]` read and written in place and proved in bounds from the tracked `len(g[i])`, rows' contents tracked for rows of ints and texts (`ensures forall i, j :: .. ==> t[j][i] == g[i][j]`), `replace` swaps a row, `vec[arr(int)]` too; rows of texts and records (`arr(arr(text))`, `arr(arr(order))`) too ([docs/language/arrays.md](docs/language/arrays.md#arrays-of-arrays)) |
| Recursive enums | `enum list(n: nat) { Nil where n == 0, Cons(head: int, tail: list(m)) where n == m + 1 }`; linear heap values, so `fn append(a: list(n), b: list(k)) -> list(n + k)` is checked for length and for freeing every node. Types may be mutually recursive: `enum tree { Node(v: int, kids: forest) }` with `enum forest { Nil, Cons(t: tree, rest: forest) }` |
| Parallel loops | `parallel for i in 0..n owns out[i] { out[i] = f(a[i]); }`: iterations on every core with exactly the result of the ordinary loop; proved: no two iterations touch the same cell (also for ranges, `owns img[y * w..(y + 1) * w]`) and the body only computes; `reduce s with +` (`min`, `max`, `&&`, ...) for sums and counts, with the same result, floats included, on any number of threads ([docs/language/parallel.md](docs/language/parallel.md)) |
| Loops over lists | `var cur = l; while cur != Nil invariant cur.n + k == n decreases cur.n { match cur { Cons(h, t) => { ...; cur = t; } } }` walks and frees a list in constant stack; `var p = l` with `l: &list(n)` walks it borrowed. Deep recursion runs on a lazily committed 1 GiB stack (`TYGIN_STACK`) |
| Records that own values | `type portfolio(n, k) requires k > 0 { members: roster(n), limits: arr(int, k) }`: fields hold arrays, lists and records; `p.limits[k - 1]` borrows the field and is proved in bounds by the index; `free(p)` frees it all |
| Writes through fields | `p.limits[i] = v` changes an array inside a record in place (an owned record or a `&` parameter); the contents are part of the record's type, so `type ranks(k) requires sorted(top, k) { top: arr(int, k) }` is an invariant over them, proved again after each write; calls cannot get overlapping places (`f(p, p.limits)`) when they may write one |
| Payloads in contracts | `Numbers(arr_new(3, 7))` then `match p { Numbers(a) => a[2] }`: what a payload holds (an int, bool or float, an array's contents and left-out length, the indices of a record) is known from the constructor to the `match`, and contracts name it (`ensures r == At ==> r.at < n`, `ensures o == Some ==> o.value.n == 4`, `requires c == Full && len(c.xs) > 0`); payloads change only by building a new value ([docs/language/enums.md](docs/language/enums.md)) |
| Exhaustive `match` | `match r { Done(v) => v, Fail(_) => 0 }`; a missing arm must be *proved* impossible, so with `r: reply(true)`, `match r { Done(v) => v }` is complete |
| Owned texts | `fn initial(t: &text(n)) -> int requires n > 0 = byte_at(t, 0)`: `text(n)` is a linear byte string indexed by its length; `concat(a, b)` is a `text(n + m)`, `slice(t, i, j)` needs `0 <= i <= j <= n` proved; `parse_int(t)` gives `IsInt(v)` or `NotInt` |
| Formatted text | `println(f"{name}: {price} at {ratio:.2}, state {s}")`: `f"..."` is an owned `text` with `{expr}` holes (int, float, bool, str, a borrowed text, a simple enum, a record or payload enum), `{n:5}` / `{s:<8}` width, `{x:.3}` float precision, `{{` `}}` braces; `print`/`println`/`write_text` free the temporary themselves ([docs/language/text-and-files.md](docs/language/text-and-files.md)) |
| Equality and printing | `a == b`, `println(x)` and `f"{x}"` on records and enums with payloads, field by field and borrowed: `println(order)` shows `order { id: 3, price: 10 }`, a list `Cons(1, Cons(2, Nil))`; `Eq` and `Show` bounds hold for such types ([docs/language/enums.md](docs/language/enums.md#equality-and-printing)); the checker knows `==` and `<` field by field (`ensures result == p`, `if a == b` gives `a.x == b.x`; [records.md](docs/language/records.md#structural-equality-and-order)) |
| Lines and file I/O | `match read_line() { Eof => ..., Line(t) => ... }`; `match open_read(path) { OpenFailed(code) => ..., Opened(f) => ... }`: a failed open must be handled, and a `file` must be closed (`file 'f' is never closed`); writes are buffered (`flush(f)`, and `close_file` flushes); `open_append`, `open_update` (read and write in place), `open_new` (create-exclusive); `lock_file(f, exclusive)`/`unlock_file(f)` (`flock`; a waiting task sleeps, its worker runs others); `file_perms(path)` and `chmod(path, 0o644)`; `list_dir(path)` gives the sorted names as a linear list `entries(n)` ([docs/language/text-and-files.md](docs/language/text-and-files.md)) |
| Binary files | `import "std/bytes"`: `put_u32le(b, at, x)`, `get_f32le(b, at)`, `text_u16be(t, at)` with the offset proved in range and a get after a put proved to give the value back; `next_u32le(t, p)` reads untrusted input. `write_bytes(f, b)`, `read_bytes(f, b, i, j)` (tells the end from an error), `seek_file`, `file_pos`, `file_size`; `import "std/files"`: `read_file(path, max)` ([docs/language/text-and-files.md](docs/language/text-and-files.md#bytes-and-positions)) |
| Arguments and environment | `for i in 1..arg_count() { let a = arg(i); ... }` (the index proved in range), `match get_env("HOME") { Set(v) => ..., Unset => ... }`; `tygin run f.tgn -- a b` passes arguments ([docs/language/text-and-files.md](docs/language/text-and-files.md#arguments-and-environment)) |
| Dates | `import "std/time"`; `let d = date_from_unix(t)` (a proved-valid UTC `date`, leap years included), `date_format(d)` gives `2026-12-11T10:00:00Z`, `date_parse(t)` reads it back, `file_info(path)` gives size, kind and mtime ([docs/language/time.md](docs/language/time.md)) |
| UTF-8 | `import "std/utf8"`; `match utf8_decode(t, i) { Char(c) => ..., Invalid => ... }` and `i = utf8_next(t, i)` walk a text by code points (a decoded `c` is proved a scalar value, never a surrogate or an overlong form), `utf8_check(t)` is `bool(utf8_valid(t, n))`, `utf8_count(t)`, `utf8_append(t, c)` encodes with a proved round trip and keeps a valid text valid ([docs/language/utf8.md](docs/language/utf8.md)) |
| JSON | `import "std/json"`; `match json_parse(t) { Ok(v) => { println(json_get_int(v, "id")); free(v); } Err(e) => ... }`: a verified parser with error positions, printers and accessors, the value a linear recursive enum ([docs/language/json.md](docs/language/json.md)) |
| Math | `import "std/math"`: `acos`, `asin`, `atan`, `hypot`, `cbrt`, `fmod`, `trunc` with proved ranges (`std/mathf` for `f32`); `float_bits(x)` and `f32_from_bits(b)` for binary formats; `now_ns()` ([docs/language/floats.md](docs/language/floats.md)) |
| Geometry | `import "std/vec3"`, `import "std/mat4"` (also `vec2`, `mat3` for normals, inertia and 2D transforms, `quat` for rotations, and `geom`: `ray3_hit_aabb(r, b)`, `ray3_hit_triangle`, ... are `option`s with a finite `t >= 0`; `bvh` and `grid3` find the hit among thousands of triangles and the neighbours among thousands of points, item numbers proved in range; `predicates` has exact `orient2d`, `incircle`, ... on integer coordinates, `predicates_float` on floats); `vec3_add(a, b)` ensures `r.x == a.x + b.x` (unless NaN), `vec3_try_normalize(v)` is an `option`, and `mat4_mul_point(mat4_translation(t), p)` is proved to be `p + t` exactly for finite values: copyable vectors and column-major OpenGL-style matrices (`mat4_look_at`, `mat4_perspective`, `mat4_inverse`), with `f32` twins `std/vec3f`, `std/mat4f` for GPU buffers ([docs/language/geometry.md](docs/language/geometry.md)) |
| TCP, TLS, Unix and UDP sockets | `match accept(l) { AcceptFailed(code) => ..., Accepted(c) => { spawn serve(c); } }`: `listen_tcp`, `connect_tcp`, TLS through the system's OpenSSL (`connect_tls(host, port)` verifies the certificate and host name, `TlsFailed(reason)`; `listen_tls(host, port, cert, key)`; a TLS conn is a `conn`; client certificates, ALPN and a handshake timeout with `connect_tls_with`/`listen_tls_with`, `tls_alpn(c)`, `tls_peer_verified(c)`), Unix domain sockets (`connect_unix(path)`, `listen_unix(path)`), `set_nodelay`/`set_keepalive`, `read_text(c, max)` (`Data(t)` with `1 <= len(t) <= max` known), `read_line_from(c)`, `write_text(c, x)`, read timeouts (`read_text_within(c, max, ms)`, `wait_readable(h, ms)`), UDP (`bind_udp`, `send_to`, `recv_from`); `conn`, `listener` and `udp` are linear handles (`conn 'c' is never closed`), moved into tasks, and in tasks every wait parks on the poller ([docs/language/network.md](docs/language/network.md)) |
| Child processes and signals | `match spawn_process(argv, Discard, Piped, Inherit) { SpawnFailed(code) => ..., Spawned(p, i, o, e) => { ... wait_process(p) } }`: each stream inherited, discarded or piped, piped ones as linear `file`s (`PipeEnd(f)`, a match needs no other arm), a `process` that must be waited for exactly once (`process 'p' is never waited for`), `kill_process(p, SigTerm)`, an environment and directory with `spawn_process_with`; `watch_signals(SigTerm, SigInt)` gives a `receiver[signal]` for `select`, so a server can shut down cleanly ([docs/language/processes.md](docs/language/processes.md)) |
| Calling C | `extern fn isqrt(x: int) -> (r: int) requires x >= 0 ensures r <= x = "tg_isqrt"`: `requires` proved at each call, `ensures` trusted like an axiom; `extern fn read(px: &arr(u8, n)) writes px` lets C fill a Tygin array; `extern type session drop "session_close"` is an opaque linear handle released by `free`; `extern struct vec2 { x: f32, y: f32 }` is a C struct passed by value (copyable, contracts name its fields: `ensures q.quot * d + q.rem == n`), and `extern struct point[T: type] { x: T, y: T }` is one per `T`; a parameter `f: fn(int, int) -> int` is a C callback, given the name of a top-level function; `link "m"` / `link "glue.c"` adds a library or C file to the build ([docs/language/ffi.md](docs/language/ffi.md)) |
| Operators on extern structs | `operator + = vec3_add`, `operator * = vec3_scale`: `p + v * dt` is `vec3_add(p, vec3_scale(v, dt))`, with the functions' contracts; `std`'s vectors, matrices and quaternions declare theirs ([docs/language/ffi.md](docs/language/ffi.md#operators-on-extern-structs)) |
| Gradual verification | `match try_get(a, i) { Just(v) => v, Nothing => 0 }`, `try_set(a, i, v)`, `try_div(a, b)` test at run time instead of needing a proof; in a `checked fn` (or every fn of a file that starts with a `checked` line) an index, divisor, `match`, overflow, built-in bound or plain callee `requires` whose proof fails gets a runtime check (exit status 4) and proved ones cost nothing; `trusted fn` (with `assume e;`) is a checked fn whose own `ensures` and result indices are not proved, and callers rely on them ([docs/language/gradual.md](docs/language/gradual.md)) |
| Standard library | `import "std/vec"` (also `map`, `set`, `deque`, `hashmap`, `slotmap`, `order`, `mset`, `bytes`, `files`, `vec2`, `vec3`, `mat3`, `mat4`, `quat`, `geom`, `bvh`, `grid3`; map and hash map keys may be texts and records): found wherever your file is, built into `tygin`; `import "std/hashmap" as hm` qualifies it ([docs/tooling.md](docs/tooling.md#the-standard-library)) |
| Files | `import "lib/ints"` at the top of a file brings in every declaration of `lib/ints.tgn` (relative to the importing file); transitive, loaded once, cycles and clashing names are errors. `import "lib/stock" as stock` keeps them qualified: `stock.take(it, 3)`, `stock.item(q)`, `stock.Low` |
| Packages | `tygin pkg init`, `tygin pkg get github.com/you/geom` (the latest `vX.Y.Z` tag), then `import "github.com/you/geom/shapes" as geom`: git repositories fetched into a read-only module cache, versions chosen by minimal version selection over every package's `tygin.pkg`, pinned in `tygin.lock` with the commit and a content hash checked on every load; `replace PATH => ../dir` for local work, no network outside `tygin pkg get` ([docs/packages.md](docs/packages.md)) |

Tools: `tygin test` runs `test fn`s (`expect`, `expect_eq`), `tygin run -g` builds for gdb/lldb with `.tgn` line numbers, `tygin fmt` formats code and `tygin lsp` is a language server with
diagnostics, formatting, hover (showing inferred index types such as
`k: int(n + 1)`), go-to-definition, completion, references, rename,
outline and quick fixes. See
[docs/tooling.md](docs/tooling.md).

Built-ins: `arr_new(n, v)`, `replace(a, i, v)`, `try_get(a, i)`, `try_set(a, i, v)`, `try_div(a, b)`, `free(a)`, `len(a)`, `slice(a, i, j)` (a copy of
elements `i..j-1`, whose contents are known), `print(x)`, `println(x)`,
`read_int()`, `read_byte()` (`-1` at the end of the input), `read_line()`, `sleep_ms(ms)`, `to_u8(x)`/`wrap_u8(x)` (and the other widths), `to_u64(x)`/`wrap_u64(x)`, `to_i128(x)`, `to_float(i)`, `to_f32(x)`, `to_int(x)`,
`sqrt(x)`, `floor(x)`, `ceil(x)`, `fabs(x)` ([docs/language/floats.md](docs/language/floats.md)), texts, files and directories
([docs/language/text-and-files.md](docs/language/text-and-files.md)), TCP, TLS and Unix sockets ([docs/language/network.md](docs/language/network.md)), child processes and signals ([docs/language/processes.md](docs/language/processes.md))
(in tasks, these and a `print` into a full pipe park the task, not its
worker thread).

## What the errors look like

```
error: precondition of 'get' may not hold
  --> tests/fail/pre.tgn:3:64
  |
3 | fn main() { let a = arr_new(4, 7); let k = read_int(); println(get(a, k)); free(a); }
  |                                                                ^
  = 'get' (line 2) requires 0 <= i && i < n
  = cannot prove: 0 <= k && k < 4
  = counterexample: k = -1
```

Every failed proof shows the solver's counterexample in terms of your
own variable names. A failed proof is assumed afterwards, and a type or
linearity error skips only its statement, so one check reports every
independent problem in a function, not just the first.

New to Tygin? Start with [the tutorial](docs/tutorial/README.md), twenty
chapters from a first program to a verified application. The full guide is in [docs/](docs/README.md); [docs/reference.md](docs/reference.md) lists every keyword, built-in and command on one page. See [DESIGN.md](DESIGN.md) for the design and its reasons, and
[ROADMAP.md](ROADMAP.md) for what comes next.
