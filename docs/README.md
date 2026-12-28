# Tygin documentation

Tygin is a small systems language with dependent types over integers,
linear (use-exactly-once) resources and proofs that are checked by Z3 and
then erased. Programs compile to plain C with no runtime checks, except
where a program asks for them ([gradual verification](language/gradual.md)).

**Start here: [the tutorial](tutorial/README.md).** Twenty chapters
that teach the language step by step, with runnable programs, the real
diagnostics and exercises with solutions. The pages below are the
reference.

## Guide

### Start here

| Page | What it covers |
|---|---|
| [Tutorial](tutorial/README.md) | Twenty chapters from a first program to a verified application, with exercises |
| [Getting started](getting-started.md) | Installing, the `tygin` command, running tests |
| [Language reference](reference.md) | One page with every keyword, type, operator, statement, built-in function and built-in enum, the standard library modules, the `tygin` commands, flags and environment variables, each linked to its page |

### Basics

| Page | What it covers |
|---|---|
| [Basics](language/basics.md) | Values, constants (`const MAX = 64`), `let`, blocks, `if`, evaluation order, functions, built-ins |
| [Indexed types](language/indexed-types.md) | `int(n)`, implicit indices, `requires`/`ensures`, existential results, path facts |
| [Loops](language/loops.md) | `var` locals and compound assignment (`x += 1`), `var` arrays and records, `while` with `invariant` and `decreases`, counted `for i in lo..hi`, `break`, `continue` |
| [Integers: fixed widths, bits and overflow](language/overflow.md) | `u8`, `u16`, `u32`, `i8`, `i16`, `i32` (ranges proved where values are stored, compact arrays and fields, `to_u8`/`wrap_u8`); `u64`, unsigned 64-bit arithmetic of its own (`to_u64`, `wrap_u64`, `to_int`); `i128`, exact products and sums of ints; bitwise operators `& \| ^ ~ << >> >>>` (`>>>` a logical shift), hex and binary literals; overflow checking: proving arithmetic fits in int64 (an error by default; `overflow warn`/`overflow off` header lines and `--warn-overflow`/`--no-check-overflow` opt out) and how to migrate code written for the old warning default |
| [Floats](language/floats.md) | `float` (C double): literals, IEEE arithmetic, what the checker knows (NaN, infinities, rounding; floats in contracts, exact values with `real(x)`, contents of float arrays), `inf()`/`nan()`, `%` on floats (`fmod`), `is_nan`/`is_finite`, `to_float`/`to_int`, `sqrt`, `pow`, trigonometry, `std/math` (`acos`, `hypot`, `fmod`, ...), the bits of a float, `parse_float`, clocks and random numbers, how floats print |

### Proofs

| Page | What it covers |
|---|---|
| [Proofs](language/proofs.md) | `assert`, ghost lets (`ghost let s = a;`) and ghost vars (`ghost var k = 0;`), lemmas, axioms, termination with `decreases` |
| [Specifications](language/specs.md) | Array contents in contracts, `old(a)`, `a[i := v]`, slices `a[i..j]` and `seq(int)` parameters, `forall`/`exists`, `==>`, `<==>`, `spec fn`, lemmas over arrays, multisets and permutations (`std/mset`, `std/perm`) |
| [Gradual verification](language/gradual.md) | Code that is not proved yet: `try_get`/`try_set`/`try_div`, `checked fn` and `checked` files (runtime checks where proofs fail; prototype first, prove later), `trusted fn` and `assume` |

### Data

| Page | What it covers |
|---|---|
| [Arrays](language/arrays.md) | Linear arrays, borrowing, lending a part `a[i..j]`, names for borrowed places, bounds proofs, element types |
| [Records](language/records.md) | Linear indexed records, invariants, `impl` encapsulation, plain fields tracked by value, structural `==` and `<`, tuples (in fields, arrays, borrows, type arguments, messages) |
| [Enums and match](language/enums.md) | Sum types, indexed variants, exhaustive `match` |
| [Recursive enums](language/recursive-types.md) | Lists and trees: linear heap enums with indices through the recursion |
| [Business rules](language/business-rules.md) | KYC state machines, eligibility decisions and validated input as types |
| [Collections](language/collections.md) | The standard collections in `std/`: growable `vec`, ordered `map` and `set`, `deque`, `hashmap`, `slotmap` (objects named by handles), `option`, sorting and searching (`std/order`: a heapsort proved to sort); collections of records and texts, maps and sets keyed by them; API tables and what is proved |
| [Geometry](language/geometry.md) | `std/vec3` and `std/mat4` (`std/vec3f`, `std/mat4f` for f32): copyable 3D vectors and column-major 4x4 matrices with contracts on every component and operators (`p + v * dt`), transforms, a camera (`mat4_look_at`, `mat4_perspective`, `mat4_project`), `std/vec2`, 3x3 matrices for normals, inertia and 2D transforms (`std/mat3`), rotations as quaternions (`std/quat`), rays, boxes and intersection tests (`std/geom`), `std/bvh` (a tree of boxes: picking, overlaps) and `std/grid3` (points within a radius), exact predicates on integer and float coordinates (`std/predicates`, `std/predicates_float`), and what is and is not proved |

### Generics, traits and functions

| Page | What it covers |
|---|---|
| [Generics](language/generics.md) | Generic functions, enums and records by monomorphization; bounds (`T: Ord`, `Eq`, `Copy`, `Show`) |
| [Traits](language/traits.md) | User-defined bounds: `trait Hash { fn hash(x: &Self) -> int }`, `impl Hash for point`, contracts that impls must refine, default methods, static methods (`fn zero() -> Self`, `T.zero()`, `std/default`), supertraits, associated types (`type Item;`, `I: Iter[Item = int]`, `dyn Tr[Item = int]`), generic impls (`impl[T: Hash] Hash for option[T]`), static dispatch, trait objects (`dyn Shape`: dynamic dispatch, mixed arrays), bounds on generic types |
| [Iterators](language/iterators.md) | `std/iter`: the `Iter` trait (`left`, `next`, `type Item`), iterators over ranges, arrays, vectors, maps and sets, adapters (`iter_map`, `iter_filter`, `iter_filter_map`, `iter_take`, `iter_enumerate`, `iter_zip`, `iter_chain`) and consumers (`iter_count`, `iter_sum`, `iter_fold`, `iter_collect`, `iter_any`, `iter_all`); `for x in it` with termination for every iterator |
| [Function values](language/functions.md) | `fn(int) -> bool` types, passing and storing functions, closures (`\|x\| x + k`) and what they capture, contracts in function types and what a function must fit, calls through values and fields |

### Errors

| Page | What it covers |
|---|---|
| [Error handling](language/errors.md) | The built-in `result[T, E]` and `option[T]`, the `?` operator and `convert fn`, `?` in branches and conditions, linear values at an early return, `defer` and `errdefer`, context on an error (`std/errors`) |

### Text and I/O

| Page | What it covers |
|---|---|
| [Texts and files](language/text-and-files.md) | Owned strings `text(n)` with proved byte and slice bounds, `read_line`, linear `file` handles (read, write, append, update and exclusive opens), failed opens as values, permissions and file locks, buffered writes and `flush`, directories (`list_dir`, `make_dir`, `remove_dir`), bytes to and from an `arr(u8)` (`read_bytes`, `write_bytes`), seeking, whole files (`std/files`) and numbers as bytes (`std/bytes`) |
| [Text tools, paths and arguments](language/text-tools.md) | `std/text`: find, trim, split, words, lines, join, replace, ASCII case, with positions proved good for `slice`; `std/path`: join, clean, dir, base, ext; `std/args`: flags, options, positionals and a usage text |
| [Service libraries](language/service-libraries.md) | `std/hex` and `std/base64` (strict decoding, proved to undo encoding), `std/sha256` (SHA-256, HMAC, PBKDF2, a comparison in constant time), `std/scram` (logins with SCRAM-SHA-256), `std/url` (RFC 3986, percent-encoding, query parameters), `std/csv` (RFC 4180, row by row, with the width proved), `std/log` (structured lines from several tasks), `std/metrics` (counters, gauges and histograms for Prometheus) |
| [SQLite](language/sqlite.md) | `std/sqlite`: linear connections, statements and transactions (freed on every path, rolled back by an early `?`), values by binding only, typed columns with the index proved, errors with SQLite's code and message, use from tasks |
| [PostgreSQL](language/postgres.md) | `std/postgres`: the wire protocol over TLS without libpq, used as `std/sqlite` is: SCRAM-SHA-256, parameters, typed columns, transactions that roll back by themselves, errors with their SQLSTATE, time limits |
| [UTF-8](language/utf8.md) | `std/utf8`: decoding code points at byte offsets (proved in range, no surrogates or overlong forms), validating, counting, walking boundaries and encoding, with per-position specs and a proved round trip |
| [Dates and times](language/time.md) | `std/time`: UTC dates whose validity (leap years included) is proved, Unix seconds to date and back with a proved round trip, weekdays, adding days, ISO 8601 formatting and parsing, time zones (`std/tz`); `file_info` metadata is in Texts and files |
| [JSON](language/json.md) | `std/json`: a verified parser with error positions, compact and pretty printers, accessors and the linear `json` value; `derive Json for order;` encodes and decodes records and enums, with their rules tested and errors that name the place |
| [Processes and signals](language/processes.md) | Child processes: `spawn_process` with argv, environment, directory and each stream inherited, discarded or piped; pipes as linear `file`s, a linear `process` that must be waited for (`wait_process`, `kill_process`), spawn failures as values; `watch_signals` turns SIGTERM, SIGINT, ... into messages for `select` |
| [Networking](language/network.md) | TCP, TLS (`connect_tls`, `listen_tls`, client certificates and ALPN, through the system's OpenSSL), UDP and Unix domain sockets, TCP options, read timeouts (`read_text_within`, `wait_readable`): linear `conn` and `listener` handles, `listen_tcp`/`accept`/`connect_tcp` results as enums, `read_text` with a proved length bound, a task per connection, non-blocking I/O on the poller |
| [HTTP](language/http.md) | `std/http`, `std/http_server`, `std/http_client`: handlers as functions, routes with parameters, JSON bodies, errors with a status, headers that cannot be injected, streaming, state in one closure, limits and timeouts, graceful shutdown, HTTPS, a client with redirects |

### Services

| Page | What it covers |
|---|---|
| [A service, from end to end](service.md) | `apps/stockroom`, a REST service over SQLite to copy from: configuration, domain rules as types, a store, handlers, logs, shutdown on a signal, tests with and without a network, and what of it is proved, tested and trusted |

### Concurrency

| Page | What it covers |
|---|---|
| [Concurrency](language/concurrency.md) | `spawn`, join handles (`task[T]`, `join`), cooperative cancellation, `yield_now`, channels, counted channels (a proved number of messages), arrays, records and lists as messages, `select` and timeouts, the M:N work-stealing runtime and its I/O poller, why there are no data races |
| [Parallel loops](language/parallel.md) | `parallel for i in 0..n owns a[i] { .. }`: iterations on every core with the result of the ordinary loop; `owns` and why its parts never overlap, what an iteration may do, `ensures` and `old(a)`, reductions (`reduce s with +`) and what is known after them, when threads join and what it gains |

### Interop

| Page | What it covers |
|---|---|
| [Calling C](language/ffi.md) | `extern fn` with trusted contracts, linear `extern type` handles with a drop function, C structs by value and their operators (`operator + = vec3_add`), `link` for C libraries and glue files |

### Tooling and internals

| Page | What it covers |
|---|---|
| [Tooling](tooling.md) | `tygin init` (a new project), `import` and multi-file programs, `tygin fmt`, `tygin test` (`test fn`, `expect`), `tygin bench` (`bench fn`, `black_box`), the language server (`tygin lsp`) and editor setup, debugging with `-g`, what a program relies on beyond proofs (`tygin audit`), tests of what is proved (`--hardened`), proof stability (`-stability`) |
| [Packages](packages.md) | Versioned packages from git repositories: the manifest `tygin.pkg`, the lock file `tygin.lock` (commits and content hashes), `import "github.com/you/lib/file"`, minimal version selection, `replace`, the module cache, `tygin pkg get/tidy/verify` |
| [Diagnostics](diagnostics.md) | Reading errors and counterexamples; representative messages of every feature with their fixes; runtime messages and exit statuses |
| [Limitations](limitations.md) | What Tygin does not do yet, by area, with the ways around it |
| [Internals](internals.md) | How the compiler is put together |

See [DESIGN.md](../DESIGN.md) for the rationale and [ROADMAP.md](../ROADMAP.md) for the plans.

## A taste

```tygin
enum State { Created, Paid, Shipped }

fn next(s: State) -> State(t)
  requires s != Shipped  // so 'match' needs no Shipped arm
  ensures t == s + 1
= match s { Created => Paid, Paid => Shipped }

// 'checked': the sum may overflow, so it is tested at run time.
checked fn sum(a: &arr(int, n), i: nat, acc: int) -> int
  requires i <= n
  decreases n - i  // proves termination
{
  if i == n { acc } else { sum(a, i + 1, acc + a[i]) }  // a[i] proved in bounds
}

fn main() {
  let a = arr_new(4, 5);
  println(sum(a, 0, 0));
  free(a);  // forgetting this is a compile error
  println(next(Created));
}
```
