# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in [docs/limitations.md](docs/limitations.md).

## Next (agreed order)

The first item decides whether Tygin stays a verified niche language
or becomes a general-purpose language that also verifies.

1. **Standard library.** kqueue on
   macOS.
2. **Tooling.** Windows and
   cross-compilation.

## Everyday language gaps (agreed order)

### A. Small additions

1. Compound assignment (`+= -= *= /= %= &= |= ^= <<= >>=`) on `var`s,
   array elements and fields, as sugar for `x = x op e`.
2. `>>>` (logical shift right) on int and i128.
3. `%` on floats (`fmod` semantics).
4. `inf()`/`nan()` (and f32 forms); text parsing of `inf`, `nan` and hex
   floats.

### B. Prototyping without proofs

1. Overflow in a `checked fn` becomes a runtime check where its proof
   fails.
2. A callee `requires` in a `checked fn` becomes a runtime check where
   its proof fails and it is a plain runtime expression (no quantifiers,
   spec fns or `old`).
3. A per-file `checked` header that makes every function a `checked fn`.
4. A tutorial page: start checked, then prove the checks away.

### C. Operating system (after kqueue)

1. Files: open for append and update, permissions and owner in a stat,
   file locks.
2. Child processes: spawn with argv, env, working directory and pipes;
   a linear handle that must be waited on.
3. Signals: a receiver of SIGINT/SIGTERM/SIGHUP through the poller.
4. Sockets: Unix domain sockets; TCP_NODELAY, SO_REUSEADDR, keepalive.
5. TLS: ALPN, client certificates, handshake timeout for `connect_tls`.

### D. Concurrency

1. Join handles: `spawn` as an expression gives a linear `task[T]`;
   `join(t)` gives `T`.
2. Cancellation: a documented `done`-channel pattern and helpers.
3. Parallel loop reductions in a fixed (deterministic) tree order.
4. `yield_now()` for long-running loops (tasks stay unpreempted).

### E. Type system (design document first, then one at a time)

1. Static trait methods (`fn zero() -> Self`).
2. Associated types in traits.
3. Structural `==` on records known to the checker (field by field for
   tracked fields).
4. Tuples as fields, elements, messages and type arguments.
5. `std/order`'s `sort` proved to return its input in order.

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method lookup by receiver type, preemptive tasks, shared mutable state
and atomics.
