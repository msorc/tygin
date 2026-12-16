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

## Follow-ups

1. `std/iter`: `iter_enumerate` and `iter_zip` (tuples are type
   arguments now), a plain `iter_filter` and `iter_chain`.
2. `std/order`: an O(n log n) `sort` with the same proved contract
   (insertion sort today).
3. Checked fns: runtime checks for conversions (`to_u8`, `to_u64`,
   `to_int`) and fixed-width stores; argument values in a failed
   precondition's message.

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method lookup by receiver type, preemptive tasks, shared mutable state
and atomics.
