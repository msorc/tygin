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

### E. Type system (design document first, then one at a time)

1. Structural `==` on records known to the checker (field by field for
   tracked fields).
2. Tuples as fields, elements, messages and type arguments.
3. Equality constraints on associated types (`I: Iter[Item = int]`) and
   `dyn` with associated types.
4. std/iter and `for x in it` over iterators.

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method lookup by receiver type, preemptive tasks, shared mutable state
and atomics.
