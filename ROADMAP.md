# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in [docs/limitations.md](docs/limitations.md).

## Next (agreed order)

The reasons, evidence and acceptance tests are in [LLM_PLAN.md](LLM_PLAN.md);
the numbers are its sections.

1. **Trust and measurement.** Remove `overflow off` from examples and docs
   where overflow is not the topic (1.1); record the eval baseline (1.3).
2. **Find and use the library.** A smaller skill and `tygin init` (2.3);
   `check -json`, several files and whole packages (2.4).
3. **Language.** Waiting for approval of their designs: [inferred loop
   bookkeeping](LOOP_INFERENCE_DESIGN.md) (3.1), [derived
   JSON](JSON_DERIVE_DESIGN.md) (3.3), [borrowed
   slices](BORROWED_SLICES_DESIGN.md) (3.4). Fewer restrictions on `?` (3.2).
4. **Applications.** `todo` bodies (4.1); service libraries (4.2); a reference
   REST service (4.3); release binaries and CI (4.4).
5. **Windows and cross-compilation.**

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method names derived from the receiver (`v.push` for `vec_push`), preemptive tasks, shared mutable state
and atomics.
