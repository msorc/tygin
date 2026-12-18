# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in [docs/limitations.md](docs/limitations.md).

## Next (agreed order)

The reasons, evidence and acceptance tests are in [LLM_PLAN.md](LLM_PLAN.md);
the numbers are its sections.

1. **Measurement.** Harder eval tasks, since the first 22 are saturated, and
   the recorded baseline (1.3).
2. **Use the library.** A smaller skill and `tygin init` (2.3).
3. **Language.** Waiting for approval of their designs: [inferred loop
   bookkeeping](LOOP_INFERENCE_DESIGN.md) (3.1), [derived
   JSON](JSON_DERIVE_DESIGN.md) (3.3), [borrowed
   slices](BORROWED_SLICES_DESIGN.md) (3.4).
4. **Applications.** HTTP and SQLite (4.2); a reference REST service (4.3);
   a first release, with the CI workflows proved on GitHub (4.4).
5. **Windows and cross-compilation.**

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method names derived from the receiver (`v.push` for `vec_push`), preemptive tasks, shared mutable state
and atomics.
