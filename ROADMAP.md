# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in [docs/limitations.md](docs/limitations.md).

## Next (agreed order)

The reasons, evidence and acceptance tests are in [LLM_PLAN.md](LLM_PLAN.md);
the numbers are its sections.

1. **Language.** Waiting for approval of their designs: [borrowed
   slices](BORROWED_SLICES_DESIGN.md) (3.4), [derived
   JSON](JSON_DERIVE_DESIGN.md) (3.3), [inferred loop
   bookkeeping](LOOP_INFERENCE_DESIGN.md) (3.1).
2. **What the reference service ran into** (`apps/stockroom`), by how much it
   hurt. Needs a design: strings over several lines and without escapes (SQL, JSON);
   a run-time test for a variant with fields; invariants over the bytes of a
   text field; a match arm that binds the rest of an owned enum.
3. **Release.** A first one, with the CI workflows proved on GitHub (4.4).
4. **Windows and cross-compilation.**

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method names derived from the receiver (`v.push` for `vec_push`), preemptive tasks, shared mutable state
and atomics.
