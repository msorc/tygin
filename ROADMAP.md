# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in [docs/limitations.md](docs/limitations.md).

## Next (agreed order)

The reasons, evidence and acceptance tests are in [LLM_PLAN.md](LLM_PLAN.md);
the numbers are its sections.

1. **What the reference service ran into** (`apps/stockroom`), by how much it
   hurt. Needs a
   design: a run-time test for a variant with fields; invariants over the bytes of a
   text field; a match arm that binds the rest of an owned enum.
2. **Release.** A first one, with the CI workflows proved on GitHub (4.4).
3. **Windows and cross-compilation.**

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method names derived from the receiver (`v.push` for `vec_push`), preemptive tasks, shared mutable state
and atomics.
