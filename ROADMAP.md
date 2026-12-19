# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in [docs/limitations.md](docs/limitations.md).

## Next (agreed order)

The reasons, evidence and acceptance tests are in [LLM_PLAN.md](LLM_PLAN.md);
the numbers are its sections.

1. **Release.** A first one, with the CI workflows proved on GitHub (4.4).
2. **Windows and cross-compilation.**

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method names derived from the receiver (`v.push` for `vec_push`), preemptive tasks, shared mutable state
and atomics.
