# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in [docs/limitations.md](docs/limitations.md).

## Next (agreed order)

The reasons, evidence and acceptance tests are in [LLM_PLAN.md](LLM_PLAN.md);
the numbers are its sections.

1. **Trust and measurement.** Warnings for contradictory contracts and no
   `overflow off` advice in errors (1.1); `tygin audit` (1.2); the eval suite
   `evals/` with a recorded baseline (1.3).
2. **Find and use the library.** Import hints and `tygin doc` (2.1);
   `std/text`, `std/path`, `std/args` (2.2); a smaller skill and `tygin init`
   (2.3); `check -json`, several files and whole packages (2.4).
3. **Language.** Inferred loop bookkeeping (3.1, design first); fewer
   restrictions on `?` (3.2); derived JSON (3.3, design first); borrowed
   runtime slices (3.4, design first).
4. **Applications.** `todo` bodies (4.1); service libraries (4.2); a reference
   REST service (4.3); release binaries and CI (4.4).
5. **Windows and cross-compilation.**

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method names derived from the receiver (`v.push` for `vec_push`), preemptive tasks, shared mutable state
and atomics.
