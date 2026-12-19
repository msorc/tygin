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
   hurt. Small:
   - `?` in a test: `test fn f() -> result[T, E]`, which fails on `Err`;
   - `result[unit, E]`, for functions that only succeed or fail;
   - `errdefer` covers `?` and not an `Err(..)` at the end of the function: say so
     in the note, with `Err(x)?` as the fix;
   - the message for an invariant about the bytes of a text field ("'t' is an
     array; write len(t)") is wrong; the error for `\{` should name `{{`;
   - `tygin fmt` joins a chain of method calls into one long line;
   - `tygin check` of a library does not report a `pub fn` that names a private type.

   Needs a design: strings over several lines and without escapes (SQL, JSON);
   a run-time test for a variant with fields; invariants over the bytes of a
   text field; a match arm that binds the rest of an owned enum.
3. **Names in the library.** With more modules, agents guess names: "unknown API" is
   the one kind of error that grew in the evals (`evals/baselines/`). Suggest the
   nearest name of an imported module and of std.
4. **Release.** A first one, with the CI workflows proved on GitHub (4.4).
5. **Windows and cross-compilation.**

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method names derived from the receiver (`v.push` for `vec_push`), preemptive tasks, shared mutable state
and atomics.
