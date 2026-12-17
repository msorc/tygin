# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in [docs/limitations.md](docs/limitations.md).

## Next (agreed order)

1. **Platform.** kqueue for the I/O poller on macOS (it uses poll(2)
   today).
2. **Tooling.** Windows and
   cross-compilation.

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method names derived from the receiver (`v.push` for `vec_push`), preemptive tasks, shared mutable state
and atomics.
