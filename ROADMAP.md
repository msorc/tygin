# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in [docs/limitations.md](docs/limitations.md).

## Next (agreed order)

1. **`tygin` itself on Windows**: `check`, `run`, `test` and the language
   server there, and a zip with `z3.exe` in each release. Programs for
   Windows can be [built from Linux and macOS](docs/tooling.md#programs-for-windows).
   Sockets, TLS, SQLite and child processes there wait for someone who needs
   them.

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method names derived from the receiver (`v.push` for `vec_push`), preemptive tasks, shared mutable state
and atomics.
