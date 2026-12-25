# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in [docs/limitations.md](docs/limitations.md).

## Next (agreed order)

1. **Windows, first for programs without tasks and sockets**: stacks,
   files, the clock and child processes on the Windows API, `windows/amd64`
   as a target, an error for what is missing. Tasks, sockets and TLS there
   wait for someone who needs them.

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method names derived from the receiver (`v.push` for `vec_push`), preemptive tasks, shared mutable state
and atomics.
