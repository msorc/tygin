# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in [docs/limitations.md](docs/limitations.md).

## Next (agreed order)

Nothing is agreed at the moment. What the last
[evals](evals/baselines/README.md) stumbled over is written there.

The checker is fuzzed by hand for now: `make fuzz` after each change to it.

Waiting for someone who needs them: sockets,
TLS, SQLite and child processes in
[programs for Windows](docs/tooling.md#programs-for-windows).

Not planned, by design (see DESIGN.md): implicit drops of values with a name (use `defer`),
method names derived from the receiver (`v.push` for `vec_push`), preemptive tasks, shared mutable state
and atomics.
