# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in [docs/limitations.md](docs/limitations.md).

## Next (agreed order)

What is missing to run services in production that an LLM wrote:

1. **Contracts that say too little.** A body that returns its input meets
   `ensures 0 <= r && r <= balance`, and nothing says so. A command that
   changes bodies and lists the changes that still verify, and the `pub`
   functions without an `ensures`. Needs a design.
2. **A hardened build** that keeps the bounds checks that are proved, against
   holes in the checker, for programs that take input from strangers. Needs a
   design.
3. **Failures in a server.** An `abort` or a failed runtime check in one HTTP
   handler stops all of them, and prints a line but no backtrace. Needs a design.
4. **HTTP client**: keep connections open between requests.
5. **PostgreSQL** (`std/postgres`): the wire protocol in Tygin, over TCP and
   TLS, with SCRAM-SHA-256.
6. **Metrics** (`std/metrics`): counters and histograms in the text format of
   Prometheus.
7. **Evals**: three runs of the hard tier on the language of today, and a task
   of the size of `apps/stockroom`.

The checker is fuzzed by hand for now: `make fuzz` after each change to it.

Waiting for someone who needs them: sockets,
TLS, SQLite and child processes in
[programs for Windows](docs/tooling.md#programs-for-windows).

Not planned, by design (see DESIGN.md): implicit drops (use `defer`),
method names derived from the receiver (`v.push` for `vec_push`), preemptive tasks, shared mutable state
and atomics.
