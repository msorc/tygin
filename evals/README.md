# Evals: how well an agent writes Tygin

22 tasks, each given to `claude -p` in an empty directory with the `tygin`
binary and the skill, and graded by files the agent never sees. Use it to
decide whether a change to the language, the diagnostics, the library or the
skill helps.

**Running it costs money.** Every run is a full agent session. A baseline is
66 sessions (22 tasks, 3 runs). Measure one or two tasks with your model
first, and multiply. `tests/run.sh` runs only the offline `selftest`.

```sh
evals/run.sh [-n RUNS] [-j JOBS] [-model M] [-out DIR] [-timeout 20m] [TASK..]
evals/run.sh -n 1 -std-control go [TASK..]   # the Go control
evals/run.sh report DIR          # the table of one results directory
evals/run.sh report DIR DIR2     # two of them, task by task
evals/run.sh selftest [TASK..]   # offline: the graders against known solutions
```

`TASK` is a name from `tasks/`, `@tuning` or `@heldout`. The defaults are 3
runs, 4 sessions at a time, and `evals/results/TIME-COMMIT`. With `-out` on an
existing directory, finished runs are kept and only missing ones and failed
sessions are run: this is how to go on after an interruption or an API error.

Needs Linux with `bwrap` and `socat` (the CLI's command sandbox), `z3` and
`cc` in `/usr/bin` (the home directory is hidden from the agent), and a
Claude Code login or `ANTHROPIC_API_KEY`.

## What is graded

| Part | Passes if |
|---|---|
| `check` | `tygin check` accepts the file |
| `behaviour` | `grade/behaviour.tgn` (`test fn`s that import the file) passes, or the built program gives the output of every case in `grade/cases/` |
| `contract` | `grade/contract.tgn`, which imports the file and proves what a caller needs, verifies: a weakened contract fails |
| `audit` | `tygin audit` finds no `trusted`, `assume`, `axiom`, `extern`, `todo`, `overflow off` or `overflow warn`, unless `allow` in `task.json` has the kind; with `no_runtime_checks`, no runtime checks left |

A run passes if all its parts do. Runtime checks left by `checked` are
recorded, not failed. What std relies on is not counted.

Each run leaves in the results directory:

- `TASK.LANG.RUN.json`: model, tygin commit, the failed parts with their first
  message, number of `tygin` check/run/build/test commands, the first error of
  each tool call in which they failed, denied tool calls, tokens, cost, time,
  runtime checks, escape hatches;
- `TASK.LANG.RUN.jsonl`: the transcript (not for git);
- `TASK.LANG.RUN.FILE`: what the agent wrote (with `.txt` for Go).

A session that ended by a timeout or an API error has `"status"` `timeout` or
`error` and no grades. The tables count it as lost, not as a failed task. If
one task is often lost to the timeout, look at its transcripts: then it is the
task that is too hard, and the pass rate hides it.

## Reading the numbers

- With 3 runs per task, one more or one fewer pass is noise, and so is a
  change of a few points in the total. Compare task by task, and act on clear
  differences: 0/3 against 3/3, or the same direction in several tasks that
  the change should affect. Repeat those tasks with a larger `-n`.
- Compare only runs with the same model and CLI version.
- Checks, tokens and the first errors often move before the pass rate does.
- The Go control runs the tasks that are graded by input and output only, with
  "Go" for "Tygin" in the prompt. A task that fails in Go too is hard by
  itself. `report TYGIN_DIR GO_DIR` sets the two side by side.

## The held-out tasks

Five tasks (`*` in the tables, `held_out` in `task.json`) show whether an
improvement is general or only fits the suite. Do not read their transcripts
or solutions while working on the skill, the diagnostics or the library, do
not copy anything from them into the docs, and do not choose changes by their
results. Look only at their total. If one has been used for tuning, clear its
mark and hold out a new task.

The same goes, more mildly, for the others: fix what a failure shows about
Tygin, not the task.

## Isolation

The session runs in a new directory under `/var/tmp` with a new environment:
`PATH` is the copied `tygin` and `/usr/bin`. The CLI loads no user settings,
memory, plugins, hooks or MCP servers. Its commands run in the CLI's OS
sandbox without network except loopback, and see no home directory, `/tmp` or
other sessions; the run stops if the repository would be readable. The file
tools work in the session's directory only, and whatever else would ask for
permission is denied. Look at `denied` in the records now and then, above all
after an update of the CLI: if it refuses ordinary `tygin` commands, the numbers
mean nothing. What the agent wrote is graded in `bwrap`, in the same
way. The exact settings are in `session.go`.

## Adding a task

Make `tasks/NAME/` (see `task.go`):

- `task.json`: `kind`, `file`, and if they apply `held_out`, `go`, `allow`,
  `no_runtime_checks`.
- `prompt.md`: name the file to write and every name and signature the graders
  use, and state every rule they test, with the preconditions a caller can
  meet. Do not hint at a solution, and do not mention grading. The sentence
  about `tygin check` and the escape hatches is added to every prompt.
- `grade/`: any of `behaviour.tgn`, `contract.tgn`, and `cases/X.out` with
  `X.in` and `X.args` (one argument a line); `files/` is copied next to the
  program. In `contract.tgn`, state facts with its own `spec fn`s: one
  imported from the solution could be weakened.
- `start/`: files the agent starts with, for repair and proof tasks.
- `solution/`: a reference solution that passes everything.
- `wrong/`, with `contract.tgn`: the solution with a weaker contract, which
  must verify by itself and fail the contract.

Then run `evals/run.sh selftest NAME` and one real session.
