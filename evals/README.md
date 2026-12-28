# Evals: how well an agent writes Tygin

36 tasks, each given to `claude -p` in an empty directory with the `tygin`
binary and the skill, and graded by files the agent never sees. Use it to
decide whether a change to the language, the diagnostics, the library or the
skill helps.

The tasks have two tiers:

| Tier | Tasks | What for |
|---|---|---|
| `easy` | 25 small programs, repairs and proofs | saturated: strong models pass nearly all of them ([baselines](baselines/README.md)), so the pass rate says nothing, and the other measures only a little. A check that nothing broke, and a measure for small models |
| `hard` | 11: larger proofs, programs of several files, changes to existing ones, and `enrol`, a whole service of some 1200 lines over HTTP and SQLite | telling whether a change helps: by checks, tokens and cost, as Sonnet passes most of these too |

**Running it costs money.** Every run is a full agent session. The hard tier
is 33 sessions for 3 runs. Measure one or two tasks with your model first, and
multiply ([baselines](baselines/README.md) has the costs of some models).
`tests/run.sh` runs only the offline `selftest`.

```sh
evals/run.sh [-n RUNS] [-j JOBS] [-model M] [-out DIR] [-timeout D] [TASK..]
evals/run.sh -n 1 -std-control go [TASK..]   # the Go control
evals/run.sh report DIR          # the table of one results directory
evals/run.sh report DIR DIR2     # two of them, task by task
evals/run.sh rescan DIR          # read the transcripts in DIR again, for new fields
evals/run.sh selftest [TASK..]   # offline: the graders against known solutions
```

`TASK` is a name from `tasks/`, `@easy`, `@hard`, `@tuning` (those not held out)
or `@heldout`; several of them add up. Without any argument nothing runs. The defaults are `@hard` (for the Go
control, all tasks that have one), 3 runs, 4 sessions at a time, a timeout of 20
minutes for an easy task and 45 for a hard one, and `evals/results/TIME-COMMIT`. With `-out` on an
existing directory, finished runs are kept and only missing ones and failed
sessions are run: this is how to go on after an interruption or an API error.

Needs Linux with `bwrap` and `socat` (the CLI's command sandbox), `cc` in
`/usr/bin` (the home directory is hidden from the agent), `z3` where `tygin`
finds it, and a Claude Code login or `ANTHROPIC_API_KEY`.

## What is graded

| Part | Passes if |
|---|---|
| `check` | all files the task asks for are there, and `tygin check` accepts each |
| `behaviour` | `grade/behaviour.tgn` (`test fn`s that import the file) passes, or the built program gives the output of every case in `grade/cases/` |
| `contract` | `grade/contract.tgn`, which imports the file and proves what a caller needs, verifies: a weakened contract fails |
| `audit` | `tygin audit` finds no `trusted`, `assume`, `axiom`, `extern`, `todo`, `overflow off` or `overflow warn`, unless `allow` in `task.json` has the kind; with `no_runtime_checks`, no runtime checks left |

`check` and `contract` are tried up to three times if the solver ran out of time,
since that depends on how busy the machine is. A run that passes only then counts
as passed, with `(slow proof)` in the report.

A run passes if all its parts do. Runtime checks left by `checked` are
recorded, not failed. What std relies on is not counted.

Each run leaves in the results directory:

- `TASK.LANG.RUN.json`: model, tygin commit, the failed parts with their first
  message, the number of `derive Json` items and of triple-quoted strings in the
  files (`report` counts the runs that use each; only a measure of whether the
  agent finds them, never a failure), number of `tygin` check/run/build/test commands, the first error of
  each tool call in which they failed, whether the first such command passed,
  denied tool calls, tokens, cost, time,
  runtime checks, escape hatches;
- `TASK.LANG.RUN.jsonl`: the transcript (not for git);
- `TASK.LANG.RUN.FILE`: what the agent wrote (with `.txt` for Go).

A session that ended by a timeout or an API error has `"status"` `timeout` or
`error` and no grades. The tables count it as lost, not as a failed task. If
one task is often lost to the timeout, look at its transcripts: then it is the
task that is too hard, and the pass rate hides it.

## Reading the numbers

`report DIR` has a line for each task and one for each tier:

| Column | Meaning |
|---|---|
| `pass` | runs that passed, of those graded |
| `first ok` | runs in which the first `tygin` command that compiles printed no error |
| `checks`, `output`, `cost`, `seconds` | medians: commands that compile, output tokens, dollars, wall time |
| `runtime` | runtime checks left, over all runs |
| `failed parts` | how often each part of the grading failed |

Then the compiler errors by cause (the first of each failed command, sorted by
the patterns in `causes.go`), and the first errors of the sessions, with the
names taken out: what to improve first.

`report DIR DIR2` has `before->after` and the change for each measure.

- In the line of a task, `+` (better) or `!` (worse) is there only if every run of
  one side is beyond every run of the other, with 3 runs or more on each. With 3
  against 3 that happens by chance in one of 10 comparisons with no difference at
  all, and there are many comparisons in a table: look for the same mark in
  several tasks that the change should affect, and repeat those with a larger
  `-n`.
- The total compares each task with itself. Its mark means that the mean change is
  more than twice its standard error over the tasks.
- With 3 runs, one more or one fewer pass is noise. Checks and tokens move before
  the pass rate does.
- The seconds depend on how busy the machine and the API are.
- Compare only runs with the same model and CLI version.
- The Go control runs the tasks that are graded by input and output only, with
  "Go" for "Tygin" in the prompt. A task that fails in Go too is hard by
  itself. `report TYGIN_DIR GO_DIR` sets the two side by side.

## The held-out tasks

Eight tasks (`held_out` in `task.json`; 5 easy and 3 hard ones) show whether an
improvement is general or only fits the suite. `report` gives only their totals,
without the names, messages or errors; the records have them, so do not read
those either. Do not read their transcripts
or solutions while working on the skill, the diagnostics or the library, do
not copy anything from them into the docs, and do not choose changes by their
results. If one has been used for tuning, clear its
mark and hold out a new task.

The same goes, more mildly, for the others: fix what a failure shows about
Tygin, not the task.

## Isolation

The session runs in a new directory under `/var/tmp` with a new environment:
`PATH` is the copied `tygin` and `z3`, and `/usr/bin`. The CLI loads no user settings,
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

- `task.json`: `tier`, `kind`, `file`, and if they apply `files` (the other files
  that the prompt asks for), `held_out`, `go`, `allow`, `no_runtime_checks`.
- `prompt.md`: name the file to write and every name and signature the graders
  use, and state every rule they test, with the preconditions a caller can
  meet. Do not hint at a solution, and do not mention grading. The sentence
  about `tygin check` and the escape hatches is added to every prompt.
- `grade/`: any of `behaviour.tgn`, `contract.tgn`, and `cases/X.out` with
  `X.in` and `X.args` (one argument a line); `files/` is copied next to the
  program. In `contract.tgn`, state facts with its own `spec fn`s: one
  imported from the solution could be weakened.
- `start/`: files the agent starts with, for repair and proof tasks.
- `solution/`: a reference solution that passes everything; without the files of
  `start/` that stay as they are.
- `wrong/`, with `contract.tgn`: the files of the solution with a weaker contract,
  which must verify by itself and fail the contract. Choose a weakening that Z3
  refutes at once: a goal it cannot decide makes every `selftest` wait for its
  timeout.

Then run `evals/run.sh selftest NAME` and one real session. Read what it did: if
it failed by a rule that the prompt does not state, or by a name it had to guess,
the task is at fault.
