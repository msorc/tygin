# Baselines

Records of earlier runs, to compare with: the `.json` files (no transcripts) and
the output of `evals/run.sh report`. They contain the first compiler errors of
the held-out tasks too: do not read those records, use `report`, which shows only
their totals.

| Directory | Tasks | Model | Tygin | CLI | Runs |
|---|---|---|---|---|---|
| `claude-sonnet-5-5-46187e5` | easy | claude-sonnet-5-5 | 46187e5 | 2.1.352 | 3 |
| `claude-haiku-5-5-46187e5` | easy | claude-haiku-5-5 | 46187e5 | 2.1.352 | 3 |
| `claude-sonnet-5-5-hard` | hard | claude-sonnet-5-5 | see below | 2.1.353 | 1 |

46187e5 is the tree before `std/text`, `tygin doc` and the import hints, with
`tygin audit` and the evals added. To compare with a baseline, use the same
model, and the same CLI if you can:
`evals/run.sh report evals/baselines/claude-sonnet-5-5-46187e5 DIR`.

## The easy tier is saturated

| | pass | first ok | checks | output tokens | cost | seconds |
|---|---|---|---|---|---|---|
| Sonnet, 17 tasks | 50/51 | 18/51 | 3 | 2767 | $0.214 | 27 |
| Sonnet, 5 held out | 15/15 | 5/15 | 3 | 4963 | $0.252 | 54 |
| Haiku, 17 tasks | 50/51 | 17/51 | 5 | 13075 | $0.024 | 74 |
| Haiku, 5 held out | 15/15 | 7/15 | 5 | 18495 | $0.029 | 115 |

(Medians of a run; each summary has the tasks.) Both models pass 65 of 66 runs. No
change to the language can show in that pass rate: use it only to see that nothing
broke. Checks, "first ok" and the errors below still have room, but a typical run is
over after a few checks. The Sonnet runs cost $14.67 in all, the Haiku runs $1.93.

The two failures:

- Sonnet, `wrap`, run 3: verified, but wrong for a text with blank lines at its end
  (behaviour).
- Haiku, `stock`, run 1: a function with another result type than the prompt says, so
  the files that use it do not compile (behaviour and contract).

## What went wrong on the way

The first compiler error of each failed check, by cause (easy + held-out tasks),
and the failed gradings for behaviour. `causes.go` sorts the messages by patterns, so
the borders are rough.

| Cause | Sonnet | Haiku |
|---|---|---|
| unknown API | 2 + 5 | 1 + 0 |
| syntax | 6 + 1 | 14 + 7 |
| ownership | 20 + 1 | 14 + 2 |
| overflow | 1 + 4 | 15 + 6 |
| invariant | 12 + 0 | 5 + 0 |
| other proof | 20 + 6 | 14 + 2 |
| types and rules (in none of the plan's groups) | 5 + 6 | 3 + 4 |
| all compiler errors | 66 + 23 | 66 + 21 |
| behaviour (failed runs) | 1 + 0 | 1 + 0 |

- Sonnet writes the syntax and knows the library; it loses checks to ownership
  (temporary texts, moves out of borrowed texts), to loop invariants, and to loops
  whose end it did not prove.
- Haiku's most common first error is an overflow that it did not rule out (12 of its
  40 sessions with an error), then syntax from other languages. It avoids proofs: its
  programs keep 43 runtime checks, those of Sonnet none.

## The hard tier

One run of each task, made while the tier was written: enough to see that the tasks
are fair and what they cost, not enough to compare with. Make a baseline with 3 runs
first; that is about $25 with Sonnet.

| | pass | first ok | checks | output tokens | cost | seconds |
|---|---|---|---|---|---|---|
| `bank` | 1/1 | 0/1 | 30 | 52549 | $1.288 | 408 |
| `fix_pool` | 1/1 | 0/1 | 8 | 11001 | $0.355 | 103 |
| `holds` | 1/1 | 1/1 | 15 | 31323 | $0.806 | 258 |
| `kvlog` | 1/1 | 0/1 | 9 | 18384 | $0.609 | 152 |
| `ranges` | 1/1 | 0/1 | 51 | 80265 | $2.129 | 1699 |
| `stable_order` | 0/1 | 0/1 | 34 | 37872 | $1.117 | 1236 |
| 3 held out (medians) | 3/3 | 1/3 | 11 | 20478 | $0.563 | 195 |

- **Sonnet passes most of these too.** The tier tells by its cost: 4 to 12 times
  the checks, tokens and dollars of the easy one. Compare those first, and the pass
  rate with weaker models.
- The failure of `stable_order` is in part the grader's. One proof of the solution
  needs most of the solver's 5 seconds: it passed for the agent and not in the
  grading, on a busy machine. And the contract test used a fact in a form that only
  some proofs of the right contract give. Since then a check that ran out of time is
  tried again, and the test asks for single facts: with both changes the same file
  passes. The record is as it was made.
- `first ok` of a task that changes a program (`holds`) says little: the first check
  is often of the program as it was given.
- Nearly all the work of `ranges` and `stable_order` is in loop invariants and
  quantified proofs that hold and time out or are brittle; that of the programs, in
  types and rules (indices of records and enums) and names.

Runs that are not among the records: `fix_pool` and one held-out task were made
harder after a first run (`fix_pool`: passed, 7 checks, $0.275, 60 s; the other:
passed, 5 checks, $0.387, 106 s), and one session of `ranges` was lost to a usage limit
after 30 checks ($1.363). `ranges` ran on 7b2d86e with this suite (its record names a
commit that was squashed), the others on 8698486.

After these records, the prompts of `wrap`, `csvsum`, `logstats` and `cut` were made to
name the exit status that their tests want after the usage line. Failures there for a
status other than 0 are the prompt's fault.
