# Baselines

Records of earlier runs, to compare with: the `.json` files (no transcripts) and
the output of `evals/run.sh report`. They contain the first compiler errors of
the held-out tasks too: do not read those records, use `report`, which shows only
their totals.

| Directory | Tasks | Model | Tygin | CLI | Runs |
|---|---|---|---|---|---|
| `claude-sonnet-5-5-46187e5` | easy | claude-sonnet-5-5 | 46187e5 | 2.1.352 | 3 |
| `claude-haiku-5-5-46187e5` | easy | claude-haiku-5-5 | 46187e5 | 2.1.352 | 3 |
| `claude-haiku-5-5-1ecc847` | easy | claude-haiku-5-5 | 1ecc847 | 2.1.353 | 3 |
| `claude-haiku-5-5-1ecc847-hard` | hard | claude-haiku-5-5 | 1ecc847 | 2.1.353 | 2 |
| `claude-haiku-5-5-197c877` | easy | claude-haiku-5-5 | 197c877 | 2.1.353 | 3 |
| `claude-haiku-5-5-197c877-hard` | hard | claude-haiku-5-5 | 197c877 | 2.1.353 | 1 |
| `claude-sonnet-5-5-hard` | hard | claude-sonnet-5-5 | see below | 2.1.353 | 1 |
| `claude-sonnet-5-5-5eda52d-hard` | hard, with `bookings` and `enrol` | claude-sonnet-5-5 | 5eda52d, `enrol` see below | 2.1.358 | 3 |
| `claude-sonnet-5-5-ddd9655-enrol` | `enrol` | claude-sonnet-5-5 | ddd9655 | 2.1.358 | 3 |
| `claude-sonnet-5-5-75184f0-enrol` | `enrol` | claude-sonnet-5-5 | 75184f0 | 2.1.358 | 3 |
| `claude-sonnet-5-5-4c4219f-enrol` | `enrol` | claude-sonnet-5-5 | 4c4219f | 2.1.358 | 3 |

46187e5 is the tree before `std/text`, `tygin doc` and the import hints, with
`tygin audit` and the evals added. To compare with a baseline, use the same
model, and the same CLI if you can:
`evals/run.sh report evals/baselines/claude-sonnet-5-5-46187e5 DIR`.

## The easy tier is saturated

| | pass | first ok | checks | output tokens | cost | seconds |
|---|---|---|---|---|---|---|
| Sonnet, 17 tasks | 50/51 | 18/51 | 3 | 2767 | $0.214 | 27 |
| Sonnet, 5 held out | 15/15 | 5/15 | 3 | 4963 | $0.252 | 54 |
| Haiku, 17 tasks | 50/51 | 18/51 | 6 | 13075 | $0.024 | 74 |
| Haiku, 5 held out | 15/15 | 7/15 | 8 | 18495 | $0.029 | 115 |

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
| types and rules (in none of the plan's groups) | 5 + 6 | 3 + 5 |
| all compiler errors | 66 + 23 | 66 + 22 |
| behaviour (failed runs) | 1 + 0 | 1 + 0 |

- Sonnet writes the syntax and knows the library; it loses checks to ownership
  (temporary texts, moves out of borrowed texts), to loop invariants, and to loops
  whose end it did not prove.
- Haiku's most common first error is an overflow that it did not rule out (12 of its
  40 sessions with an error), then syntax from other languages. It avoids proofs: its
  programs keep 43 runtime checks, those of Sonnet none.

## After LLM_PLAN.md: 1ecc847 against 46187e5

1ecc847 has the libraries for texts, paths, arguments, services, HTTP and SQLite,
import hints, `tygin doc`, clearer messages and the small skill. Haiku 5.5, easy tier, 3
runs of each task on both sides:

| | pass | first ok | checks | output tokens | cost | seconds |
|---|---|---|---|---|---|---|
| 17 tasks | 50/51 -> 51/51 | 18/51 -> 17/51 | +10% | **-22%** | **-35%** | **-21%** |
| 5 held out | 15/15 -> 15/15 | 7/15 -> 8/15 | +13% | **-20%** | **-44%** | **-25%** |

Bold is beyond the noise (see `report`). In all: $1.93 -> $1.23.

| First errors, all 22 tasks | before | after |
|---|---|---|
| syntax | 21 | 8 |
| overflow | 21 | 9 |
| ownership | 16 | 15 |
| proofs (with invariants) | 21 | 26 |
| unknown API | 1 | 12 |
| types and rules | 8 | 10 |
| runtime checks left in the programs | 43 | 29 |

- The gain is in cost, tokens and time, much of it from the smaller skill. A first
  attempt is not right more often, and the number of checks did not fall.
- Programs use the library now: "unknown API" is the one cause that grew. Nearly all
  of these errors are a right name whose import is missing, which the note names; a
  wrong name is rare.
- Four prompts changed between the two sides (see the end), and the CLI by one patch
  version. `wrap` is one of them; the totals do not hang on it.
- Not measured: Sonnet on the new tree beyond the 17 runs made for the skill.

Haiku on the hard tier, 2 runs of each task: 11/12, and 5/6 held out, for $7.45 (medians:
17 and 28 checks, $0.33 and $0.67). There is no earlier tree to compare with: this is the
baseline. The failures: a contract of `ranges` that is too weak, and the behaviour of
one held-out program.

## After the language changes: 197c877 against 1ecc847

197c877 adds `"""` strings, a `str` lent as a `&text`, `derive Json`, inferred loop
invariants, views `a[i..j]` and borrowed locals. Haiku 5.5, the same CLI; $4.50 in all.

| | pass | first ok | checks | output tokens | cost |
|---|---|---|---|---|---|
| easy, 17 tasks (3 runs each) | 51/51 -> 51/51 | 17/51 -> 22/51 | +9% | +4% | +5% |
| easy, 5 held out | 15/15 -> 14/15 | 8/15 -> 7/15 | -33% | +4% | 0% |
| hard, 6 tasks (2 runs -> 1) | 11/12 -> 5/6 | 7/12 -> 3/6 | +5% | -17% | -15% |
| hard, 3 held out | 5/6 -> 2/3 | 2/6 -> 1/3 | +30% | -3% | -13% |

- **No measurable effect.** None of these totals is beyond the noise. The hard tier has one
  run of each task, too few to show anything but a large change.
- **The programs hardly use the new features.** In the 67 files of the tasks that are not held
  out there is no `"""` and no `derive`, views are in one file and borrowed locals in two. No
  task is about printing JSON or a long text, so the suite cannot say what those are worth.
- Errors about loop invariants did not become fewer (easy: 5 -> 7; hard, per run: 10 -> 13).
  Inference finds the bounds of counters; what is left is about contents.
- The wall time of the easy tier grew by about 23%, but the machine was also running other
  checks for the first third of it: do not read that as slower checking.
- `holds` failed: the agent could not state that the money held is the sum of the live
  holds, said so, and left two functions unproved rather than use an escape hatch.

## The hard tier in December 2026: 5eda52d

Sonnet 5.5, 3 runs of each task, **33/33 passed** for $21.29. This is the baseline
to compare the hard tier with; the one below has one run of each task.

| | pass | first ok | checks | output tokens | cost | seconds |
|---|---|---|---|---|---|---|
| `bank` | 3/3 | 1/3 | 27 | 41836 | $0.976 | 333 |
| `bookings` | 3/3 | 3/3 | 17 | 19822 | $0.463 | 168 |
| `enrol` | 3/3 | 0/3 | 29 | 50921 | $1.263 | 470 |
| `fix_pool` | 3/3 | 1/3 | 8 | 8910 | $0.247 | 81 |
| `holds` | 3/3 | 2/3 | 12 | 23093 | $0.560 | 195 |
| `kvlog` | 3/3 | 0/3 | 11 | 18856 | $0.498 | 217 |
| `ranges` | 3/3 | 2/3 | 19 | 40320 | $0.881 | 619 |
| `stable_order` | 3/3 | 0/3 | 3 | 14253 | $0.344 | 150 |
| 3 held out (medians) | 9/9 | 1/9 | 12 | 20266 | $0.504 | 174 |

- **The pass rate is saturated here too.** With Sonnet the hard tier tells by checks, tokens and
  cost only.
- Against the single runs below, the six tasks that both have took 33% fewer tokens and
  cost 42% less, beyond the noise by the measure of `report`. Read it with care:
  one side has one run of each task, the grader of `stable_order` changed in between, and the
  CLI is five patch versions newer. The three held-out tasks show no such gain (tokens -5%, cost
  -13%, checks +31%, all noise), so it may be the tasks and not the language.
- One session of `stable_order` took 2509 of the 2700 seconds it may, the others 110 and 150.

**`enrol`** is the first task of the size of `apps/stockroom`: a service in five files (the
three have 1200 to 1800 lines, with their tests) over HTTP and SQLite, with
rules for waiting lists, a token, many clients at once, and SIGKILL. No run left
a runtime check, and all used `derive Json`.

- A first session, which is not among the records, failed ($1.259, 36 checks): the agent wrote
  all the files into a directory `svc/`. The prompt said "all in this directory", and
  now says it more plainly. Made again from the transcript, those files pass every
  grader.
- `enrol` ran on 4bd8cec, 5eda52d with this task and a fix of `tygin test` added (squashed since).

What went wrong on the way. The first two are mended since: `<==>` is an operator, and `tygin init
-service` writes the stockroom.

- **`<==>`**: the first error in all four sessions of `enrol`. The agent writes `ensures (r ==
  Some) <==> P`, as in Dafny. Tygin has `==>` but no `<==>`, and the messages
  ("comparisons do not chain", "expected an expression, found '=>'") do not say to write
  `==` with parentheses. `(got == Seated) == r.enrolled < r.seats` is the next stumble.
- **The skill says to copy `apps/stockroom/`**, which an agent without the Tygin repository does
  not have. All four sessions of `enrol` looked for it on the disk.
- The largest group of errors in `enrol` is ownership (8 of 24): an old record that is not freed after its
  fields were read, and `?` while a text is held.

## `enrol` with `<==>` and `tygin init -service`: ddd9655

3 more runs of `enrol` with Sonnet 5.5 and the same CLI (`claude-sonnet-5-5-ddd9655-enrol`),
$4.06: **1/3 passed**, against 3/3 before.

| | pass | checks | output tokens | cost | seconds |
|---|---|---|---|---|---|
| 5eda52d and the task | 3/3 | 29 | 50921 | $1.263 | 470 |
| ddd9655 | 1/3 | 36 | 58787 | $1.452 | 648 |
| 75184f0 | 3/3 | 34 | 56054 | $1.387 | 772 |
| 4c4219f | 3/3 | 25 | 54196 | $1.344 | 802 |

- What the two changes were for is gone: all three sessions wrote `<==>` and none had an error
  from it, and all three ran `tygin init -service` where they used to search the disk. It made
  nothing cheaper; the medians are higher, within the noise.
- Both failures are the same hole in the contract of `roll_resize`: `r.enrolled > seats <==>
  promoted == -1`, and the rest under `promoted >= 0 ==> ..`. So a caller cannot rule
  out -2. The code is right and passes the tests over HTTP. The same contracts with `==` fail
  under the compiler before, and pass once the cases are split on `r.enrolled <= seats`, as
  all four earlier sessions had them. `tygin mutate` did not show the hole: no change that it
  tries gives a -2.
- Three runs a side do not prove a cause, but one is likely: the skill had a new sentence, "say when
  it succeeds in both directions: `ensures r == Ok <==> n <= free`", which speaks of the
  result first. It now says to split the cases on the inputs.
- With that (75184f0, the only change that a session sees) 3 of 3 pass, and all three split
  `roll_resize` on the inputs. It fits the cause, and is still only three runs a side.
- Since then `tygin mutate` looks for results that no case of a contract is about. On the
  `roll.tgn` of these nine sessions it names the two that failed and no other.

## `enrol` with values freed where they are borrowed: 4c4219f

3 more runs, $4.23. At 4c4219f a value that is made where it is only borrowed
(`expect(roll_of(2, 3, 0) == None)`) is freed there; it used to be an error.

- **That error is gone**: 2 to 13 times in each of the ten sessions before, never in these
  three. The effect on the totals is within the noise (table above).
- No contract of `roll_resize` has the hole of ddd9655. `tygin mutate`, which all three ran on
  `roll.tgn`, named one change in the end: `<` for `<=` in `if a <= b { a } else { b }`, where it makes no
  difference. It does not try that any more.
- What all three stumbled over: a test helper with `body: str` that is then given an `f"..."`, and
  the braces of JSON in an f-text. Two lost checks to `None` in a branch whose sibling is
  `Some(x)`. The branches tell each other now, and the messages and the skill say the rest. No
  session has run with these changes yet.
- The first error of each was still an old record that a test does not free (`free(r);`).

## The hard tier: first runs

One run of each task, made while the tier was written: enough to see that the tasks
are fair and what they cost, not enough to compare with.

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

Checks run through a variable (`T=.../tygin; $T check x.tgn`) were not counted at first.
That hit 13 of the 66 older Haiku sessions, so all Haiku records were rescanned; no Sonnet
session on the easy tier did it.
