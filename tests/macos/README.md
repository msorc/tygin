# Testing Tygin on macOS

Tygin is developed on Linux; these scripts test it on a Mac and can send
the results back through git. `run.sh` collects almost everything; a few
checks need a person at a terminal (`manual.sh`).

## 1. Set up (once)

```sh
xcode-select --install              # C compiler and git
brew install go z3 openssl@3        # Go 1.22 or later
git clone git@github.com:msorc/tygin.git && cd tygin
git switch -c macos-results         # --push commits here, never on master
```

## 2. Run the script

```sh
tests/macos/run.sh --quick          # a few minutes: build, probes, compile of the C
tests/macos/run.sh --push           # everything, then commit and push the report
```

The full run takes about 10 minutes on an M5 Pro. Keep the Mac awake (`caffeinate -i
tests/macos/run.sh --push`) and otherwise idle: the solver has a time
limit and some runtime tests depend on timing.

A `FAIL` line is a result, not a problem with your setup: the script goes
on. It stops only if `go`, `z3` or `cc` is missing, or `tygin` does not
build. `STRESS_RUNS=5 tests/macos/run.sh` repeats the stress tests more
often, to catch failures that happen only sometimes.

## 3. Results the script collects

All are in `tests/macos/report/`. Each run replaces the directory.

| File | What it shows |
|---|---|
| `summary.txt` | status and time of every step, test totals |
| `environment.log` | macOS and CPU, tool versions, limits |
| `build.log`, `vet.log` | the Go compiler itself |
| `probes.log` | `ucontext`, task stacks, system constants, `kqueue` |
| `openssl.log`, `openssl-brew.log` | is OpenSSL found, without and with Homebrew paths |
| `emit-c.log` | programs that do not verify (expected: none) |
| `cc-as-is.log`, `cc-xopen.log` | does the generated C compile; distinct errors |
| `go-test.log` | `go test ./...` |
| `suite.log` | `tests/run.sh` |
| `stress.log` | plain, TSan, ASan and poll builds of `tests/stress` |

`cc-xopen.log` exists only if the C did not compile as it is. The later
steps then add `-D_XOPEN_SOURCE=700 -D_DARWIN_C_SOURCE`. Long logs are
cut in the middle, and your home and repository paths are replaced by
`~` and `$REPO`.

## 4. Manual checks

The script runs programs without a terminal. The rest is checked by hand
with a second script, run in a terminal:

```sh
tests/macos/manual.sh --push
```

For each of eight checks it says what it runs, what you have to do and
what you should see, waits for Enter, and asks for the result where it
cannot tell itself. It writes `tests/macos/manual.txt` (replacing the
last one); `--push` commits and pushes that file.

| # | Check | Judged by |
|---|---|---|
| 1 | a simple program | the script |
| 2 | typing while tasks run | you |
| 3 | Ctrl-C while waiting for input | you |
| 4 | output into a pipe | you |
| 5 | signals | the script |
| 6 | TCP, TLS, UDP and Unix sockets | the script; you report dialogs |
| 7 | debug build (`run -g`) | the script |
| 8 | reading `/dev/tty` in a task, without spinning | you |

If a check hangs, note how long you waited, and while it hangs run
`sample PID` in another terminal (`pgrep -lf 'tygin|io_poll'` finds the
PID) and save the output; Ctrl-C then stops the program, not the script.
For a crash, add the report from Console.app (Crash Reports), after
removing your user name and computer name from it.

## 5. Send other results

`--push` has already sent each script's results. For anything else you
saved, put it in `tests/macos/` and:

```sh
git add tests/macos
git commit -m "macOS results"
git push
```

Read the files before you push them: they go to the remote repository.
