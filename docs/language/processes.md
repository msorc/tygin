# Child processes and signals

A program starts another program with `spawn_process`, talks to it
through pipes, and waits for it with `wait_process`. The child is a
`process`, a linear handle like a [`file`](text-and-files.md#files): it
must be waited for exactly once, so a program never leaves a child
unreaped, and the pipes it asked for are ordinary `file`s that must be
closed. `watch_signals` turns SIGTERM, SIGINT and their kin into
messages on a channel, so a server can `select` over its work and a
shutdown request.

| Built-in | Result | Notes |
|---|---|---|
| `spawn_process(argv, stdin, stdout, stderr)` | `spawned(...)` | runs `argv[0]` (looked up in `PATH`) with the arguments `argv`, an `&arr(str, n)` or `&arr(text, n)` with `n >= 1` proved; each stream is `Inherit`, `Discard` or `Piped` |
| `spawn_process_with(argv, env, dir, stdin, stdout, stderr)` | `spawned(...)` | the same, with the environment `env` (`NAME=value` entries; an empty array keeps this program's) and the working directory `dir` (a str or text; `""` keeps this program's) |
| `wait_process(p)` | `int` in `-128..255` | uses up `p`: the exit status `0..255`, or `-s` when signal `s` ended the child |
| `kill_process(p, sig)` | `bool` | borrows `p`; sends `sig` (a `signal`); `false` if the system refused |
| `watch_signals(s, ...)` | `receiver[signal]` | one to six signals, never `SigKill` (proved); see [Signals](#signals) |

The enums are built in and declared only in programs that use them:

```
enum stdio { Inherit, Discard, Piped }
enum signal { SigHup, SigInt, SigQuit, SigKill, SigTerm, SigUsr1, SigUsr2 }
enum pipe_end(on: bool) { NoPipe where !on, PipeEnd(f: file) where on }
enum spawned(pi: bool, po: bool, pe: bool) {
  SpawnFailed(code: int),
  Spawned(proc: process, stdin: pipe_end(pi), stdout: pipe_end(po), stderr: pipe_end(pe))
}
```

`Inherit` gives the child this program's stream, `Discard` connects it
to `/dev/null`, and `Piped` makes a pipe whose other end comes back in
`Spawned` as `PipeEnd(f)`: the child's stdin is a file the program
writes, its stdout and stderr are files the program reads. The indices
of `spawned` say which streams were piped (`pi` is `stdin == Piped`), so
the checker knows each `pipe_end`'s variant: a match on a piped stream
needs only the `PipeEnd` arm, one on another stream only `NoPipe`, and
`free(e)` drops a `NoPipe` in one step. `SpawnFailed(code)` carries the
`errno`: 2 (`ENOENT`) when there is no such program, 13 (`EACCES`) when
it may not run, and the same for a `dir` that does not exist.

```tygin
fn main() {
  let argv = arr_new(3, "sh");
  argv[1] = "-c";
  argv[2] = "echo hello; exit 3";
  match spawn_process(argv, Discard, Piped, Inherit) {
    SpawnFailed(code) => println(f"cannot run sh ({code})"),
    Spawned(p, i, o, e) => {
      free(i);
      free(e);
      match o {
        PipeEnd(f) => {
          match read_line_from(f) {
            Eof => println("no output"),
            Line(t) => {
              println(f"sh said '{t}'");  // sh said 'hello'
              free(t);
            }
          }
          close_file(f);
        }
      }
      println(wait_process(p));  // 3
    }
  }
  free(argv);
}
```

[`examples/processes.tgn`](../../examples/processes.tgn) also pipes
lines through `sort` (a task writes the child's stdin while another
reads its stdout), sets an environment and a directory, and kills a
child.

## Pipes

A pipe end is a `file`, so `read_line_from`, `read_text`, `read_bytes`,
`write_text`, `write_bytes` and `close_file` work on it, a record can
hold it and `spawn` can move it into a task. Two things differ from a
file opened by path:

- Writes are not buffered: each `write_text` hands all its bytes to the
  pipe before it returns, as for a `conn`. Closing the child's stdin is
  how it learns that the input has ended.
- A write to a pipe whose reader has gone (the child exited, or closed
  its stdin) returns `false`; it never raises `SIGPIPE`.

In a program with tasks the pipe ends are non-blocking: a read that
finds nothing, or a write that finds the pipe full, parks its task on
the runtime's poller and the worker runs other tasks meanwhile. Without
tasks they block. A child that writes much to stdout while the program
writes much to its stdin needs both sides served at once: give one of
the pipe ends to a task of its own, as the example does with `sort`.

## Waiting and killing

`wait_process(p)` waits until the child has ended and returns its
status: the exit code `0..255`, or minus the signal number when a signal
killed it (`-15` for SIGTERM, `-9` for SIGKILL). The result is known to
be in `-128..255`; -128 means the status was lost (the program was
started with SIGCHLD ignored, so the system reaped the child itself).

In a task the wait parks the task, not its worker: on Linux the runtime
waits for the child's pidfd on the poller, elsewhere (macOS, or Linux
before 5.3) it looks again after 1, 2, 4, ... up to 32 milliseconds.
Without tasks the wait blocks.

`kill_process(p, sig)` sends a signal. Because a child that has ended
stays a zombie until `wait_process` collects it, and `wait_process` uses
the handle up, a `process` always names the child it was made for: its
process id cannot have been reused by another program. A record that
holds a `process` waits for it when it is freed.

Before a child starts, the program writes out what `print` has
buffered, so its output comes before the child's on an inherited
stdout.

## Signals

`watch_signals(SigTerm, SigInt)` returns a `receiver[signal]`: from that
call on, those signals no longer end the program (their default action);
each one that arrives is sent as a message, which `recv` or a `select`
arm receives like any other. `SigKill` cannot be caught (the checker
says so); SIGSTOP is not in the enum for the same reason.

```tygin
fn main() {
  let sigs = watch_signals(SigUsr1);
  let argv = arr_new(3, "sh");
  argv[1] = "-c";
  argv[2] = "kill -USR1 $PPID";  // the child signals its parent
  match spawn_process(argv, Inherit, Inherit, Inherit) {
    SpawnFailed(code) => println(code),
    Spawned(p, i, o, e) => {
      free(i);
      free(o);
      free(e);
      println(recv(sigs));       // SigUsr1
      println(wait_process(p));  // 0
    }
  }
  free(argv);
  close(sigs);
}
```

A server loop selects over its work and the receiver, and stops on the
first signal; [`examples/signals.tgn`](../../examples/signals.tgn) is a
complete program:

```
select {
  job = recv(work) => { ... }
  s = recv(sigs) => { going = false; }
}
```

Details:

- The receiver buffers 16 signals; more that arrive before the program
  receives them are dropped, and the system itself merges a signal that
  arrives again while one of its kind is pending.
- Several receivers may watch at once, of the same or different
  signals; each gets its own copy.
- Close the receiver like any other. A signal that no open receiver
  watches any more gets its default action back when it next arrives,
  and then takes it (SIGTERM ends the program as if it had never been
  watched).
- While a receiver is open, the runtime's deadlock check waits instead
  of stopping the program: a task blocked on the receiver may yet get a
  signal.
- `watch_signals` needs the task runtime: it is a channel, so a program
  that calls it runs its `main` as a task.
- A child does not inherit the handlers: it starts with every signal's
  default action and none blocked.

## Portability

Processes use `posix_spawn` (a `fork` in a program with many threads
could copy a lock that another thread holds); the directory is set with
`posix_spawn_file_actions_addchdir_np` (glibc 2.29, macOS 10.15 or
later). Pipes are made close-on-exec, as are the files and sockets
the runtime opens, so a child inherits only its three streams. The program is
looked up in this program's `PATH`, even when `env` gives another one.
The signal numbers (SIGUSR1 is 10 on Linux and 30 on macOS) are the
system's; programs name signals by the enum. Only Linux is tested;
macOS should work (it uses `F_SETNOSIGPIPE` on pipes and the timed
polling wait).
