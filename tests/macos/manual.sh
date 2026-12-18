#!/bin/sh
# The checks of tests/macos/README.md that need a person at a terminal, one by
# one: each says what it does and what you should do and see, waits for
# Enter, runs, and records your answer in tests/macos/manual.txt.
#
#   tests/macos/manual.sh [--push]
#
#   --push   commit tests/macos/manual.txt and push the current branch
#
# Run it in a terminal, not through a pipe. It also runs on Linux.
set -u
cd "$(dirname "$0")/../.." || exit 2
push=0
case ${1:-} in
"") ;;
--push) push=1 ;;
*) echo "usage: $0 [--push]" >&2; exit 2 ;;
esac
if [ ! -t 0 ] || [ ! -t 1 ]; then echo "$0: run it in a terminal" >&2; exit 2; fi

result=tests/macos/manual.txt
work=$(mktemp -d "${TMPDIR:-/tmp}/tygin_manual.XXXXXX") || exit 2
trap 'rm -rf "$work"' EXIT
if command -v brew >/dev/null && ssl=$(brew --prefix openssl@3 2>/dev/null) && [ -d "$ssl/include" ]; then
  export CPATH="$ssl/include${CPATH:+:$CPATH}" LIBRARY_PATH="$ssl/lib${LIBRARY_PATH:+:$LIBRARY_PATH}"
fi

echo "Building tygin and the test program..."
tygin=$work/tygin
go build -o "$tygin" ./cmd/tygin || exit 1
# Built ahead, so that no compile time passes for a hang in the checks
# that wait for you.
prog=$work/io_poll
"$tygin" emit-c tests/stress/io_poll.tgn >"$prog.c" || exit 1
${CC:-cc} -std=gnu11 -w -O2 -pthread "$prog.c" -o "$prog" || exit 1
tty=$work/tty
"$tygin" emit-c tests/macos/tty.tgn >"$tty.c" || exit 1
${CC:-cc} -std=gnu11 -w -O2 -pthread "$tty.c" -o "$tty" || exit 1

{
  echo "tygin manual checks: $(date -u '+%Y-%m-%d %H:%M UTC'), commit $(git rev-parse --short HEAD)"
  uname -srm
} >"$result"

total=8; n=0; bad=0; skipped=0

# intro TITLE LINE...: explains the next check and waits for Enter.
intro() {
  n=$((n+1)); title=$1; shift
  printf '\n=== %d of %d: %s ===\n' "$n" "$total" "$title"
  printf '%s\n' "$@"
  printf '\nPress Enter to start... '
  read -r _ || exit 1
  printf -- '---\n'
}

# record STATUS [NOTE]
record() {
  printf '\n%d. %s: %s\n' "$n" "$title" "$1" >>"$result"
  [ -z "${2:-}" ] || printf '   note: %s\n' "$2" >>"$result"
  case $1 in
  FAIL) bad=$((bad+1)) ;;
  skipped) skipped=$((skipped+1)) ;;
  esac
}

# ask QUESTION: the check is judged by you.
ask() {
  while :; do
    printf '\n%s [y = yes, n = no, s = skip] ' "$1"
    read -r a || exit 1
    case $a in
    y|Y) record ok; return ;;
    s|S) record skipped; return ;;
    n|N)
      printf 'What did you see instead? (one line) '
      read -r note || exit 1
      record FAIL "$note"; return ;;
    esac
  done
}

# interactive COMMAND...: runs it on the terminal itself. Ctrl-C stops
# the program and not this script.
interactive() {
  trap : INT
  "$@"
  rc=$?
  trap - INT
  printf -- '---\nexit status %s\n' "$rc"
}

# capture NAME COMMAND...: shows the output and keeps it for the result.
capture() {
  name=$1; shift
  echo "\$ $name"
  trap : INT
  "$@" </dev/null >"$work/out" 2>&1
  rc=$?
  trap - INT
  cat "$work/out"
  { printf '   $ %s (exit %s)\n' "$name" "$rc"; sed -e "s|$HOME|~|g" -e 's/^/   | /' "$work/out"; } >>"$work/log"
  return $rc
}

# judge OK: records an automatic check with the output captured for it.
judge() {
  if [ "$1" -eq 0 ]; then record ok; echo "-> ok"; else record FAIL; echo "-> FAIL"; fi
  cat "$work/log" >>"$result"
  : >"$work/log"
}
: >"$work/log"

intro "a simple program" \
  "Runs examples/hello.tgn and compares its output. Nothing to do." \
  "Expected: 10! = 3628800"
capture "tygin run examples/hello.tgn" "$tygin" run examples/hello.tgn
[ "$(cat "$work/out")" = "10! = 3628800" ]; judge $?

intro "typing while tasks run" \
  "One task waits for your input while another prints 'tick' five times." \
  "Do: wait until the ticks stop, type 42, press Enter, then press Ctrl-D." \
  "Expected: five 'tick' lines appear BEFORE you type anything, then" \
  "'read', and at the end 42099."
interactive env TYGIN_WORKERS=1 "$prog"
ask "Did the ticks appear before you typed, then 'read' and 42099?"

intro "Ctrl-C while waiting for input" \
  "The same program again." \
  "Do: wait until the ticks stop, then press Ctrl-C. Type no number." \
  "Expected: the program ends at once (exit status 130)."
before=$(stty -g)
interactive env TYGIN_WORKERS=1 "$prog"
[ "$(stty -g)" = "$before" ] || { echo "the program left the terminal settings changed"; echo "   terminal settings changed" >>"$result"; stty "$before"; }
ask "Did it end at once, and does the terminal work as before (you see what you type)?"

intro "output into a pipe" \
  "The same program with its output going through 'cat'." \
  "Do: wait a few seconds, type 42, press Enter, then press Ctrl-D." \
  "Expected: nothing is printed while you wait (output into a pipe is" \
  "buffered until the program ends); then five 'tick' lines, 'read' and" \
  "42099, all at once."
through_cat() { TYGIN_WORKERS=1 "$prog" | cat; }
interactive through_cat
ask "Did everything appear at the end: five ticks, 'read' and 42099?"

intro "signals" \
  "Runs examples/signals.tgn, which sends itself SIGTERM. Nothing to do." \
  "Expected: 'SigTerm: shutting down', 'true', '0'."
capture "tygin run examples/signals.tgn" "$tygin" run examples/signals.tgn
[ "$(cat "$work/out")" = "$(printf 'SigTerm: shutting down\ntrue\n0')" ]; judge $?

intro "network" \
  "Runs the TCP echo, TLS, UDP and Unix socket examples, on this machine" \
  "only. Each ends by itself." \
  "Do: if macOS shows a firewall dialog, note it: you are asked afterwards." \
  "Expected: output from each and no error."
net=0
for e in echo tls udp unix_socket; do
  capture "tygin run examples/$e.tgn" "$tygin" run "examples/$e.tgn" || net=1
done
judge $net
printf 'Did a firewall or permission dialog appear? Describe it, or just press Enter: '
read -r note || exit 1
[ -z "$note" ] || printf '   dialog: %s\n' "$note" >>"$result"

intro "debug build" \
  "Runs examples/hello.tgn built for a debugger (-g). Nothing to do." \
  "Expected: 10! = 3628800, and no compiler errors."
capture "tygin run -g examples/hello.tgn" "$tygin" run -g examples/hello.tgn
[ "$(cat "$work/out")" = "10! = 3628800" ]; judge $?

intro "reading /dev/tty" \
  "A task reads a line from /dev/tty, which kqueue does not take, while" \
  "another prints five ticks. After it ends, the CPU time it used is shown." \
  "Do: wait about 5 seconds, type hello, press Enter." \
  "Expected: five 'tick' lines BEFORE you type, then 'got hello' and 'done';" \
  "in the last line shown, both times are well under one second (a" \
  "program that waits by spinning would show about 5 seconds)."
interactive env TYGIN_WORKERS=1 sh -c '"$0"; times' "$tty"
ask "Ticks first, then 'got hello' and 'done', and CPU times near zero?"

printf '\n%s of %s checks failed, %s skipped. Results are in %s\n' "$bad" "$total" "$skipped" "$result" | tee -a "$result"
if [ $push -eq 1 ]; then
  branch=$(git branch --show-current)
  if [ "$branch" = master ] || [ -z "$branch" ]; then
    echo "not pushing from '${branch:-a detached HEAD}': switch to the macos branch" >&2; exit 1
  fi
  git add "$result" &&
    git commit -q -m "macOS manual check results" -- "$result" &&
    git push -u origin "$branch" || exit 1
else
  echo "to send them: git add $result && git commit -m 'macOS manual check results' && git push"
fi
