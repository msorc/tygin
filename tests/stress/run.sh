#!/bin/sh
# Stress tests for the green-thread runtime (not part of tests/run.sh:
# slow, and they need gcc with TSan and ASan).
#
#   tests/stress/run.sh [RUNS]     # default 5 runs per build and worker count
#
# Each tests/stress/X.tgn is verified, emitted as C and built four ways:
# plain -O2, ThreadSanitizer, AddressSanitizer+UBSan, and the poll(2)
# fallback (-DTLRT_POLL_FALLBACK). Programs with parallel loops are built
# with -DTL_PAR_EAGER, which makes every loop use the pool. Every build runs RUNS times with
# TYGIN_WORKERS=1, 2 and the default (all cores), under a timeout, and
# must print X.out with no sanitizer report and exit with the status in
# X.code (0 if there is none). TLS programs (TYGIN_TLS in the C) link
# -lssl -lcrypto and read the certificates of tests/tls; those of std/sqlite
# link -lsqlite3 and are skipped without sqlite3.h. io_poll gets its input 2 s late, so its
# ticks must print before the read finishes: a task blocked on stdin
# must not hold up its worker. pipe_full writes into a pipe that nobody
# reads for 3 s; its output is compared sorted and counted.
# ASan runs with leak detection (not on macOS) and the slow malloc unwinder, so that a
# leak is reported even if a stack switch was not announced to ASan.
# TSan reads tests/stress/tsan.supp (reports from inside OpenSSL, which
# is not instrumented), LeakSanitizer reads tests/stress/lsan.supp.
cd "$(dirname "$0")/../.." || exit 2
runs=${1:-5}
cc=${CC:-gcc}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
go build -o "$tmp/tygin" ./cmd/tygin || exit 2
pass=0
failn=0
# LeakSanitizer does not run on macOS.
leaks=1
shim=""
if [ "$(uname)" = Darwin ]; then leaks=0; shim=tests/stress/darwin.c; fi
fail() { echo "FAIL: $*"; failn=$((failn+1)); }
for src in tests/stress/*.tgn; do
  name=$(basename "$src" .tgn)
  want="tests/stress/$name.out"
  code=0
  if [ -f "tests/stress/$name.code" ]; then code=$(cat "tests/stress/$name.code"); fi
  if ! "$tmp/tygin" emit-c "$src" > "$tmp/$name.c" 2> "$tmp/err"; then
    fail "$src does not verify"; cat "$tmp/err"; continue
  fi
  b="$tmp/$name"
  libs=""
  # Parallel loops: chunks of one iteration, shared from the start.
  if grep -q TYGIN_PARALLEL "$b.c"; then libs="-DTL_PAR_EAGER"; fi
  if grep -q TYGIN_TLS "$b.c"; then libs="-lssl -lcrypto"; fi
  if grep -q '#include <sqlite3.h>' "$b.c"; then
    libs="-lsqlite3"
    if ! echo '#include <sqlite3.h>' | $cc -E - >/dev/null 2>&1; then echo "SKIP: $name: no sqlite3.h"; continue; fi
  fi
  $cc -O2 -pthread -w "$b.c" $shim -o "${b}_plain" $libs &&
  $cc -O1 -g -pthread -w -fsanitize=thread "$b.c" $shim -o "${b}_tsan" $libs &&
  $cc -O1 -g -pthread -w -fsanitize=address,undefined "$b.c" $shim -o "${b}_asan" $libs &&
  $cc -O2 -pthread -w -DTLRT_POLL_FALLBACK "$b.c" $shim -o "${b}_poll" $libs || { fail "$src does not compile"; continue; }
  for kind in plain tsan asan poll; do
    for w in 1 2 ""; do
      # io_poll's ordering check needs a single worker.
      if [ "$name" = io_poll ] && [ "$w" != 1 ]; then continue; fi
      i=0
      while [ $i -lt "$runs" ]; do
        i=$((i+1))
        export TYGIN_WORKERS="$w" ASAN_OPTIONS=detect_leaks=$leaks:fast_unwind_on_malloc=0 TSAN_OPTIONS=suppressions=$PWD/tests/stress/tsan.supp LSAN_OPTIONS=print_suppressions=0:suppressions=$PWD/tests/stress/lsan.supp
        case $name in
        io_poll)
          # The 2 s start when the program's side of the pipe is opened: on a
          # busy machine the files before it can take that long.
          rm -f "$tmp/in"; mkfifo "$tmp/in"
          (exec 3> "$tmp/in"; sleep 2; echo 42 >&3) &
          timeout 60 "${b}_$kind" > "$tmp/out" 2> "$tmp/err" < "$tmp/in"
          rc=$?
          wait $! ;;
        pipe_full)
          { timeout 60 "${b}_$kind" 2> "$tmp/err"; echo $? > "$tmp/rc"; } | (sleep 3; cat) | sort | uniq -c | sed 's/^ *//' > "$tmp/out"
          rc=$(cat "$tmp/rc") ;;
        *)
          timeout 60 "${b}_$kind" < /dev/null > "$tmp/out" 2> "$tmp/err"
          rc=$? ;;
        esac
        label="$name ($kind, workers=${w:-all}, run $i)"
        if [ "$rc" -ne "$code" ]; then
          fail "$label: exit $rc, want $code"; head -30 "$tmp/err"
        elif grep -q "WARNING: ThreadSanitizer\|ERROR: AddressSanitizer\|ERROR: LeakSanitizer\|runtime error:" "$tmp/err"; then
          fail "$label: sanitizer report"; grep -m 1 -A 30 "WARNING\|ERROR\|runtime error" "$tmp/err"
        elif ! cmp -s "$tmp/out" "$want"; then
          fail "$label: wrong output"; diff "$want" "$tmp/out" | head -5
        else
          pass=$((pass+1))
        fi
      done
    done
  done
done
echo "$pass passed, $failn failed"
[ $failn -eq 0 ]
