#!/bin/sh
# Cross-compiles the programs of examples/ and tests/stdin/ for TARGET
# (default linux/arm64) with 'tygin build -target', and runs them: those for
# Linux under qemu's user emulation, those for windows/amd64 under wine. The
# programs of tests/stdin/ must print X.out (on Windows X.windows.out, if there
# is one) and exit with X.code as in tests/run.sh, the examples must exit with 0.
#
#   tests/cross.sh              build and run here
#   tests/cross.sh build DIR    only build, into DIR
#   tests/cross.sh run DIR      only run what 'build DIR' made, on a machine
#                               of the target (no qemu or wine)
#
#   Needs a C compiler for the target (zig, a cross compiler or $CC); for
#   Linux, in QEMU_LD_PREFIX, the directory that holds the target's glibc
#   (default: that of Debian's gcc-aarch64-linux-gnu, /usr/aarch64-linux-gnu).
#   JOBS programs at a time (default: one per CPU, at most 8).
# Left out are programs that link OpenSSL or SQLite, which need the target's,
# and those that use what 'tygin build' says the target does not have.
set -u
cd "$(dirname "$0")/.."
export TARGET="${TARGET:-linux/arm64}" TYGIN_BIN="${TYGIN_BIN:-./tygin}" MODE="${1:-all}" EXE="" RUN="" CFLAGS=""
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
case $TARGET in
linux/arm64) cpu=aarch64 ;;
linux/amd64) cpu=x86_64 ;;
windows/amd64) cpu=""; EXE=.exe; CFLAGS="-O2 -include $PWD/tests/cross_exit.h" ;;
*) echo "tests/cross.sh: cannot run programs for $TARGET"; exit 2 ;;
esac
if [ "$MODE" = all ]; then
  if [ -n "$cpu" ]; then
    RUN=${QEMU:-qemu-$cpu}; export QEMU_LD_PREFIX="${QEMU_LD_PREFIX:-/usr/$cpu-linux-gnu}"
    command -v "$RUN" >/dev/null || { echo "tests/cross.sh: $RUN not found (Debian/Ubuntu: apt install qemu-user)"; exit 2; }
  else
    RUN=wine; export WINEDEBUG="${WINEDEBUG:--all}"
    command -v wine >/dev/null || { echo "tests/cross.sh: wine not found (Debian/Ubuntu: apt install wine)"; exit 2; }
    if [ -z "${WINEPREFIX:-}" ]; then # a Windows of our own, stopped at the end
      export WINEPREFIX="$tmp/wine"
      trap 'wineserver -k 2>/dev/null; wineserver -w 2>/dev/null; rm -rf "$tmp"' EXIT
    fi
    wineboot -i >/dev/null 2>&1
  fi
  DIR=$tmp
else
  DIR=${2:?a directory is needed}; mkdir -p "$DIR"
  if [ "$MODE" = run ] && here=$(pwd -W 2>/dev/null); then # Git's bash on Windows
    export MSYS_NO_PATHCONV=1
    mkdir -p "${here%%:*}:/tmp" # the programs' /tmp is on this drive
  fi
fi
export DIR
jobs=${JOBS:-$(n=$(getconf _NPROCESSORS_ONLN 2>/dev/null || nproc); [ "$n" -lt 8 ] && echo "$n" || echo 8)}

cat >"$tmp/one.sh" <<'ONE'
f=$1; base=${f%.tgn}; b=$DIR/$(echo "$base" | tr / _)
if [ "$MODE" != run ]; then
  flags=$(sed -n '1,2s|^// flags: ||p' "$f")
  if ! "$TYGIN_BIN" build "$f" -target "$TARGET" -o "$b$EXE" --no-color ${CFLAGS:+-cflags "$CFLAGS"} $flags >"$b.log" 2>&1; then
    if grep -q "programs for Windows have no\|needs OpenSSL's\|needs SQLite's" "$b.log"; then echo "skip $f"
    else echo "FAIL (build): $f"; sed 's/^/  /' "$b.log"; fi
    exit
  fi
fi
[ "$MODE" = build ] && { echo "ok $f"; exit; }
[ -f "$b$EXE" ] || { echo "skip $f"; exit; }
args=$(sed -n '1,3s|^// args: ||p' "$f" | tr -d '\r')
in=/dev/null; code=0; want=$base.out
case $f in tests/stdin/*) in=$base.in; [ -f "$base.code" ] && code=$(cat "$base.code") ;; esac
[ -n "$EXE" ] && [ -f "$base.windows.out" ] && want=$base.windows.out
out=$($RUN "$b$EXE" $args <"$in" 2>"$b.log"); got=$?
[ "$MODE" = all ] && rm -f "$b$EXE"
if [ $got -ne "$code" ]; then echo "FAIL (exit $got, want $code): $f"; printf '%s\n' "$out" | tail -5 | sed 's/^/  got: /'; sed 's/^/  /' "$b.log"; exit; fi
case $f in tests/stdin/*) [ "$out" = "$(cat "$want")" ] || { echo "FAIL (output): $f"; printf '%s\n' "$out" | sed 's/^/  got: /'; exit; } ;; esac
echo "ok $f"
ONE
printf '%s\n' examples/*.tgn tests/stdin/*.tgn | xargs -P "$jobs" -n 1 sh "$tmp/one.sh" >"$tmp/log" 2>&1
grep -v '^ok \|^skip ' "$tmp/log"
ok=$(grep -c '^ok ' "$tmp/log"); skip=$(grep -c '^skip ' "$tmp/log"); fail=$(grep -c '^FAIL ' "$tmp/log")
echo "$TARGET: $ok passed, $fail failed, $skip skipped (libraries or features that the target lacks)"
[ "$fail" -eq 0 ] && [ "$ok" -gt 0 ]
