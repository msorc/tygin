#!/bin/sh
# Cross-compiles the programs of examples/ and tests/stdin/ for TARGET
# (default linux/arm64) with 'tygin build -target', and runs them under
# qemu's user emulation: those of tests/stdin/ must print X.out and exit with
# X.code as in tests/run.sh, the examples must exit with 0.
#   Needs a C compiler for the target (zig, a cross gcc or $CC) and, in
#   QEMU_LD_PREFIX, the directory that holds the target's glibc (default: that
#   of Debian's gcc-aarch64-linux-gnu, /usr/aarch64-linux-gnu).
#   JOBS programs at a time (default: one per CPU, at most 8).
# Programs that link OpenSSL or SQLite are left out: they need the target's.
set -u
cd "$(dirname "$0")/.."
TARGET=${TARGET:-linux/arm64}
case $TARGET in
linux/arm64) cpu=aarch64 ;;
linux/amd64) cpu=x86_64 ;;
*) echo "tests/cross.sh: qemu runs Linux programs only, not $TARGET"; exit 2 ;;
esac
export TARGET TYGIN_BIN="${TYGIN_BIN:-./tygin}" QEMU="${QEMU:-qemu-$cpu}" QEMU_LD_PREFIX="${QEMU_LD_PREFIX:-/usr/$cpu-linux-gnu}"
command -v "$QEMU" >/dev/null || { echo "tests/cross.sh: $QEMU not found (Debian/Ubuntu: apt install qemu-user)"; exit 2; }
jobs=${JOBS:-$(n=$(getconf _NPROCESSORS_ONLN); [ "$n" -lt 8 ] && echo "$n" || echo 8)}
tmp=$(mktemp -d); export tmp; trap 'rm -rf "$tmp"' EXIT

cat >"$tmp/one.sh" <<'ONE'
f=$1; base=${f%.tgn}; b=$tmp/$(echo "$base" | tr / _)
flags=$(sed -n '1,2s|^// flags: ||p' "$f"); args=$(sed -n '1,3s|^// args: ||p' "$f")
case $("$TYGIN_BIN" emit-c "$f" --no-color $flags 2>/dev/null) in
*TYGIN_TLS* | *sqlite3.h*) echo "skip $f"; exit ;;
esac
if ! "$TYGIN_BIN" build "$f" -target "$TARGET" -o "$b" --no-color $flags >"$b.log" 2>&1; then
  echo "FAIL (build): $f"; sed 's/^/  /' "$b.log"; exit
fi
in=/dev/null; code=0
case $f in tests/stdin/*) in=$base.in; [ -f "$base.code" ] && code=$(cat "$base.code") ;; esac
out=$("$QEMU" "$b" $args <"$in" 2>"$b.log"); got=$?
rm -f "$b"
if [ $got -ne "$code" ]; then echo "FAIL (exit $got, want $code): $f"; sed 's/^/  /' "$b.log"; exit; fi
case $f in tests/stdin/*) [ "$out" = "$(cat "$base.out")" ] || { echo "FAIL (output): $f"; printf '%s\n' "$out" | sed 's/^/  got: /'; exit; } ;; esac
echo "ok $f"
ONE
printf '%s\n' examples/*.tgn tests/stdin/*.tgn | xargs -P "$jobs" -n 1 sh "$tmp/one.sh" >"$tmp/log" 2>&1
grep -v '^ok \|^skip ' "$tmp/log"
ok=$(grep -c '^ok ' "$tmp/log"); skip=$(grep -c '^skip ' "$tmp/log"); fail=$(grep -c '^FAIL ' "$tmp/log")
echo "$TARGET: $ok passed, $fail failed, $skip skipped (OpenSSL, SQLite)"
[ "$fail" -eq 0 ] && [ "$ok" -gt 0 ]
