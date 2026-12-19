#!/bin/sh
# Verification time of the repository: 'tygin check' on every program in
# examples/ and apps/ (and std/), with the proof cache off, so each run
# asks the solver again. Prints one line per file (milliseconds, slowest
# first) and the total, so a solver-time regression shows up as a number.
# Usage: tests/bench_check.sh [-u] [FILE...]   (-u: directory order instead of
# slowest first); TYGIN_BIN picks the compiler (default ./tygin).
set -u
cd "$(dirname "$0")/.."
TYGIN_BIN=${TYGIN_BIN:-./tygin}
export TYGIN_CACHE=off
sorted=1
if [ "${1:-}" = "-u" ]; then sorted=0; shift; fi
if [ $# -eq 0 ]; then set -- examples/*.tgn apps/*.tgn apps/*/main.tgn std/*.tgn; fi
now_ms() { date +%s%N | cut -b1-13; }
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
total=0; failn=0
start=$(now_ms)
for f in "$@"; do
  flags=$(sed -n '1,2s|^// flags: ||p' "$f")
  t0=$(now_ms)
  if ! $TYGIN_BIN check "$f" --no-color $flags >/dev/null 2>&1; then failn=$((failn+1)); mark=" FAILED"; else mark=""; fi
  ms=$(( $(now_ms) - t0 ))
  total=$((total + ms))
  printf '%8d ms  %s%s\n' "$ms" "$f" "$mark" >>"$tmp"
done
wall=$(( $(now_ms) - start ))
if [ $sorted -eq 1 ]; then sort -rn "$tmp"; else cat "$tmp"; fi
printf '%8d ms  total over %d files (wall %d ms, %d failed)\n' "$total" "$#" "$wall" "$failn"
[ $failn -eq 0 ]
