#!/bin/sh
# Runs examples and apps (must verify and run) and failing tests (must fail with the expected message).
#
#   tests/run.sh              all of it
#   SHARD=1/4 tests/run.sh    the first of four parts, which may run at the same time
#   HARDENED=1 tests/run.sh   every program that is run, built with --hardened: the
#                             results must be the same (what is only checked is left out)
set -u
cd "$(dirname "$0")/.."
TYGIN_BIN=${TYGIN_BIN:-./tygin}
ERRF=$(mktemp "${TMPDIR:-/tmp}/tygin_err.XXXXXX"); trap 'rm -f "$ERRF"' EXIT
pass=0; failn=0
hard=; [ "${HARDENED:-0}" = 0 ] || hard=--hardened
# 'mine' counts the files of all loops, and tells which are of this part.
shard=${SHARD:-1/1}; shards=${shard#*/}; shard=${shard%/*}; seen=0
mine() { seen=$((seen+1)); [ $((seen % shards)) -eq $((shard % shards)) ]; }
# A file may ask for checker flags with a line '// flags: ...' in its header.
flags() { sed -n '1,2s|^// flags: ||p' "$1"; }
# A line '// args: a b c' in the header gives the program's arguments.
pargs() { sed -n '1,3s|^// args: ||p' "$1"; }
# A line '// needs: sqlite3.h' in the header names a C header that building the
# program takes; without it on this machine, the program is not built or run
# (checking it needs no header). 'lacks FILE' says so, once.
lacks() {
  need=$(sed -n '1,3s|^// needs: ||p' "$1")
  [ -n "$need" ] || return 1
  case " $have " in *" $need "*) return 1 ;; esac
  case " $missing " in *" $need "*) skipped=$((skipped+1)); return 0 ;; esac
  if printf '#include <%s>\n' "$need" | ${CC:-cc} -E - >/dev/null 2>&1; then have="$have $need"; return 1; fi
  missing="$missing $need"; skipped=$((skipped+1))
  echo "SKIP: the programs that need $need are not run: the C compiler does not find it"
  return 0
}
have=""; missing=""; skipped=0
# On Windows (Git's bash sets OS) a program may use what Windows lacks: the
# compiler refuses it, and it is skipped. 'refused' tells so after a failure.
if [ "${OS:-}" = Windows_NT ] && here=$(pwd -W 2>/dev/null); then
  mkdir -p "${here%%:*}:/tmp" # the programs' /tmp is on this drive
fi
unsupported=0
refused() {
  [ "${OS:-}" = Windows_NT ] && grep -q "programs for Windows have no" "$ERRF" || return 1
  unsupported=$((unsupported+1))
}
for f in examples/*.tgn apps/*.tgn apps/*/main.tgn; do
  mine || continue
  lacks "$f" && continue
  if $TYGIN_BIN run "$f" $hard --no-color $(flags "$f") -- $(pargs "$f") </dev/null >/dev/null 2>"$ERRF"; then pass=$((pass+1)); elif refused; then :; else echo "FAIL (should pass): $f"; cat "$ERRF"; failn=$((failn+1)); fi
done
# Programs in tests/stdin/ read X.in on stdin and must print exactly X.out
# (on macOS X.darwin.out, if there is one: its errno numbers differ; on
# Windows X.windows.out).
# An optional X.code gives the expected exit status (default 0), and an
# optional X.err a line that must appear on stderr (runtime checks).
for f in tests/stdin/*.tgn; do
  mine || continue
  base=${f%.tgn}
  code=0; [ -f "$base.code" ] && code=$(cat "$base.code")
  want=$base.out
  if [ "$(uname)" = Darwin ] && [ -f "$base.darwin.out" ]; then want=$base.darwin.out; fi
  if [ "${OS:-}" = Windows_NT ] && [ -f "$base.windows.out" ]; then want=$base.windows.out; fi
  out=$($TYGIN_BIN run "$f" $hard --no-color $(flags "$f") <"$base.in" 2>"$ERRF"); got=$?
  if [ $got -eq "$code" ] && [ "$out" = "$(cat "$want")" ] && { [ ! -f "$base.err" ] || grep -qF "$(cat "$base.err")" "$ERRF"; }; then pass=$((pass+1)); elif refused; then :; else echo "FAIL (stdin program, exit $got, want $code): $f"; printf '%s\n' "$out" | sed 's/^/  got: /'; cat "$ERRF"; failn=$((failn+1)); fi
done
# A few of them with --hardened, which HARDENED=1 does with all.
for n in array_recursion borrow_apart checked_index checked_match eval_order lines_task match_in_place order_book parse_u64 text_equal; do
  mine || continue
  [ -z "$hard" ] || break
  base=tests/stdin/$n
  code=0; [ -f "$base.code" ] && code=$(cat "$base.code")
  out=$($TYGIN_BIN run "$base.tgn" --hardened --no-color $(flags "$base.tgn") <"$base.in" 2>"$ERRF"); got=$?
  if [ $got -eq "$code" ] && [ "$out" = "$(cat "$base.out")" ] && ! grep -q 'checker had proved' "$ERRF"; then pass=$((pass+1)); else echo "FAIL (--hardened, exit $got, want $code): $base.tgn"; printf '%s\n' "$out" | sed 's/^/  got: /'; cat "$ERRF"; failn=$((failn+1)); fi
done
# Programs with 'test fn's in examples/ and apps/ must pass 'tygin test'
# (apps/stockroom/e2e_test.tgn is a server and its clients over loopback).
for f in $(grep -l '^test fn' examples/*.tgn apps/*.tgn apps/*/*.tgn 2>/dev/null); do
  mine || continue
  lacks "$f" && continue
  if out=$($TYGIN_BIN test "$f" $hard --no-color </dev/null 2>"$ERRF"); then pass=$((pass+1)); elif refused; then :; else echo "FAIL (tygin test should pass): $f"; printf '%s\n' "$out" | sed 's/^/  got: /'; cat "$ERRF"; failn=$((failn+1)); fi
done
# Programs with 'bench fn's must run under 'tygin bench' (quick: 5 ms each).
for f in $(grep -l '^bench fn' examples/*.tgn apps/*.tgn 2>/dev/null); do
  mine || continue
  if $TYGIN_BIN bench "$f" $hard -time 5ms --no-color </dev/null >/dev/null 2>"$ERRF"; then pass=$((pass+1)); else echo "FAIL (tygin bench should pass): $f"; cat "$ERRF"; failn=$((failn+1)); fi
done
# Files in tests/test/ run with 'tygin test': stdout must be exactly X.out
# and the exit status X.code (default 0).
for f in tests/test/*.tgn; do
  mine || continue
  lacks "$f" && continue
  base=${f%.tgn}
  code=0; [ -f "$base.code" ] && code=$(cat "$base.code")
  # Without traces: what was inlined, and so the lines, depends on the C compiler.
  out=$(TYGIN_TRACE=off $TYGIN_BIN test "$f" $hard --no-color $(flags "$f") </dev/null 2>"$ERRF"); got=$?
  if [ $got -eq "$code" ] && [ "$out" = "$(cat "$base.out")" ]; then pass=$((pass+1)); elif refused; then :; else echo "FAIL (tygin test, exit $got, want $code): $f"; printf '%s\n' "$out" | sed 's/^/  got: /'; cat "$ERRF"; failn=$((failn+1)); fi
done
for f in tests/fail/*.tgn; do
  [ -z "$hard" ] || break
  mine || continue
  want=$(head -1 "$f" | sed 's|^// expect: ||')
  out=$($TYGIN_BIN check "$f" --no-color $(flags "$f") 2>&1)
  if [ $? -ne 0 ] && printf '%s' "$out" | grep -qF "$want"; then pass=$((pass+1)); else echo "FAIL (wrong diagnostic): $f"; echo "  want: $want"; printf '%s\n' "$out" | sed 's/^/  /'; failn=$((failn+1)); fi
done
# Projects in tests/pkg/ use packages through 'replace' lines to local
# directories (no network, an empty module cache): X/main.tgn must print
# X/main.out, X/fail_*.tgn must fail with their '// expect:' text, and
# 'tygin pkg verify' must pass.
pkgcache=$(mktemp -d)
pkgbin=$TYGIN_BIN; case $pkgbin in /*) ;; */*) pkgbin=$PWD/$pkgbin ;; esac
for m in tests/pkg/*/tygin.pkg; do
  mine || continue
  d=$(dirname "$m")
  if [ -f "$d/main.tgn" ]; then
    out=$(TYGIN_PKG=$pkgcache $TYGIN_BIN run "$d/main.tgn" $hard --no-color </dev/null 2>"$ERRF")
    if [ $? -eq 0 ] && [ "$out" = "$(cat "$d/main.out")" ]; then pass=$((pass+1)); else echo "FAIL (package program): $d/main.tgn"; printf '%s\n' "$out" | sed 's/^/  got: /'; cat "$ERRF"; failn=$((failn+1)); fi
  fi
  for f in "$d"/fail_*.tgn; do
    [ -e "$f" ] && [ -z "$hard" ] || continue
    want=$(head -1 "$f" | sed 's|^// expect: ||')
    out=$(TYGIN_PKG=$pkgcache $TYGIN_BIN check "$f" --no-color 2>&1)
    if [ $? -ne 0 ] && printf '%s' "$out" | grep -qF "$want"; then pass=$((pass+1)); else echo "FAIL (wrong diagnostic): $f"; echo "  want: $want"; printf '%s\n' "$out" | sed 's/^/  /'; failn=$((failn+1)); fi
  done
  if (cd "$d" && TYGIN_PKG=$pkgcache "$pkgbin" pkg verify) >/dev/null 2>"$ERRF"; then pass=$((pass+1)); else echo "FAIL (tygin pkg verify): $d"; cat "$ERRF"; failn=$((failn+1)); fi
done
rm -rf "$pkgcache"
# Warnings ('overflow warn' header or '--warn-overflow'): 'tygin check' must
# succeed, its output must contain the '// warn:' text of the header and not
# the '// not:' text. A '// flags:' line (line 2) gives checker flags.
for f in tests/warn/*.tgn; do
  [ -z "$hard" ] || break
  mine || continue
  want=$(sed -n '1s|^// warn: ||p' "$f"); not=$(sed -n '2,3s|^// not: ||p' "$f")
  out=$($TYGIN_BIN check "$f" --no-color $(flags "$f") 2>&1); rc=$?
  if [ $rc -eq 0 ] && printf '%s' "$out" | grep -qF "$want" && { [ -z "$not" ] || ! printf '%s' "$out" | grep -qF "$not"; }; then pass=$((pass+1)); else echo "FAIL (warnings): $f"; printf '%s\n' "$out" | sed 's/^/  /'; failn=$((failn+1)); fi
  # --no-check-overflow silences every overflow warning.
  if $TYGIN_BIN check "$f" --no-color --no-check-overflow 2>&1 | grep -qE '^warning: .*(overflow|below 0)'; then echo "FAIL (--no-check-overflow warns): $f"; failn=$((failn+1)); else pass=$((pass+1)); fi
done
# Every complete program (a ```tygin block with 'fn main') in docs/ must verify.
# Each is checked from a directory mirroring its page's, next to a link to
# apps/, so an import relative to the page ("std/vec") works.
tmpd=$(mktemp -d)
ln -s "$PWD/apps" "$tmpd/apps"
for f in README.md docs/*.md docs/*/*.md; do
  mkdir -p "$tmpd/$(dirname "$f")"
  awk -v out="$tmpd/$(dirname "$f")/$(echo "$f" | tr '/' '_')" '
    /^```tygin/ { inb=1; buf=""; next }
    /^```/ && inb { inb=0; if (buf ~ /fn main/) { n++; print buf > (out "_" n ".tgn"); close(out "_" n ".tgn") } next }
    inb { buf = buf $0 "\n" }' "$f"
done
# The same for the Claude Code skill, as if one level inside the repository
# (so a relative import such as "../apps/lib/ints" would work too).
mkdir -p "$tmpd/skill"
for f in .claude/skills/tygin/*.md .claude/skills/tygin/references/*.md; do
  [ -e "$f" ] || continue
  awk -v out="$tmpd/skill/$(basename "$f" .md)" '
    /^```tygin/ { inb=1; buf=""; next }
    /^```/ && inb { inb=0; if (buf ~ /fn main/) { n++; print buf > (out "_" n ".tgn"); close(out "_" n ".tgn") } next }
    inb { buf = buf $0 "\n" }' "$f"
done
for f in "$tmpd"/*.tgn "$tmpd"/docs/*.tgn "$tmpd"/docs/*/*.tgn "$tmpd"/skill/*.tgn; do
  [ -z "$hard" ] || break
  mine || continue
  [ -e "$f" ] || continue
  if $TYGIN_BIN check "$f" --no-color >/dev/null 2>"$ERRF"; then pass=$((pass+1)); else echo "FAIL (docs example): $(basename "$f")"; cat "$ERRF"; failn=$((failn+1)); fi
done
rm -rf "$tmpd"
if [ "$shard" -eq 1 ] && [ -z "$hard" ]; then # what is not a loop is in the first part
# A new project, outside the repository and without TYGIN_STD, passes its test.
newd=$(mktemp -d)
if (cd "$newd" && unset TYGIN_STD && "$pkgbin" init demo && cd demo && "$pkgbin" test && "$pkgbin" doc std/text && test -f .claude/skills/tygin/SKILL.md) >"$ERRF" 2>&1; then pass=$((pass+1)); else echo "FAIL (tygin init):"; cat "$ERRF"; failn=$((failn+1)); fi
rm -rf "$newd"
# The eval suite (evals/README.md): every reference solution passes its
# task's graders, and wrong ones do not. Offline; no model is run.
if [ "${OS:-}" = Windows_NT ]; then : # its graders are for Unix
elif out=$(TYGIN_BIN=$TYGIN_BIN evals/run.sh selftest 2>&1); then pass=$((pass+1)); else echo "FAIL (evals/run.sh selftest):"; printf '%s\n' "$out" | grep -v '^ok' | sed 's/^/  /'; failn=$((failn+1)); fi
# Examples and apps are kept in canonical 'tygin fmt' style.
if out=$($TYGIN_BIN fmt -check examples/*.tgn apps/*.tgn apps/*/*.tgn std/*.tgn tests/stdin/*.tgn tests/test/*.tgn tests/warn/*.tgn tests/warn/lib/*.tgn tests/fuzz/*.tgn tests/pkg/*/*.tgn tests/pkg/*/*/*.tgn evals/tasks/*/*/*.tgn 2>&1); then pass=$((pass+1)); else echo "FAIL (not formatted; run tygin fmt):"; printf '%s\n' "$out" | sed 's/^/  /'; failn=$((failn+1)); fi
fi
[ $unsupported -eq 0 ] || echo "$unsupported skipped (features that programs for Windows do not have)"
[ $skipped -eq 0 ] || echo "$skipped skipped (missing headers:$missing)"
echo "$pass passed, $failn failed"
[ $failn -eq 0 ]
