#!/bin/sh
# Runs examples and apps (must verify and run) and failing tests (must fail with the expected message).
set -u
cd "$(dirname "$0")/.."
TYGIN_BIN=${TYGIN_BIN:-./tygin}
pass=0; failn=0
# A file may ask for checker flags with a line '// flags: ...' in its header.
flags() { sed -n '1,2s|^// flags: ||p' "$1"; }
for f in examples/*.tygin apps/*.tygin; do
  if $TYGIN_BIN run "$f" --no-color $(flags "$f") </dev/null >/dev/null 2>/tmp/tygin_err; then pass=$((pass+1)); else echo "FAIL (should pass): $f"; cat /tmp/tygin_err; failn=$((failn+1)); fi
done
# Programs in tests/stdin/ read X.in on stdin and must print exactly X.out.
for f in tests/stdin/*.tygin; do
  base=${f%.tygin}
  if out=$($TYGIN_BIN run "$f" --no-color $(flags "$f") <"$base.in" 2>/tmp/tygin_err) && [ "$out" = "$(cat "$base.out")" ]; then pass=$((pass+1)); else echo "FAIL (stdin program): $f"; printf '%s\n' "$out" | sed 's/^/  got: /'; cat /tmp/tygin_err; failn=$((failn+1)); fi
done
for f in tests/fail/*.tygin; do
  want=$(head -1 "$f" | sed 's|^// expect: ||')
  out=$($TYGIN_BIN check "$f" --no-color $(flags "$f") 2>&1)
  if [ $? -ne 0 ] && printf '%s' "$out" | grep -qF "$want"; then pass=$((pass+1)); else echo "FAIL (wrong diagnostic): $f"; echo "  want: $want"; printf '%s\n' "$out" | sed 's/^/  /'; failn=$((failn+1)); fi
done
# Every complete program (a ```tygin block with 'fn main') in docs/ must verify.
tmpd=$(mktemp -d)
for f in README.md docs/*.md docs/*/*.md; do
  awk -v out="$tmpd/$(echo "$f" | tr '/' '_')" '
    /^```tygin/ { inb=1; buf=""; next }
    /^```/ && inb { inb=0; if (buf ~ /fn main/) { n++; print buf > (out "_" n ".tygin"); close(out "_" n ".tygin") } next }
    inb { buf = buf $0 "\n" }' "$f"
done
# The same for the Claude Code skill; its programs import "../apps/lib/..."
# as if they sat one level inside the repository.
mkdir -p "$tmpd/skill" && ln -s "$PWD/apps" "$tmpd/apps"
for f in .claude/skills/tygin/*.md .claude/skills/tygin/references/*.md; do
  [ -e "$f" ] || continue
  awk -v out="$tmpd/skill/$(basename "$f" .md)" '
    /^```tygin/ { inb=1; buf=""; next }
    /^```/ && inb { inb=0; if (buf ~ /fn main/) { n++; print buf > (out "_" n ".tygin"); close(out "_" n ".tygin") } next }
    inb { buf = buf $0 "\n" }' "$f"
done
for f in "$tmpd"/*.tygin "$tmpd"/skill/*.tygin; do
  [ -e "$f" ] || continue
  if $TYGIN_BIN check "$f" --no-color >/dev/null 2>/tmp/tygin_err; then pass=$((pass+1)); else echo "FAIL (docs example): $(basename "$f")"; cat /tmp/tygin_err; failn=$((failn+1)); fi
done
rm -rf "$tmpd"
# Examples and apps are kept in canonical 'tygin fmt' style.
if out=$($TYGIN_BIN fmt -check examples/*.tygin apps/*.tygin apps/lib/*.tygin tests/stdin/*.tygin 2>&1); then pass=$((pass+1)); else echo "FAIL (not formatted; run tygin fmt):"; printf '%s\n' "$out" | sed 's/^/  /'; failn=$((failn+1)); fi
echo "$pass passed, $failn failed"
[ $failn -eq 0 ]
