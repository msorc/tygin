#!/bin/sh
# Runs examples and apps (must verify and run) and failing tests (must fail with the expected message).
set -u
cd "$(dirname "$0")/.."
TYGIN_BIN=${TYGIN_BIN:-./tygin}
pass=0; failn=0
for f in examples/*.tygin apps/*.tygin; do
  if $TYGIN_BIN run "$f" --no-color </dev/null >/dev/null 2>/tmp/tygin_err; then pass=$((pass+1)); else echo "FAIL (should pass): $f"; cat /tmp/tygin_err; failn=$((failn+1)); fi
done
for f in tests/fail/*.tygin; do
  want=$(head -1 "$f" | sed 's|^// expect: ||')
  out=$($TYGIN_BIN check "$f" --no-color 2>&1)
  if [ $? -ne 0 ] && printf '%s' "$out" | grep -qF "$want"; then pass=$((pass+1)); else echo "FAIL (wrong diagnostic): $f"; echo "  want: $want"; printf '%s\n' "$out" | sed 's/^/  /'; failn=$((failn+1)); fi
done
echo "$pass passed, $failn failed"
[ $failn -eq 0 ]
