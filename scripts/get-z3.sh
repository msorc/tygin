#!/bin/sh
# Downloads the pinned z3 for this machine (scripts/z3.sha256), verifies its
# SHA-256 and puts the binary into DIR (default: ./z3-bin). For CI and for
# developers without z3; release archives ship their own.
set -eu
cd "$(dirname "$0")/.."
dir=${1:-z3-bin}
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) zip=$(awk '/x64-glibc/ {print $2}' scripts/z3.sha256) ;;
  Linux-aarch64|Linux-arm64) zip=$(awk '/arm64-glibc/ {print $2}' scripts/z3.sha256) ;;
  Darwin-arm64) zip=$(awk '/arm64-osx/ {print $2}' scripts/z3.sha256) ;;
  *) echo "get-z3.sh: no pinned z3 for $(uname -s) $(uname -m)" >&2; exit 1 ;;
esac
ver=$(echo "$zip" | sed 's/^z3-\([0-9.]*\)-.*/\1/')
want=$(awk -v z="$zip" '$2 == z {print $1}' scripts/z3.sha256)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/tygin-z3.XXXXXX"); trap 'rm -rf "$tmp"' EXIT
curl -fsSL -o "$tmp/$zip" "https://github.com/Z3Prover/z3/releases/download/z3-$ver/$zip"
if command -v sha256sum >/dev/null 2>&1; then got=$(sha256sum "$tmp/$zip" | cut -d' ' -f1); else got=$(shasum -a 256 "$tmp/$zip" | cut -d' ' -f1); fi
[ "$got" = "$want" ] || { echo "get-z3.sh: checksum mismatch for $zip: got $got, want $want" >&2; exit 1; }
unzip -q "$tmp/$zip" "${zip%.zip}/bin/z3" -d "$tmp"
mkdir -p "$dir"
cp "$tmp/${zip%.zip}/bin/z3" "$dir/z3"; chmod 755 "$dir/z3"
echo "z3 $ver in $dir"
