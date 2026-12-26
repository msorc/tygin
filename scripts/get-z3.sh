#!/bin/sh
# Downloads the pinned z3 for this machine (scripts/z3.sha256), verifies its
# SHA-256 and puts the binary into DIR (default: ./z3-bin). For CI and for
# developers without z3; release archives ship their own.
set -eu
cd "$(dirname "$0")/.."
dir=${1:-z3-bin}
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) zip=$(awk '/manylinux.*x86_64/ {print $2}' scripts/z3.sha256) ;;
  Linux-aarch64|Linux-arm64) zip=$(awk '/arm64-glibc/ {print $2}' scripts/z3.sha256) ;;
  Darwin-arm64) zip=$(awk '/arm64-osx/ {print $2}' scripts/z3.sha256) ;;
  MINGW*-x86_64|MSYS*-x86_64) zip=$(awk '/win_amd64/ {print $2}' scripts/z3.sha256) ;; # Git's bash
  *) echo "get-z3.sh: no pinned z3 for $(uname -s) $(uname -m)" >&2; exit 1 ;;
esac
case $zip in
  *.whl) ver=$(echo "$zip" | sed 's/^z3_solver-\([0-9]*\.[0-9]*\.[0-9]*\).*/\1/')
         url=https://files.pythonhosted.org/packages/py3/z/z3-solver/$zip
         bin=${zip%%-py3-*}.data/data/bin/z3 ;;
  *) ver=$(echo "$zip" | sed 's/^z3-\([0-9.]*\)-.*/\1/')
     url=https://github.com/Z3Prover/z3/releases/download/z3-$ver/$zip
     bin=${zip%.zip}/bin/z3 ;;
esac
case $zip in *win_amd64*) bin=$bin.exe ;; esac
want=$(awk -v z="$zip" '$2 == z {print $1}' scripts/z3.sha256)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/tygin-z3.XXXXXX"); trap 'rm -rf "$tmp"' EXIT
curl -fsSL -o "$tmp/$zip" "$url"
if command -v sha256sum >/dev/null 2>&1; then got=$(sha256sum "$tmp/$zip" | cut -d' ' -f1); else got=$(shasum -a 256 "$tmp/$zip" | cut -d' ' -f1); fi
[ "$got" = "$want" ] || { echo "get-z3.sh: checksum mismatch for $zip: got $got, want $want" >&2; exit 1; }
mkdir -p "$dir"
case $zip in
  *win_amd64*) # with the libraries of Microsoft's C++ compiler that it needs
    # Git's bash has no unzip, but the tar of Windows reads zip files.
    set -- "$bin" z3/lib/msvcp140.dll z3/lib/vcruntime140.dll z3/lib/vcruntime140_1.dll
    "${SYSTEMROOT:-C:/Windows}/System32/tar.exe" -xf "$tmp/$zip" -C "$tmp" "$@"
    for f; do cp "$tmp/$f" "$dir/"; done ;;
  *) unzip -q "$tmp/$zip" "$bin" -d "$tmp"
     cp "$tmp/$bin" "$dir/z3"; chmod 755 "$dir/z3" ;;
esac
echo "z3 $ver in $dir"
