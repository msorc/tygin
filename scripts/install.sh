#!/bin/sh
# Installs a tygin release archive. No sudo, no changes to shell profiles.
#
#   install.sh [-p PREFIX] [-s SOURCE] [-v VERSION]
#
#   SOURCE   a directory, or a base URL (https://...), holding the
#            tygin-VERSION-OS-ARCH.tar.gz archives (.zip for Windows,
#            where this runs in Git's bash) and SHA256SUMS
#            (default: the directory of this script's parent, dist/)
#   VERSION  which release; needed for a URL, and for a directory with
#            archives of several versions
#   PREFIX   where to unpack (default: $HOME/.tygin); tygin and z3 land in it
#
# The archive for this machine's OS and CPU is checked against SHA256SUMS
# before it is unpacked; then the PATH line to add is printed.
set -eu
prefix=${HOME:-.}/.tygin
src=$(cd "$(dirname "$0")/.." 2>/dev/null && pwd)/dist
version=
while getopts p:s:v:h opt; do
  case $opt in
    p) prefix=$OPTARG ;;
    s) src=$OPTARG ;;
    v) version=$OPTARG ;;
    *) sed -n '2,16p' "$0"; exit 2 ;;
  esac
done
die() { echo "install.sh: $*" >&2; exit 1; }

case $(uname -s) in Linux) os=linux ;; Darwin) os=darwin ;; MINGW*|MSYS*) os=windows ;; *) die "unsupported OS $(uname -s)" ;; esac
case $(uname -m) in x86_64|amd64) arch=amd64 ;; aarch64|arm64) arch=arm64 ;; *) die "unsupported CPU $(uname -m)" ;; esac
plat=$os-$arch
case $plat in linux-amd64|linux-arm64|darwin-arm64) ext=tar.gz ;; windows-amd64) ext=zip ;; *) die "no release for $plat" ;; esac

sha() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }

tmp=$(mktemp -d "${TMPDIR:-/tmp}/tygin-install.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
case $src in
  http://*|https://*)
    [ -n "$version" ] || die "a URL needs -v VERSION"
    name=tygin-$version-$plat.$ext
    command -v curl >/dev/null 2>&1 || die "curl is needed to download"
    curl -fsSL -o "$tmp/$name" "${src%/}/$name" || die "cannot download ${src%/}/$name"
    curl -fsSL -o "$tmp/SHA256SUMS" "${src%/}/SHA256SUMS" || die "cannot download ${src%/}/SHA256SUMS"
    ;;
  *)
    if [ -n "$version" ]; then name=tygin-$version-$plat.$ext
    else
      set -- "$src"/tygin-*-"$plat".$ext
      [ -e "$1" ] || die "no tygin-*-$plat.$ext in $src"
      [ $# -eq 1 ] || die "several versions in $src; choose one with -v"
      name=$(basename "$1")
    fi
    [ -f "$src/$name" ] || die "$src/$name not found"
    [ -f "$src/SHA256SUMS" ] || die "$src/SHA256SUMS not found"
    cp "$src/$name" "$src/SHA256SUMS" "$tmp/"
    ;;
esac

want=$(awk -v n="$name" '$2 == n { print $1 }' "$tmp/SHA256SUMS")
[ -n "$want" ] || die "$name is not listed in SHA256SUMS"
got=$(sha "$tmp/$name")
[ "$got" = "$want" ] || die "checksum mismatch for $name: got $got, want $want"
echo "checksum ok: $name"

mkdir -p "$prefix"
tar=tar
# Git's bash has no unzip, but the tar of Windows reads zip files.
[ $os != windows ] || tar=${SYSTEMROOT:-C:/Windows}/System32/tar.exe
"$tar" -xf "$tmp/$name" -C "$prefix" --strip-components=1
echo "installed to $prefix"
"$prefix/tygin" version 2>&1 | sed -n 1p || true
if ! err=$("$prefix/z3" --version 2>&1 >/dev/null); then
  echo "Note: the z3 of this archive does not run here:" >&2
  echo "$err" | sed -n '1s/^/  /p' >&2
  echo "Install another (pip install z3-solver) and set TYGIN_SMT to its path." >&2
fi
echo
echo "Add tygin to your PATH, for example in your shell profile:"
echo "  export PATH=\"$prefix:\$PATH\""
if [ $os = windows ]; then
  command -v zig >/dev/null 2>&1 || command -v x86_64-w64-mingw32-clang >/dev/null 2>&1 || \
    echo "Note: no C compiler found; install zig (winget install zig.zig) or llvm-mingw."
  exit
fi
command -v cc >/dev/null 2>&1 || command -v gcc >/dev/null 2>&1 || command -v clang >/dev/null 2>&1 || \
  echo "Note: no C compiler found; install one (Debian/Ubuntu: apt install build-essential; macOS: xcode-select --install)."
