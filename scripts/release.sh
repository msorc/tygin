#!/bin/sh
# Builds the release archives into dist/: for linux/amd64, linux/arm64 and
# darwin/arm64 one tygin-VERSION-OS-ARCH.tar.gz with the tygin binary, a
# pinned z3 beside it, LICENSE, LICENSE-z3 and README.txt, for windows/amd64
# a .zip with the same and the libraries that z3.exe needs, and
# dist/SHA256SUMS. Needs go, curl (first run), zip, unzip, GNU tar, gzip.
#
#   scripts/release.sh            VERSION from `git describe --tags --always`
#   VERSION=v0.1.0 scripts/release.sh
#   Z3_MIRROR=/dir scripts/release.sh   take the z3 downloads from a directory
#
# Reproducible: the same commit, Go toolchain and z3 pins give the same
# bytes (-trimpath, no build id, sorted entries, times from the
# commit, no gzip name or time).
set -eu
cd "$(dirname "$0")/.."
ROOT=$(pwd)
DIST=$ROOT/dist
CACHE=$DIST/.cache
version=${VERSION:-$(git describe --tags --always 2>/dev/null || echo devel)}
stamp=$(git log -1 --format=%ct 2>/dev/null || echo 0)
if [ -n "$(git status --porcelain 2>/dev/null)" ]; then
  echo "release.sh: warning: the working tree has changes; the archives are not reproducible from the commit" >&2
fi

# The pinned z3 must be the version the compiler is tested with.
tested=$(sed -n 's/^const TestedSolver = "Z3 version \([0-9.]*\)"$/\1/p' cmd/tygin/stability.go)
pinned=$(sed -n -e 's/^[0-9a-f]*  z3-\([0-9.]*\)-.*/\1/p' \
  -e 's/^[0-9a-f]*  z3_solver-\([0-9]*\.[0-9]*\.[0-9]*\).*/\1/p' scripts/z3.sha256 | sort -u)
if [ -z "$tested" ] || [ "$tested" != "$pinned" ]; then
  echo "release.sh: TestedSolver ($tested) and scripts/z3.sha256 ($pinned) disagree" >&2
  exit 1
fi

mkdir -p "$CACHE"
fetch() { # file name -> $CACHE/name, verified
  f=$CACHE/$1
  case $1 in
    *.whl) url=https://files.pythonhosted.org/packages/py3/z/z3-solver/$1 ;;
    *) url=https://github.com/Z3Prover/z3/releases/download/z3-$tested/$1 ;;
  esac
  want=$(sed -n "s/^\\([0-9a-f]*\\)  $1\$/\\1/p" scripts/z3.sha256)
  if [ ! -f "$f" ] || [ "$(sha256sum "$f" | cut -d' ' -f1)" != "$want" ]; then
    if [ -n "${Z3_MIRROR:-}" ]; then cp "$Z3_MIRROR/$1" "$f"
    else curl -fsSL -o "$f.part" "$url" && mv "$f.part" "$f"; fi
  fi
  got=$(sha256sum "$f" | cut -d' ' -f1)
  [ "$got" = "$want" ] || { echo "release.sh: checksum mismatch for $1: got $got, want $want" >&2; rm -f "$f"; exit 1; }
}

rm -f "$DIST"/tygin-*.tar.gz "$DIST"/tygin-*.zip "$DIST/SHA256SUMS"
# Every z3 of a version has the same licence; the wheel does not hold it.
z3zip=z3-$tested-arm64-glibc-2.38
fetch "$z3zip.zip"
for target in linux-amd64:z3_solver-$tested.0-py3-none-manylinux_2_27_x86_64.whl \
    linux-arm64:$z3zip.zip darwin-arm64:z3-$tested-arm64-osx-15.7.3.zip \
    windows-amd64:z3_solver-$tested.0-py3-none-win_amd64.whl; do
  plat=${target%%:*}; zip=${target#*:}
  goos=${plat%-*}; goarch=${plat#*-}
  name=tygin-$version-$plat; exe=
  [ "$goos" != windows ] || exe=.exe
  case $zip in *.whl) z3bin=${zip%%-py3-*}.data/data/bin/z3$exe ;; *) z3bin=${zip%.zip}/bin/z3 ;; esac
  fetch "$zip"
  work=$DIST/.work/$name
  rm -rf "$DIST/.work/$name" "$DIST/.work/z3-$plat"; mkdir -p "$work" "$DIST/.work/z3-$plat"
  CGO_ENABLED=0 GOOS=$goos GOARCH=$goarch go build -trimpath -buildvcs=false \
    -ldflags "-s -w -buildid= -X main.version=$version" -o "$work/tygin$exe" ./cmd/tygin
  unzip -q "$CACHE/$zip" "$z3bin" -d "$DIST/.work/z3-$plat"
  cp "$DIST/.work/z3-$plat/$z3bin" "$work/z3$exe"
  unzip -p "$CACHE/$z3zip.zip" "$z3zip/LICENSE.txt" > "$work/LICENSE-z3"
  cp LICENSE "$work/LICENSE"
  sed -e "s/@VERSION@/$version/g" -e "s/@Z3@/$tested/g" scripts/archive-README$([ -z "$exe" ] || echo -windows).txt > "$work/README.txt"
  chmod 755 "$work/tygin$exe" "$work/z3$exe"; chmod 644 "$work/LICENSE" "$work/LICENSE-z3" "$work/README.txt"
  if [ -n "$exe" ]; then
    # z3.exe needs the runtime of Microsoft's C++ compiler, which not every
    # Windows has; the z3 project ships these files beside its own.
    unzip -qj "$CACHE/$zip" z3/lib/msvcp140.dll z3/lib/vcruntime140.dll z3/lib/vcruntime140_1.dll -d "$work"
    find "$work" -exec touch -d "@$stamp" {} +
    (cd "$DIST/.work" && find "$name" | LC_ALL=C sort | TZ=UTC zip -q -X -9 "$DIST/$name.zip" -@)
  else
    (cd "$DIST/.work" && tar --sort=name --mtime="@$stamp" --owner=0 --group=0 --numeric-owner \
        --format=gnu -cf - "$name" | gzip -n -9 > "$DIST/$name.tar.gz")
  fi
  rm -rf "$DIST/.work/$name" "$DIST/.work/z3-$plat"
done
rmdir "$DIST/.work" 2>/dev/null || true
(cd "$DIST" && sha256sum tygin-*.tar.gz tygin-*.zip > SHA256SUMS)
ls -l "$DIST"/tygin-*.tar.gz "$DIST"/tygin-*.zip
cat "$DIST/SHA256SUMS"
