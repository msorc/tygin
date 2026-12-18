#!/bin/sh
# Builds the release archives into dist/: for linux/amd64, linux/arm64 and
# darwin/arm64 one tygin-VERSION-OS-ARCH.tar.gz with the tygin binary, a
# pinned z3 beside it, LICENSE, LICENSE-z3 and README.txt, and
# dist/SHA256SUMS. Needs go, curl (first run), unzip, GNU tar, gzip.
#
#   scripts/release.sh            VERSION from `git describe --tags --always`
#   VERSION=v0.1.0 scripts/release.sh
#   Z3_MIRROR=/dir scripts/release.sh   take the z3 zips from a directory
#
# Reproducible: the same commit, Go toolchain and z3 pins give the same
# bytes (-trimpath, no build id, sorted tar entries, times from the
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
pinned=$(sed -n 's/^[0-9a-f]*  z3-\([0-9.]*\)-.*/\1/p' scripts/z3.sha256 | sort -u)
if [ -z "$tested" ] || [ "$tested" != "$pinned" ]; then
  echo "release.sh: TestedSolver ($tested) and scripts/z3.sha256 ($pinned) disagree" >&2
  exit 1
fi

mkdir -p "$CACHE"
fetch() { # file name -> $CACHE/name, verified
  f=$CACHE/$1
  want=$(sed -n "s/^\\([0-9a-f]*\\)  $1\$/\\1/p" scripts/z3.sha256)
  if [ ! -f "$f" ] || [ "$(sha256sum "$f" | cut -d' ' -f1)" != "$want" ]; then
    if [ -n "${Z3_MIRROR:-}" ]; then cp "$Z3_MIRROR/$1" "$f"
    else curl -fsSL -o "$f.part" "https://github.com/Z3Prover/z3/releases/download/z3-$tested/$1" && mv "$f.part" "$f"; fi
  fi
  got=$(sha256sum "$f" | cut -d' ' -f1)
  [ "$got" = "$want" ] || { echo "release.sh: checksum mismatch for $1: got $got, want $want" >&2; rm -f "$f"; exit 1; }
}

rm -f "$DIST"/tygin-*.tar.gz "$DIST/SHA256SUMS"
for target in linux-amd64:x64-glibc-2.39 linux-arm64:arm64-glibc-2.38 darwin-arm64:arm64-osx-15.7.3; do
  plat=${target%%:*}; z3suffix=${target#*:}
  goos=${plat%-*}; goarch=${plat#*-}
  name=tygin-$version-$plat
  zip=z3-$tested-$z3suffix.zip
  fetch "$zip"
  work=$DIST/.work/$name
  rm -rf "$DIST/.work/$name" "$DIST/.work/z3-$plat"; mkdir -p "$work" "$DIST/.work/z3-$plat"
  CGO_ENABLED=0 GOOS=$goos GOARCH=$goarch go build -trimpath -buildvcs=false \
    -ldflags "-s -w -buildid= -X main.version=$version" -o "$work/tygin" ./cmd/tygin
  unzip -q "$CACHE/$zip" "z3-$tested-$z3suffix/bin/z3" "z3-$tested-$z3suffix/LICENSE.txt" -d "$DIST/.work/z3-$plat"
  cp "$DIST/.work/z3-$plat/z3-$tested-$z3suffix/bin/z3" "$work/z3"
  cp "$DIST/.work/z3-$plat/z3-$tested-$z3suffix/LICENSE.txt" "$work/LICENSE-z3"
  cp LICENSE "$work/LICENSE"
  sed -e "s/@VERSION@/$version/g" -e "s/@Z3@/$tested/g" scripts/archive-README.txt > "$work/README.txt"
  chmod 755 "$work/tygin" "$work/z3"; chmod 644 "$work/LICENSE" "$work/LICENSE-z3" "$work/README.txt"
  (cd "$DIST/.work" && tar --sort=name --mtime="@$stamp" --owner=0 --group=0 --numeric-owner \
      --format=gnu -cf - "$name" | gzip -n -9 > "$DIST/$name.tar.gz")
  rm -rf "$DIST/.work/$name" "$DIST/.work/z3-$plat"
done
rmdir "$DIST/.work" 2>/dev/null || true
(cd "$DIST" && sha256sum tygin-*.tar.gz > SHA256SUMS)
ls -l "$DIST"/tygin-*.tar.gz
cat "$DIST/SHA256SUMS"
