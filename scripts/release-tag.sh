#!/bin/sh
# Tags the current commit as a release and pushes the tag; the release
# workflow then builds the archives and creates a draft release.
#
#   VERSION=v0.1.0 scripts/release-tag.sh
#
# Stops unless this is master without changes to tracked files, equal to
# origin/master, the ci workflow passed for the commit, and the tag is new.
# Needs gh, logged in.
set -eu
cd "$(dirname "$0")/.."
die() { echo "release-tag.sh: $*" >&2; exit 1; }

version=${VERSION:-}
printf '%s\n' "$version" | grep -qxE 'v(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)(-[0-9A-Za-z.]+)?' ||
  die "VERSION must look like v0.1.0 or v0.1.0-rc.1, got '$version'"
command -v gh >/dev/null 2>&1 || die "gh is needed to see whether CI passed"
[ "$(git branch --show-current)" = master ] || die "not on master"
[ -z "$(git status --porcelain --untracked-files=no)" ] || die "tracked files have changes; commit them first"

git fetch -q origin master
head=$(git rev-parse HEAD)
[ "$head" = "$(git rev-parse FETCH_HEAD)" ] || die "master differs from origin/master; push or pull first"
[ -z "$(git tag -l "$version")" ] || die "tag $version exists already (to undo one that was not pushed: git tag -d $version)"
remote=$(git ls-remote --tags origin "refs/tags/$version")
[ -z "$remote" ] || die "tag $version exists on origin already"

ci=$(gh run list --workflow ci --branch master --event push --commit "$head" --limit 1 \
  --json status,conclusion --jq '.[] | .status + " " + .conclusion')
[ "$ci" = "completed success" ] || die "CI has not passed for $head: ${ci:-no run found}"

git tag -a "$version" -m "Tygin $version"
git push origin "refs/tags/$version" || { git tag -d "$version" >/dev/null; die "the push failed; the local tag is removed"; }
echo "pushed $version: the release workflow now builds a draft release"
echo "  gh run list --workflow release"
echo "  gh release view $version --web    # check the draft, then publish it"
