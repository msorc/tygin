#!/bin/sh
# Publishes a release of the current commit, from start to end: pushes
# master, waits for CI, tags, waits for the archives and publishes the release.
#
#   VERSION=v0.1.0 scripts/publish-release.sh
#   DRAFT=1 VERSION=v0.1.0 scripts/publish-release.sh   stop before publishing
#
# It can be stopped and run again: steps that are done are skipped, and a tag
# that exists is released as it is, whatever master is now. Needs gh, logged
# in. Only the push of master uses git's own login, so a
# passphrase is asked for at the start or not at all.
set -eu
cd "$(dirname "$0")/.."
die() { echo "publish-release.sh: $*" >&2; exit 1; }
say() { echo "== $*"; }
POLL=${POLL:-20} # seconds between two looks at a workflow

version=${VERSION:-}
printf '%s\n' "$version" | grep -qxE 'v(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)(-[0-9A-Za-z.]+)?' ||
  die "VERSION must look like v0.1.0 or v0.1.0-rc.1, got '$version'"
command -v gh >/dev/null 2>&1 || die "gh is needed (https://cli.github.com)"
gh auth status >/dev/null 2>&1 || die "gh is not logged in, or GitHub cannot be reached: gh auth status"

# wait_run WORKFLOW BRANCH COMMIT: waits until the run has ended; fails
# unless it passed. A look that fails (network) is repeated.
wait_run() {
  id=; state=; last=; n=0
  while :; do
    if run=$(gh run list --workflow "$1" --branch "$2" --event push --commit "$3" --limit 1 \
        --json databaseId,status,conclusion --jq '.[] | "\(.databaseId) \(.status) \(.conclusion)"' 2>/dev/null); then
      id=${run%% *}; state=${run#* }
      [ "$state" = "$last" ] || { echo "   $1: ${state:-not started} ($(date +%H:%M))"; last=$state; }
    fi
    case $state in
      "completed success") return 0 ;;
      completed*) die "$1 did not pass: gh run view $id --log-failed
  If the failure is a chance one: gh run rerun $id --failed, then run this again." ;;
    esac
    n=$((n+1))
    [ -n "$id" ] || [ $((n*POLL)) -lt 300 ] || die "no $1 run for $3 after 5 minutes"
    [ $((n*POLL)) -lt 7200 ] || die "$1 has not ended after 2 hours: gh run view $id"
    sleep "$POLL"
  done
}

# The commit of the tag on GitHub, or nothing.
tagged() {
  gh api "repos/{owner}/{repo}/git/matching-refs/tags/$version" \
    --jq ".[] | select(.ref == \"refs/tags/$version\") | .object | \"\(.type) \(.sha)\"" > "$tmp/ref" || die "cannot read the tags"
  read -r type sha < "$tmp/ref" || return 0
  [ "$type" != tag ] || sha=$(gh api "repos/{owner}/{repo}/git/tags/$sha" --jq .object.sha) || die "cannot read tag $version"
  echo "$sha"
}

tmp=$(mktemp -d "${TMPDIR:-/tmp}/tygin-release.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 130' INT TERM

commit=$(tagged)
if [ -n "$commit" ]; then
  say "$version is tagged already, at $commit"
  [ "$commit" = "$(git rev-parse HEAD)" ] || echo "   note: that is not the current commit; later ones are not in it"
else
  [ "$(git branch --show-current)" = master ] || die "not on master"
  [ -z "$(git status --porcelain --untracked-files=no)" ] || die "tracked files have changes; commit them first"
  commit=$(git rev-parse HEAD)
  [ -z "$(git tag -l "$version")" ] || [ "$(git rev-parse "$version^{commit}")" = "$commit" ] ||
    die "there is a local tag $version at another commit: git tag -d $version"
  if [ "$(gh api "repos/{owner}/{repo}/commits/master" --jq .sha)" != "$commit" ]; then
    say "pushing master"
    git push origin "$commit:refs/heads/master" || die "the push failed; if master is behind, pull first"
  fi
  say "waiting for CI of $commit (about 15 minutes)"
  wait_run ci master "$commit"
  say "tagging $version"
  gh api "repos/{owner}/{repo}/git/refs" -f "ref=refs/tags/$version" -f "sha=$commit" >/dev/null || die "cannot create the tag"
  [ -n "$(git tag -l "$version")" ] || git tag "$version" "$commit"
fi

say "waiting for the archives"
wait_run release "$version" "$commit"
draft=$(gh release view "$version" --json isDraft --jq .isDraft) || die "there is no release $version, though its workflow passed"
[ "$draft" = true ] || die "$version is published already; choose another VERSION"

if [ -n "${DRAFT:-}" ]; then
  say "$version is ready, still a draft: $(gh release view "$version" --json url --jq .url)"
  exit 0
fi
pre=false; case $version in *-*) pre=true ;; esac
gh release edit "$version" --draft=false --prerelease=$pre >/dev/null || die "cannot publish; the release is still a draft"
say "published: $(gh release view "$version" --json url --jq .url)"
