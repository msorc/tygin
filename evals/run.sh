#!/bin/sh
# Measures how well an LLM agent writes Tygin: see evals/README.md.
#   evals/run.sh [-n RUNS] [-j JOBS] [-model M] [-out DIR] [-timeout D] [-std-control go] [TASK..]
#   evals/run.sh report DIR [DIR2]
#   evals/run.sh rescan DIR
#   evals/run.sh selftest [TASK..]     (offline: the graders against the reference solutions)
set -eu
dir=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/tygin-evals.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 130' INT TERM
(cd "$dir/.." && go build -o "$tmp/evals" ./evals)
EVALS_DIR=$dir "$tmp/evals" "$@"
