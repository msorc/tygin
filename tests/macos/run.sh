#!/bin/sh
# Finds out what works and what does not on macOS, and writes a report
# that can be committed (for work on the port done on another machine).
#
#   tests/macos/run.sh [--push] [--quick]
#
#   --push   commit tests/macos/report and push the current branch
#   --quick  skip 'go test', the main suite and the stress tests
#
# Needs: Xcode command line tools (xcode-select --install), Go, z3
# (brew install z3) and, for TLS, OpenSSL (brew install openssl@3).
# STRESS_RUNS (default 1) is passed to tests/stress/run.sh.
# It also runs on Linux, where the macOS-only probes say "skipped".
set -u
cd "$(dirname "$0")/../.." || exit 2
push=0; quick=0
for a in "$@"; do
  case $a in
  --push) push=1 ;;
  --quick) quick=1 ;;
  *) echo "usage: $0 [--push] [--quick]" >&2; exit 2 ;;
  esac
done

root=$(pwd)
report=$root/tests/macos/report
rm -rf "$report"; mkdir -p "$report"
summary=$report/summary.txt
work=$(mktemp -d "${TMPDIR:-/tmp}/tygin_macos.XXXXXX") || exit 2
trap 'rm -rf "$work"' EXIT
trap 'exit 130' INT TERM
mkdir "$work/bin"
export TYGIN_CACHE=off

say() { echo "$*" | tee -a "$summary"; }

# Logs go into the repository: no home directory or temporary paths, and
# no more than the first and last 1500 lines.
scrub() {
  sed -e "s|$work|\$WORK|g" -e "s|$root|\$REPO|g" -e "s|$HOME|~|g" "$1" |
    awk '{ l[NR] = $0 } END { for (i = 1; i <= NR; i++) { if (NR <= 3000 || i <= 1500 || i > NR - 1500) print l[i]; else if (i == 1501) print "... (" NR - 3000 " lines cut)" } }'
}

# step NAME COMMAND...: runs it, logs to report/NAME.log, records the status.
step() {
  name=$1; shift
  printf '== %s ...\n' "$name"
  t0=$(date +%s)
  "$@" </dev/null >"$work/$name.raw" 2>&1
  rc=$?
  scrub "$work/$name.raw" >"$report/$name.log"
  if [ $rc -eq 0 ]; then st=ok; else st="FAIL($rc)"; fi
  say "$(printf '%-22s %-10s %ss' "$name" "$st" "$(($(date +%s) - t0))")"
  return $rc
}

# macOS has no timeout(1), which the stress tests use.
if ! command -v timeout >/dev/null 2>&1; then
  cat >"$work/bin/timeout" <<'SH'
#!/usr/bin/perl
my $t = shift;
my $p = fork;
if (!$p) { setpgrp(0, 0); exec @ARGV; exit 127 }
$SIG{ALRM} = sub { kill 'KILL', -$p; exit 124 };
$SIG{INT} = $SIG{TERM} = sub { kill 'KILL', -$p; exit 130 };
alarm $t;
waitpid $p, 0;
exit($? & 127 ? 128 + ($? & 127) : $? >> 8);
SH
  chmod +x "$work/bin/timeout"
  PATH=$work/bin:$PATH
fi

environment() {
  uname -srm
  command -v sw_vers >/dev/null && sw_vers
  sysctl -n machdep.cpu.brand_string hw.ncpu hw.memsize kern.num_taskthreads 2>/dev/null
  echo "page size: $(getconf PAGESIZE)"
  echo "ulimit -n: $(ulimit -n)  -s: $(ulimit -s)  -u: $(ulimit -u)  -v: $(ulimit -v)"
  for t in cc clang gcc go z3 make brew timeout gtimeout openssl; do
    printf '%s: ' "$t"
    p=$(command -v "$t") || { echo "not found"; continue; }
    case $t in
    go) echo "$p: $(go version)" ;;
    openssl) echo "$p: $(openssl version)" ;;
    timeout) echo "$p" ;;
    *) echo "$p: $("$t" --version 2>&1 | head -1)" ;;
    esac
  done
  command -v brew >/dev/null && echo "brew openssl@3: $(brew --prefix openssl@3 2>&1)"
  return 0
}
: >"$summary"
say "tygin macOS report: $(date -u '+%Y-%m-%d %H:%M UTC'), commit $(git rev-parse --short HEAD)"
step environment environment

for t in go z3 cc; do
  command -v "$t" >/dev/null || { say "missing: $t (install it and run again)"; exit 1; }
done

step build go build -o "$work/bin/tygin" ./cmd/tygin || exit 1
export TYGIN_BIN=$work/bin/tygin
step vet go vet ./...

# ---- C probes: one question each, built as the generated C is. ----
probes() {
  for src in tests/macos/probes/*.c; do
    probe=$(basename "$src" .c)
    for variant in plain xopen; do
      defs=""
      [ $variant = xopen ] && defs="-D_XOPEN_SOURCE=700 -D_DARWIN_C_SOURCE"
      # Linux needs _GNU_SOURCE for what the runtime gets from gnu11 there.
      echo "--- $probe ($variant)"
      if ${CC:-cc} -std=gnu11 -O2 -pthread $defs "$src" -o "$work/probe" 2>&1; then
        timeout 60 "$work/probe" 2>&1; echo "exit $?"
      else
        echo "does not compile"
      fi
    done
  done
}
step probes probes

# Is OpenSSL found without help, and with Homebrew's paths?
tls_link() {
  printf '#include <openssl/ssl.h>\nint main(void) { return SSL_CTX_new(TLS_method()) == 0; }\n' >"$work/tls.c"
  if ${CC:-cc} "$work/tls.c" -o "$work/tls" -lssl -lcrypto; then echo "OpenSSL: found with no extra flags"; return 0; fi
  echo "OpenSSL: not found with no extra flags"
  return 1
}
if ! step openssl tls_link && command -v brew >/dev/null && ssl=$(brew --prefix openssl@3 2>/dev/null) && [ -d "$ssl/include" ]; then
  # For the later steps.
  export CPATH="$ssl/include${CPATH:+:$CPATH}" LIBRARY_PATH="$ssl/lib${LIBRARY_PATH:+:$LIBRARY_PATH}"
  step openssl-brew tls_link
fi

# ---- Does the generated C of every program compile? ----
# Each program is verified once, several at a time (that is the slow part),
# but few enough that the solver does not run into its time limit.
cpus=$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)
jobs=$((cpus / 4))
[ $jobs -ge 2 ] || jobs=2
mkdir "$work/c"
emit_all() {
  ls examples/*.tgn apps/*.tgn tests/stress/*.tgn tests/stdin/*.tgn |
    xargs -P "$jobs" -n 1 sh -c '
      f=$2; o=$1/$(echo "$f" | tr / _)
      flags=$(sed -n "1,2s|^// flags: ||p" "$f")
      "$TYGIN_BIN" emit-c "$f" --no-color $flags >"$o.c" 2>"$o.err" ||
        { echo "does not verify: $f"; cat "$o.err"; rm "$o.c"; exit 1; }
    ' emit "$work/c"
}
step emit-c emit_all
compile_all() {
  ok=0; bad=0
  : >"$work/errors"
  for c in "$work"/c/*.c; do
    if ${CC:-cc} -std=gnu11 -pthread -fsyntax-only "$@" "$c" >"$work/err" 2>&1; then
      ok=$((ok+1))
    else
      bad=$((bad+1))
      echo "does not compile: $(basename "$c" .c)"
      grep -E 'error:' "$work/err" | sed "s|^.*error:|error:|" >>"$work/errors"
    fi
  done
  echo "$ok compile, $bad do not"
  echo "--- distinct errors (count, message)"
  sort "$work/errors" | uniq -c | sort -rn
  [ $bad -eq 0 ]
}
fix=""
if ! step cc-as-is compile_all; then
  fix="-D_XOPEN_SOURCE=700 -D_DARWIN_C_SOURCE"
  step cc-xopen compile_all $fix
  # Run everything below with these defines, to see what fails behind the
  # compile errors.
  printf '#!/bin/sh\nexec %s %s "$@"\n' "${CC:-cc}" "$fix" >"$work/bin/cc-fix"
  chmod +x "$work/bin/cc-fix"
  export CC="$work/bin/cc-fix"
  say "note: the steps below add $fix"
else
  export CC="${CC:-cc}"
fi

if [ $quick -eq 0 ]; then
  # The main suite, with a time limit on every run of the compiler, so
  # that one hanging program does not hang the report.
  printf '#!/bin/sh\nexec timeout 180 "%s" "$@"\n' "$work/bin/tygin" >"$work/bin/tygin-limited"
  chmod +x "$work/bin/tygin-limited"
  # With enough cores go test and the suite run side by side; the stress
  # tests, which depend on timing, always run alone.
  gotest=""
  step go-test go test -timeout 20m ./... &
  if [ $cpus -ge 8 ]; then gotest=$!; else wait $!; fi
  step suite env TYGIN_BIN="$work/bin/tygin-limited" tests/run.sh
  [ -z "$gotest" ] || wait "$gotest"
  say "  $(tail -1 "$report/suite.log")"
  step stress tests/stress/run.sh "${STRESS_RUNS:-1}"
  say "  $(tail -1 "$report/stress.log")"
fi

echo
echo "report: tests/macos/report/"
if [ $push -eq 1 ]; then
  branch=$(git branch --show-current)
  if [ "$branch" = master ] || [ -z "$branch" ]; then
    echo "not pushing from '${branch:-a detached HEAD}': switch to the macos branch" >&2; exit 1
  fi
  git add tests/macos/report &&
    git commit -q -m "macOS test report" -- tests/macos/report &&
    git push -u origin "$branch" || exit 1
else
  echo "to send it back: git add tests/macos/report && git commit -m 'macOS test report' && git push"
fi
