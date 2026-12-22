package main

import (
	"fmt"
	"io"
	"runtime/debug"
	"sort"
	"strings"
	"sync"
	"time"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
)

// TestedSolver is the solver version the repository's programs are
// checked with (examples, apps, std, docs), with 'tygin check
// -stability' finding no brittle proof in them. Another version may
// answer differently: see docs/tooling.md, "Proof stability".
const TestedSolver = "Z3 version 4.16.0"

// Slow obligations: at least slowAbs in some run, or at least slowMin
// and slowRatio times the fastest run.
const (
	slowAbs   = time.Second
	slowMin   = 200 * time.Millisecond
	slowRatio = 5
)

// version is stamped by the release build (-ldflags "-X main.version=...").
var version string

// tyginVersion names this build: the release that the build stamped, else
// the version that the go command recorded, else "devel".
func tyginVersion() string {
	if version != "" {
		return version
	}
	bi, ok := debug.ReadBuildInfo()
	if !ok {
		return "devel"
	}
	return buildVersion(bi)
}

// buildVersion is the module's version. In a checkout the go command takes it
// from git: the tag of the commit (v0.1.1), or after a tag a version with the
// time and the commit (v0.1.2-0.20261223080000-42b3dffb3169); "+dirty" says
// that there were changed or untracked files.
func buildVersion(bi *debug.BuildInfo) string {
	if v := bi.Main.Version; v != "" && v != "(devel)" {
		return v
	}
	for _, s := range bi.Settings {
		if s.Key == "vcs.revision" && len(s.Value) >= 12 {
			return "devel " + s.Value[:12]
		}
	}
	return "devel"
}

// runVersion prints tygin's version and its solver's ('tygin version').
func runVersion(w io.Writer) int {
	fmt.Fprintf(w, "tygin %s\n", tyginVersion())
	solver, err := static.NewSolver()
	if err != nil {
		fmt.Fprintf(w, "solver: %v\n", err)
		return 1
	}
	defer solver.Close()
	fmt.Fprintf(w, "solver: %s (%s)\n", solverVersion(solver), solver.Path)
	fmt.Fprintf(w, "tested with: %s\n", TestedSolver)
	return 0
}

func solverVersion(s *static.Solver) string {
	if v := s.Version(); v != "" {
		return v
	}
	return "unknown version"
}

// stabEntry is one obligation across the runs: per seed, its worst
// answer and longest time (an obligation met several times in a run,
// as in each instance of a generic, keeps the worst).
type stabEntry struct {
	pos   diag.Pos
	msg   string
	goal  string
	seen  []bool
	res   []static.Result
	times []time.Duration
}

// worse orders answers: proved, refuted, gave up, ran out of time.
func worse(a, b static.Result) bool { return a > b }

// runStability checks file n times, run k with solver seed k (0: the
// plain configuration), without the disk cache, and reports the
// obligations whose answer varies (brittle: exit status 1) or whose time
// does (slow). The errors and warnings of run 0, the ones a plain
// 'tygin check' gives, are shown too, and an error is exit status 1.
func runStability(file string, n int, color bool, w, errw io.Writer) int {
	table := map[string]*stabEntry{}
	var mu sync.Mutex
	var root string
	failed := 0
	for k := 0; k < n; k++ {
		res, lerr := load.Load(file, load.Options{})
		if lerr != nil {
			fmt.Fprint(errw, res.Render(lerr, false))
			return 2
		}
		root = res.Root.Path
		solver, err := static.NewSolver()
		if err != nil {
			fmt.Fprintln(errw, "tygin:", err)
			return 2
		}
		solver.DisableDiskCache()
		solver.Seed = k
		if k == 0 {
			fmt.Fprintf(w, "solver: %s; %d runs (seed 0: plain; seed k: random seeds k, facts shuffled), no disk cache\n", solverVersion(solver), n)
		}
		count := 0
		check.Observe = func(o check.Obligation) {
			key := fmt.Sprintf("%s\x00%s\x00%s", o.Pos, o.Msg, o.Goal)
			mu.Lock()
			defer mu.Unlock()
			count++
			e := table[key]
			if e == nil {
				e = &stabEntry{pos: o.Pos, msg: o.Msg, goal: o.Goal, seen: make([]bool, n), res: make([]static.Result, n), times: make([]time.Duration, n)}
				table[key] = e
			}
			if !e.seen[k] || worse(o.Result, e.res[k]) {
				e.res[k] = o.Result
			}
			e.seen[k] = true
			e.times[k] = max(e.times[k], o.Time)
		}
		start := time.Now()
		errs, warns := check.CheckWarn(res.Prog, solver)
		check.Observe = nil
		solver.Close()
		fmt.Fprintf(w, "seed %d: %d obligations in %.2fs\n", k, count, time.Since(start).Seconds())
		if k == 0 {
			printWarnings(errw, res, warns, color)
			if !hasMain(res.Root) {
				errs = withoutMainError(errs) // audit.go
			}
			printErrors(errw, res, errs, color)
			failed = len(errs)
		}
	}
	keys := make([]string, 0, len(table))
	for k := range table {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool {
		a, b := table[keys[i]].pos, table[keys[j]].pos
		if a.File != b.File {
			return a.File < b.File
		}
		if a.Line != b.Line {
			return a.Line < b.Line
		}
		if a.Col != b.Col {
			return a.Col < b.Col
		}
		return keys[i] < keys[j]
	})
	brittle, slow := 0, 0
	var worst time.Duration
	for _, key := range keys {
		e := table[key]
		where := e.pos.String()
		if e.pos.File == "" {
			where = root + ":" + where
		}
		byRes := map[static.Result][]int{}
		var lo, hi time.Duration = -1, 0
		for k := 0; k < n; k++ {
			if !e.seen[k] {
				continue
			}
			byRes[e.res[k]] = append(byRes[e.res[k]], k)
			if lo < 0 || e.times[k] < lo {
				lo = e.times[k]
			}
			hi = max(hi, e.times[k])
		}
		worst = max(worst, hi)
		if len(byRes) > 1 {
			brittle++
			var parts []string
			for _, r := range []static.Result{static.Valid, static.Invalid, static.Unknown, static.Timeout} {
				if seeds := byRes[r]; len(seeds) > 0 {
					parts = append(parts, fmt.Sprintf("%s under seed %s", resultWord(r), seedList(seeds)))
				}
			}
			fmt.Fprintf(w, "%s: brittle: %s: %s\n    goal: %s\n", where, e.msg, strings.Join(parts, "; "), short(e.goal))
			continue
		}
		if hi >= slowAbs || (hi >= slowMin && hi >= slowRatio*max(lo, time.Millisecond)) {
			slow++
			fmt.Fprintf(w, "%s: slow: %s: %s to %s\n    goal: %s\n", where, e.msg, secs(lo), secs(hi), short(e.goal))
		}
	}
	fmt.Fprintf(w, "%d obligations: %d brittle, %d slow (longest %s)\n", len(keys), brittle, slow, secs(worst))
	if brittle > 0 || failed > 0 {
		return 1
	}
	return 0
}

func resultWord(r static.Result) string {
	switch r {
	case static.Valid:
		return "proved"
	case static.Invalid:
		return "refuted"
	case static.Unknown:
		return "gave up"
	case static.Canceled:
		return "canceled"
	}
	return "timed out"
}

func seedList(ks []int) string {
	s := make([]string, len(ks))
	for i, k := range ks {
		s[i] = fmt.Sprint(k)
	}
	return strings.Join(s, ",")
}

func secs(d time.Duration) string { return fmt.Sprintf("%.3fs", d.Seconds()) }

func short(s string) string {
	if len(s) > 160 {
		return s[:157] + "..."
	}
	return s
}
