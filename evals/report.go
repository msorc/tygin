package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"text/tabwriter"
)

func readRecord(file string) (*record, error) {
	b, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	r := &record{}
	if err := json.Unmarshal(b, r); err != nil {
		return nil, fmt.Errorf("%s: %w", file, err)
	}
	return r, nil
}

// outcome is one line about a run.
func (r *record) outcome() string {
	if r.Grades == nil {
		return "session " + r.Status + ": " + r.Error
	}
	s := "pass"
	if !r.Grades.pass() {
		s = "fail"
		for _, p := range slices.Sorted(maps.Keys(r.Grades.Failed)) {
			s += fmt.Sprintf(" [%s: %s]", p, r.Grades.Failed[p])
		}
	}
	s += fmt.Sprintf(", %d checks, $%.3f, %.0fs", r.Checks, r.CostUSD, r.WallSeconds)
	if n := len(r.Denied); n > 0 {
		s += fmt.Sprintf(", %d tool calls denied", n)
	}
	return s
}

// summary adds up the runs of a task, or of several.
type summary struct {
	heldOut                 bool
	runs, passed, lost      int // lost: the session failed, so there is nothing to grade
	failed                  map[string]int
	checks, runtime, output int
	cost, seconds           float64
}

func (s *summary) add(r *record) {
	s.heldOut = r.HeldOut
	s.cost += r.CostUSD
	if r.Grades == nil {
		s.lost++
		return
	}
	s.runs++
	if r.Grades.pass() {
		s.passed++
	}
	if s.failed == nil {
		s.failed = map[string]int{}
	}
	for p := range r.Grades.Failed {
		s.failed[p]++
	}
	s.checks += r.Checks
	s.runtime += r.Grades.Runtime
	s.output += r.Tokens.Output
	s.seconds += r.WallSeconds
}

// mean divides a total by the graded runs.
func (s *summary) mean(total float64) float64 { return total / float64(max(1, s.runs)) }

func (s *summary) score() string {
	if s == nil {
		return "-"
	}
	t := fmt.Sprintf("%d/%d", s.passed, s.runs)
	if s.lost > 0 {
		t += fmt.Sprintf(" (%d lost)", s.lost)
	}
	return t
}

func (s *summary) failures() string {
	var out []string
	for _, p := range slices.Sorted(maps.Keys(s.failed)) {
		out = append(out, fmt.Sprintf("%s %d", p, s.failed[p]))
	}
	return strings.Join(out, ", ")
}

// results is a results directory by task.
type results struct {
	from  string // the language, models and commits in it
	lang  string
	tasks map[string]*summary
}

func readResults(dir string) (*results, error) {
	files, err := filepath.Glob(filepath.Join(dir, "*.json"))
	if err != nil {
		return nil, err
	}
	if len(files) == 0 {
		return nil, fmt.Errorf("no results in %s", dir)
	}
	res := &results{tasks: map[string]*summary{}}
	var from []string
	for _, f := range files {
		r, err := readRecord(f)
		if err != nil {
			return nil, err
		}
		if res.lang != "" && res.lang != r.Lang {
			return nil, fmt.Errorf("%s has runs in Tygin and in Go: use a directory for each", dir)
		}
		res.lang = r.Lang
		if res.tasks[r.Task] == nil {
			res.tasks[r.Task] = &summary{}
		}
		res.tasks[r.Task].add(r)
		if r.Model != "" {
			from = append(from, fmt.Sprintf("%s by %s, tygin %s", r.Lang, r.Model, r.Commit))
		}
	}
	slices.Sort(from)
	res.from = strings.Join(slices.Compact(from), "; ")
	return res, nil
}

// total adds up the tasks of one part of the suite.
func (r *results) total(heldOut bool) *summary {
	t := &summary{failed: map[string]int{}}
	for _, s := range r.tasks {
		if s.heldOut != heldOut {
			continue
		}
		t.runs, t.passed, t.lost = t.runs+s.runs, t.passed+s.passed, t.lost+s.lost
		t.checks, t.runtime, t.output = t.checks+s.checks, t.runtime+s.runtime, t.output+s.output
		t.cost, t.seconds = t.cost+s.cost, t.seconds+s.seconds
		for p, n := range s.failed {
			t.failed[p] += n
		}
	}
	return t
}

func reportCommand(args []string) error {
	switch len(args) {
	case 1:
		return report(os.Stdout, args[0])
	case 2:
		return compare(os.Stdout, args[0], args[1])
	}
	return errors.New("usage: run.sh report DIR [DIR2]")
}

// report prints one line per task. Checks, runtime checks, output tokens
// and seconds are means over the graded runs; cost is the sum of all runs.
func report(w io.Writer, dir string) error {
	res, err := readResults(dir)
	if err != nil {
		return err
	}
	fmt.Fprintf(w, "%s\n\n", res.from)
	tw := tabwriter.NewWriter(w, 0, 0, 2, ' ', 0)
	fmt.Fprintln(tw, "task\tpass\tchecks\truntime\toutput\tseconds\tcost\tfailed parts")
	line := func(name string, s *summary) {
		fmt.Fprintf(tw, "%s\t%s\t%.1f\t%.1f\t%.0f\t%.0f\t$%.3f\t%s\n", name, s.score(), s.mean(float64(s.checks)),
			s.mean(float64(s.runtime)), s.mean(float64(s.output)), s.mean(s.seconds), s.cost, s.failures())
	}
	for _, name := range slices.Sorted(maps.Keys(res.tasks)) {
		line(name+mark(res.tasks[name].heldOut), res.tasks[name])
	}
	line("all but held-out", res.total(false))
	line("held-out (*)", res.total(true))
	return tw.Flush()
}

func mark(heldOut bool) string {
	if heldOut {
		return " *"
	}
	return ""
}

// compare prints two result directories task by task.
func compare(w io.Writer, dirA, dirB string) error {
	a, err := readResults(dirA)
	if err != nil {
		return err
	}
	b, err := readResults(dirB)
	if err != nil {
		return err
	}
	fmt.Fprintf(w, "A: %s\nB: %s\n\n", a.from, b.from)
	tw := tabwriter.NewWriter(w, 0, 0, 2, ' ', 0)
	fmt.Fprintln(tw, "task\tpass A\tpass B\t\tchecks A\tchecks B\toutput A\toutput B")
	line := func(name string, x, y *summary) {
		change := ""
		if x != nil && y != nil {
			switch d := y.mean(float64(y.passed)) - x.mean(float64(x.passed)); {
			case x.runs == 0 || y.runs == 0:
			case d > 0:
				change = "better"
			case d < 0:
				change = "worse"
			}
		}
		num := func(s *summary, total func(*summary) int) string {
			if s == nil || s.runs == 0 {
				return "-"
			}
			return fmt.Sprintf("%.1f", s.mean(float64(total(s))))
		}
		checks := func(s *summary) int { return s.checks }
		output := func(s *summary) int { return s.output }
		fmt.Fprintf(tw, "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n", name, x.score(), y.score(), change,
			num(x, checks), num(y, checks), num(x, output), num(y, output))
	}
	all := maps.Clone(a.tasks)
	maps.Copy(all, b.tasks)
	for _, name := range slices.Sorted(maps.Keys(all)) {
		line(name+mark(all[name].heldOut), a.tasks[name], b.tasks[name])
	}
	line("all but held-out", a.total(false), b.total(false))
	line("held-out (*)", a.total(true), b.total(true))
	fmt.Fprintln(tw)
	return tw.Flush()
}
