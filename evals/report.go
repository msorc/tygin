package main

import (
	"cmp"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"maps"
	"math"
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

// outcome is one line about a run. Of a held-out task it says which parts
// failed, and not how.
func (r *record) outcome() string {
	if r.Grades == nil {
		return "session " + r.Status + ": " + r.Error
	}
	s := "pass"
	if !r.Grades.pass() {
		s = "fail"
		for _, p := range slices.Sorted(maps.Keys(r.Grades.Failed)) {
			if r.HeldOut {
				s += fmt.Sprintf(" [%s]", p)
			} else {
				s += fmt.Sprintf(" [%s: %s]", p, r.Grades.Failed[p])
			}
		}
	}
	s += fmt.Sprintf(", %d checks, $%.3f, %.0fs", r.Checks, r.CostUSD, r.WallSeconds)
	if n := len(r.Denied); n > 0 {
		s += fmt.Sprintf(", %d tool calls denied", n)
	}
	return s
}

// A measure is one number about a graded run.
type measure struct {
	name   string
	of     func(*record) float64
	format string
	rate   bool // 0 or 1, shown as a count of the runs
	better int  // the sign of an improvement
}

var measures = []measure{
	{"pass", func(r *record) float64 { return oneIf(r.Grades.pass()) }, "", true, 1},
	{"first ok", func(r *record) float64 { return oneIf(r.firstOK()) }, "", true, 1},
	{"checks", func(r *record) float64 { return float64(r.Checks) }, "%.0f", false, -1},
	{"output", func(r *record) float64 { return float64(r.Tokens.Output) }, "%.0f", false, -1},
	{"cost", func(r *record) float64 { return r.CostUSD }, "$%.3f", false, -1},
	{"seconds", func(r *record) float64 { return r.WallSeconds }, "%.0f", false, -1},
}

func oneIf(b bool) float64 {
	if b {
		return 1
	}
	return 0
}

// firstOK tells whether the first use of the compiler gave no error. A
// record without the field has it if no use gave one ('rescan' is exact).
func (r *record) firstOK() bool {
	if r.FirstOK != nil {
		return *r.FirstOK
	}
	return r.Checks > 0 && len(r.CheckErrors) == 0
}

// runs are the records of a task, or of several.
type runs []*record

// values gives a measure of the graded runs, in increasing order. Sessions
// that failed have nothing to measure.
func (rs runs) values(m measure) []float64 {
	var v []float64
	for _, r := range rs {
		if r.Grades != nil {
			v = append(v, m.of(r))
		}
	}
	slices.Sort(v)
	return v
}

// cell shows a measure: the median, or for a rate the runs that have it.
func (rs runs) cell(m measure) string {
	v := rs.values(m)
	switch {
	case len(v) == 0:
		return "-"
	case m.rate:
		return fmt.Sprintf("%.0f/%d", sum(v), len(v))
	}
	return fmt.Sprintf(m.format, median(v))
}

// lost counts the sessions that failed.
func (rs runs) lost() int { return len(rs) - len(rs.values(measures[0])) }

// failures counts the failed parts.
func (rs runs) failures() string {
	n := map[string]int{}
	for _, r := range rs {
		if r.Grades != nil {
			for p := range r.Grades.Failed {
				n[p]++
			}
			if r.Grades.Slow {
				n["(slow proof)"]++
			}
		}
	}
	var out []string
	for _, p := range slices.Sorted(maps.Keys(n)) {
		out = append(out, fmt.Sprintf("%s %d", p, n[p]))
	}
	if l := rs.lost(); l > 0 {
		out = append(out, fmt.Sprintf("%d lost", l))
	}
	return strings.Join(out, ", ")
}

func sum(v []float64) float64 {
	s := 0.0
	for _, x := range v {
		s += x
	}
	return s
}

// median of sorted values; NaN if there are none.
func median(v []float64) float64 {
	if len(v) == 0 {
		return math.NaN()
	}
	return (v[(len(v)-1)/2] + v[len(v)/2]) / 2
}

// results is a results directory by task.
type results struct {
	from  string // the language, models and commits in it
	lang  string
	tasks map[string]runs
}

func readResults(dir string) (*results, error) {
	files, err := filepath.Glob(filepath.Join(dir, "*.json"))
	if err != nil {
		return nil, err
	}
	if len(files) == 0 {
		return nil, fmt.Errorf("no results in %s", dir)
	}
	res := &results{tasks: map[string]runs{}}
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
		if r.Tier == "" {
			r.Tier = "easy"
		}
		res.tasks[r.Task] = append(res.tasks[r.Task], r)
		if r.Model != "" {
			from = append(from, fmt.Sprintf("%s by %s, tygin %s", r.Lang, r.Model, r.Commit))
		}
	}
	slices.Sort(from)
	res.from = strings.Join(slices.Compact(from), "; ")
	return res, nil
}

// A part of the suite has a total of its own.
type part struct {
	tier    string
	heldOut bool
}

var parts = []part{{"easy", false}, {"easy", true}, {"hard", false}, {"hard", true}}

func (p part) String() string {
	if p.heldOut {
		return p.tier + ", held-out"
	}
	return p.tier
}

func (p part) has(rs runs) bool { return rs[0].Tier == p.tier && rs[0].HeldOut == p.heldOut }

// names gives the tasks of a part that are in any of the results.
func (p part) names(results ...*results) []string {
	var names []string
	for _, res := range results {
		for name, rs := range res.tasks {
			if p.has(rs) {
				names = append(names, name)
			}
		}
	}
	slices.Sort(names)
	return slices.Compact(names)
}

// all gives the runs of a part.
func (r *results) all(p part) runs {
	var all runs
	for _, name := range p.names(r) {
		all = append(all, r.tasks[name]...)
	}
	return all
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

// report prints a line for each task and a total for each part of the
// suite. Of the held-out tasks it shows the total only.
func report(w io.Writer, dir string) error {
	res, err := readResults(dir)
	if err != nil {
		return err
	}
	fmt.Fprintf(w, "%s\n", res.from)
	for _, p := range parts {
		names := p.names(res)
		if len(names) == 0 {
			continue
		}
		fmt.Fprintln(w)
		tw := tabwriter.NewWriter(w, 0, 0, 2, ' ', 0)
		fmt.Fprint(tw, p)
		for _, m := range measures {
			fmt.Fprint(tw, "\t"+m.name)
		}
		fmt.Fprintln(tw, "\truntime\tfailed parts")
		line := func(name string, rs runs) {
			fmt.Fprint(tw, name)
			for _, m := range measures {
				fmt.Fprint(tw, "\t"+rs.cell(m))
			}
			runtime := 0
			for _, r := range rs {
				if r.Grades != nil {
					runtime += r.Grades.Runtime
				}
			}
			fmt.Fprintf(tw, "\t%d\t%s\n", runtime, rs.failures())
		}
		if !p.heldOut {
			for _, name := range names {
				line(name, res.tasks[name])
			}
		}
		line(fmt.Sprintf("all %d", len(names)), res.all(p))
		if err := tw.Flush(); err != nil {
			return err
		}
	}
	reportUses(w, res)
	return reportErrors(w, res)
}

// reportUses says in how many graded runs the files had a derive Json item
// or a triple-quoted string: whether those features are used at all. The
// held-out tasks are left out, like everywhere else.
func reportUses(w io.Writer, res *results) {
	if res.lang != "tygin" {
		return
	}
	graded, derives, multiline := 0, 0, 0
	for _, p := range parts {
		if p.heldOut {
			continue
		}
		for _, r := range res.all(p) {
			if r.Grades == nil {
				continue
			}
			graded++
			if r.Grades.Derives > 0 {
				derives++
			}
			if r.Grades.Multiline > 0 {
				multiline++
			}
		}
	}
	if graded > 0 {
		fmt.Fprintf(w, "\nUse of features, in %d graded runs: derive Json in %d, \"\"\" strings in %d\n", graded, derives, multiline)
	}
}

// reportErrors prints how often each cause of a failed check was seen, and
// the messages that were the first of a session most often.
func reportErrors(w io.Writer, res *results) error {
	count := map[string]map[part]int{}
	total := map[part]int{}
	first := map[string]int{}
	tasks := map[string]map[string]bool{}
	sessions, failed := 0, 0
	var shown []part
	for _, p := range parts {
		if len(p.names(res)) > 0 {
			shown = append(shown, p)
		}
		for _, r := range res.all(p) {
			for _, e := range r.CheckErrors {
				c := causeOf(e)
				if count[c] == nil {
					count[c] = map[part]int{}
				}
				count[c][p]++
				total[p]++
			}
			if p.heldOut {
				continue
			}
			sessions++
			if len(r.CheckErrors) > 0 {
				failed++
				e := unnamed(r.CheckErrors[0])
				first[e]++
				if tasks[e] == nil {
					tasks[e] = map[string]bool{}
				}
				tasks[e][r.Task] = true
			}
		}
	}
	if res.lang != "tygin" || len(count) == 0 {
		return nil
	}
	fmt.Fprintln(w, "\nCompiler errors (the first of each failed check) by cause:")
	tw := tabwriter.NewWriter(w, 0, 0, 2, ' ', tabwriter.AlignRight)
	for _, p := range shown {
		fmt.Fprintf(tw, "%s\t", p)
	}
	fmt.Fprintln(tw, "")
	for _, c := range append(slices.Collect(causeNames), "total") {
		for _, p := range shown {
			n := count[c][p]
			if c == "total" {
				n = total[p]
			}
			fmt.Fprintf(tw, "%d\t", n)
		}
		fmt.Fprintln(tw, "  "+c)
	}
	if err := tw.Flush(); err != nil {
		return err
	}
	fmt.Fprintf(w, "\nThe first error of a session, without names (%d of %d sessions had one; held-out tasks left out):\n", failed, sessions)
	msgs := slices.SortedFunc(maps.Keys(first), func(a, b string) int {
		return cmp.Or(first[b]-first[a], strings.Compare(a, b))
	})
	for _, m := range msgs[:min(len(msgs), 12)] {
		fmt.Fprintf(w, "%4d  %s  (%s)\n", first[m], m, strings.Join(slices.Sorted(maps.Keys(tasks[m])), ", "))
	}
	if n := len(msgs) - 12; n > 0 {
		fmt.Fprintf(w, "      and %d other messages\n", n)
	}
	return nil
}

// change shows a measure of one task in two results as "A->B", with the
// difference, and whether it is beyond the spread of the runs: every run of
// the one is then above every run of the other. With fewer than 3 runs on a
// side there is no spread to compare with. The sign of beyond is that of an
// improvement.
func change(m measure, a, b runs) (cell string, beyond int) {
	x, y := a.values(m), b.values(m)
	if len(x) == 0 || len(y) == 0 {
		return a.cell(m) + "->" + b.cell(m), 0
	}
	cell = a.cell(m) + "->" + b.cell(m)
	if !m.rate {
		cell += percent(median(y) / median(x))
	}
	if len(x) >= 3 && len(y) >= 3 {
		switch {
		case y[0] > x[len(x)-1]:
			beyond = m.better
		case y[len(y)-1] < x[0]:
			beyond = -m.better
		}
	}
	return cell + star(beyond), beyond
}

func star(beyond int) string {
	switch {
	case beyond > 0:
		return " +"
	case beyond < 0:
		return " !"
	}
	return ""
}

// percent shows a ratio as a change, or nothing if there is none.
func percent(ratio float64) string {
	if math.IsNaN(ratio) || math.IsInf(ratio, 0) {
		return ""
	}
	return fmt.Sprintf(" %+.0f%%", 100*(ratio-1))
}

// totalChange compares a measure over the tasks that both results have,
// pairing each task with itself: the tasks differ far more from each other
// than a change does. For a rate it takes the mean difference, and otherwise
// the mean ratio of the medians. The change is beyond the spread if it is
// more than twice its standard error over the tasks.
func totalChange(m measure, names []string, a, b *results) string {
	var d []float64
	var allA, allB runs
	for _, name := range names {
		x, y := a.tasks[name].values(m), b.tasks[name].values(m)
		if len(x) == 0 || len(y) == 0 {
			continue
		}
		allA, allB = append(allA, a.tasks[name]...), append(allB, b.tasks[name]...)
		switch {
		case m.rate:
			d = append(d, sum(y)/float64(len(y))-sum(x)/float64(len(x)))
		case median(x) > 0 && median(y) > 0:
			d = append(d, math.Log(median(y)/median(x)))
		}
	}
	if len(d) == 0 {
		return "-"
	}
	mean := sum(d) / float64(len(d))
	beyond := 0
	if len(d) >= 3 {
		dev := 0.0
		for _, x := range d {
			dev += (x - mean) * (x - mean)
		}
		if err := math.Sqrt(dev / float64(len(d)-1) / float64(len(d))); math.Abs(mean) > 2*err {
			beyond = m.better
			if mean < 0 {
				beyond = -beyond
			}
		}
	}
	if m.rate {
		return allA.cell(m) + "->" + allB.cell(m) + star(beyond)
	}
	return strings.TrimSpace(percent(math.Exp(mean))) + star(beyond)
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
	fmt.Fprintf(w, "A: %s\nB: %s\n", a.from, b.from)
	for _, p := range parts {
		names := p.names(a, b)
		if len(names) == 0 {
			continue
		}
		fmt.Fprintln(w)
		tw := tabwriter.NewWriter(w, 0, 0, 2, ' ', 0)
		fmt.Fprint(tw, p)
		for _, m := range measures {
			fmt.Fprint(tw, "\t"+m.name)
		}
		fmt.Fprintln(tw)
		compared, better, worse := 0, 0, 0
		for _, name := range names {
			line := name
			for _, m := range measures {
				cell, beyond := change(m, a.tasks[name], b.tasks[name])
				line += "\t" + cell
				switch {
				case beyond > 0:
					better++
				case beyond < 0:
					worse++
				}
				if min(len(a.tasks[name].values(m)), len(b.tasks[name].values(m))) >= 3 && !m.rate {
					compared++
				}
			}
			if !p.heldOut {
				fmt.Fprintln(tw, line)
			}
		}
		fmt.Fprintf(tw, "all %d", len(names))
		for _, m := range measures {
			fmt.Fprint(tw, "\t"+totalChange(m, names, a, b))
		}
		fmt.Fprintln(tw)
		if err := tw.Flush(); err != nil {
			return err
		}
		if !p.heldOut && compared > 0 {
			fmt.Fprintf(w, "beyond the spread: %d better (+), %d worse (!); with 3 runs a side, chance alone marks about %d of the %d medians\n", better, worse, (compared+5)/10, compared)
		}
	}
	fmt.Fprintln(w, "\nMedians over the graded runs. + better, ! worse: every run of one side is beyond every run of the other,")
	fmt.Fprintln(w, "or for a total, the mean change over the tasks is more than twice its standard error. No mark: noise, for all we know.")
	return nil
}
