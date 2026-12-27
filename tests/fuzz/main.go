// Command fuzz looks for holes in the checker: it generates random
// programs, runs each under the address and undefined-behaviour
// sanitizers, and asks the checker to prove that the states the run went
// through are impossible. A proof, a sanitizer report or C that does not
// compile is a bug; the program is shrunk and saved.
//
//	go run ./tests/fuzz -n 500 -j 8 -time 10m
//	go run ./tests/fuzz -seed 1234 -n 1 -v     # one program again
//
// See docs/internals.md, "The fuzzer".
package main

import (
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"time"
)

type options struct {
	seed, n int64
	jobs    int
	time    time.Duration // for the whole run, 0: no limit
	each    time.Duration // for one step of one program
	shrink  time.Duration // for one failure
	out     string        // where failures go
	tygin   string        // the compiler, "": built from this source
	first   bool          // stop at the first failure
	verbose bool
	keep    bool // save every program that is not ok
}

func main() {
	var o options
	flag.Int64Var(&o.seed, "seed", 1, "seed of the first program; the others follow it")
	flag.Int64Var(&o.n, "n", 200, "number of programs")
	flag.IntVar(&o.jobs, "j", 4, "programs at a time (each uses up to 2 cores)")
	flag.DurationVar(&o.time, "time", 0, "start no program after this long (0: no limit)")
	flag.DurationVar(&o.each, "each", 2*time.Minute, "limit for one check, build or run")
	flag.DurationVar(&o.shrink, "shrink", 3*time.Minute, "time to make one failing program smaller (0: keep it)")
	flag.StringVar(&o.out, "o", "fuzz-failures", "directory for the failing programs")
	flag.StringVar(&o.tygin, "tygin", "", "the compiler to test (default: built from this source)")
	flag.BoolVar(&o.first, "first", false, "stop at the first failure")
	flag.BoolVar(&o.verbose, "v", false, "print every program's outcome")
	flag.BoolVar(&o.keep, "keep", false, "save rejected programs too")
	flag.Parse()
	s, err := run(o, os.Stdout)
	if err != nil {
		fmt.Fprintln(os.Stderr, "fuzz:", err)
		os.Exit(2)
	}
	if s.failures > 0 {
		os.Exit(1)
	}
}

// summary counts the outcomes of a run.
type summary struct {
	classes  map[string]int
	failures int
	claims   int
	rejects  map[string]int // by message
}

func run(o options, w io.Writer) (*summary, error) {
	dir, err := os.MkdirTemp("", "tygin-fuzz")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(dir)
	if o.tygin == "" {
		o.tygin = filepath.Join(dir, "tygin")
		if out, err := exec.Command("go", "build", "-o", o.tygin, "github.com/msorc/tygin/cmd/tygin").CombinedOutput(); err != nil {
			return nil, fmt.Errorf("building tygin: %v\n%s", err, out)
		}
	}
	if o.tygin, err = filepath.Abs(o.tygin); err != nil {
		return nil, err
	}
	t := &tester{tygin: o.tygin, dir: dir, limit: o.each}
	start := time.Now()
	sum := &summary{classes: map[string]int{}, rejects: map[string]int{}}
	var mu sync.Mutex
	next, stop := o.seed, false
	take := func() (int64, bool) {
		mu.Lock()
		defer mu.Unlock()
		if stop || next >= o.seed+o.n || o.time > 0 && time.Since(start) > o.time {
			return 0, false
		}
		next++
		return next - 1, true
	}
	var wg sync.WaitGroup
	for range max(1, o.jobs) {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for seed, ok := take(); ok; seed, ok = take() {
				name := fmt.Sprintf("seed%d", seed)
				p := generate(seed)
				res := t.test(p, name)
				mu.Lock()
				sum.classes[res.class]++
				sum.claims += res.made
				if res.class == rejected {
					msg, _, _ := strings.Cut(res.detail, " | ")
					sum.rejects[msg]++
				}
				if failed(res.class) {
					sum.failures++
					stop = stop || o.first
				}
				if o.verbose || failed(res.class) {
					fmt.Fprintf(w, "seed %d (%s) after %s: %s %s\n", seed, p.mode, time.Since(start).Round(time.Second), res.class, res.detail)
				}
				mu.Unlock()
				if failed(res.class) || o.keep && res.class != fine {
					if failed(res.class) && o.shrink > 0 {
						p, res = t.shrink(p, name, res, time.Now().Add(o.shrink))
					}
					file, err := save(o.out, p, res)
					mu.Lock()
					fmt.Fprintf(w, "  %s: %s\n", file, res.detail)
					if err != nil {
						fmt.Fprintln(w, " ", err)
					}
					mu.Unlock()
				}
			}
		}()
	}
	wg.Wait()
	sum.print(w, time.Since(start))
	return sum, nil
}

// save writes a failing program: with the false facts it proves, or as it
// was run.
func save(dir string, p *program, res outcome) (string, error) {
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return "", err
	}
	src, _ := p.source(res.claims)
	head := fmt.Sprintf("// Seed %d, %s: %s\n", p.seed, res.class, strings.ReplaceAll(res.detail, "\n", " "))
	if res.class == falseFact {
		run, _ := p.source(nil)
		printed := filepath.Join(dir, fmt.Sprintf("seed%d_run.tgn", p.seed))
		if err := os.WriteFile(printed, []byte(run), 0o644); err != nil {
			return "", err
		}
		head += "// Every 'assert' below is false in a run of " + filepath.Base(printed) + ", which prints the states.\n"
	}
	file := filepath.Join(dir, fmt.Sprintf("seed%d.tgn", p.seed))
	return file, os.WriteFile(file, []byte(head+src), 0o644)
}

func (s *summary) print(w io.Writer, took time.Duration) {
	total := 0
	var parts []string
	for _, c := range []string{fine, rejected, timedOut, falseFact, falseTest, differs, memory, badC, crashed} {
		total += s.classes[c]
		if s.classes[c] > 0 {
			parts = append(parts, fmt.Sprintf("%d %s", s.classes[c], c))
		}
	}
	fmt.Fprintf(w, "%d programs in %s: %s; %d observed states\n", total, took.Round(time.Second), strings.Join(parts, ", "), s.claims)
	msgs := make([]string, 0, len(s.rejects))
	for m := range s.rejects {
		msgs = append(msgs, m)
	}
	sort.Slice(msgs, func(i, j int) bool {
		return s.rejects[msgs[i]] > s.rejects[msgs[j]] || s.rejects[msgs[i]] == s.rejects[msgs[j]] && msgs[i] < msgs[j]
	})
	for _, m := range msgs {
		fmt.Fprintf(w, "  rejected %d: %s\n", s.rejects[m], m)
	}
}
