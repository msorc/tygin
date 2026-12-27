package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"time"
)

// The outcomes of a program. Those of failed() are bugs.
const (
	fine      = "ok"
	rejected  = "rejected"           // the checker refuses it: the generator's fault or an imprecision
	timedOut  = "timeout"            // of the checker or the program
	falseFact = "false fact proved"  // the checker proves what a run refutes
	falseTest = "proved test failed" // the hardened build stops at a guard that was proved
	differs   = "hardened differs"   // from the plain build in what it prints
	memory    = "bad run"            // a sanitizer report, a crash, a wrong exit status
	badC      = "bad C"              // cc refuses the generated code
	crashed   = "checker crash"
)

func failed(class string) bool {
	return class == falseFact || class == falseTest || class == differs || class == memory || class == badC || class == crashed
}

// outcome is what became of one program.
type outcome struct {
	class  string
	detail string  // a line for the report
	claims []claim // the false facts proved
	made   int     // claims refuted by the checker, as they must be
}

// tester runs programs through a compiler.
type tester struct {
	tygin string // the compiler
	dir   string // scratch files
	limit time.Duration
}

type diagLine struct {
	Type     string `json:"type"`
	Line     int    `json:"line"`
	File     string `json:"file"`
	Severity string `json:"severity"`
	Message  string `json:"message"`
}

func (t *tester) command(limit time.Duration, env []string, name string, args ...string) (stdout, stderr string, code int, late bool) {
	ctx, cancel := context.WithTimeout(context.Background(), limit)
	defer cancel()
	cmd := exec.CommandContext(ctx, name, args...)
	cmd.WaitDelay = time.Second
	cmd.Env = append(append(os.Environ(), "TYGIN_CACHE="+filepath.Join(t.dir, "cache")), env...)
	var out, errs bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &errs
	err := cmd.Run()
	if ctx.Err() != nil {
		return out.String(), errs.String(), -1, true
	}
	var exit *exec.ExitError
	if errors.As(err, &exit) {
		code = exit.ExitCode()
	} else if err != nil {
		return "", err.Error(), -1, false
	}
	return out.String(), errs.String(), code, false
}

// check gives the errors of a file, or an outcome when there is no
// answer.
func (t *tester) check(file string) ([]diagLine, *outcome) {
	stdout, stderr, code, late := t.command(t.limit, nil, t.tygin, "check", "-j", "2", "-json", file)
	if late {
		return nil, &outcome{class: timedOut, detail: "tygin check"}
	}
	var errs []diagLine
	for _, l := range strings.Split(stdout, "\n") {
		var d diagLine
		if json.Unmarshal([]byte(l), &d) == nil && d.Type == "diagnostic" && d.Severity == "error" {
			errs = append(errs, d)
		}
	}
	if (code == 0) != (len(errs) == 0) || strings.Contains(stderr, "goroutine ") {
		return nil, &outcome{class: crashed, detail: firstLine(stderr)}
	}
	return errs, nil
}

func firstLine(s string) string {
	s, _, _ = strings.Cut(strings.TrimSpace(s), "\n")
	return s
}

// provedTestFailed tells whether a hardened program stopped at a guard
// that the checker had proved (provedNote in cgen/gradual.go).
func provedTestFailed(stderr string, code int) bool {
	return code == 4 && strings.Contains(stderr, "the checker had proved this")
}

// build compiles file under the sanitizers and runs it.
func (t *tester) build(file, bin string, flags ...string) (stdout, stderr string, code int, bad *outcome) {
	defer os.Remove(bin)
	args := append([]string{"build", file, "-o", bin, "--cflags", "-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined"}, flags...)
	_, stderr, code, late := t.command(t.limit, nil, t.tygin, args...)
	if late {
		return "", "", 0, &outcome{class: timedOut, detail: "tygin build"}
	}
	if code != 0 {
		return "", "", 0, &outcome{class: badC, detail: firstLine(stderr)}
	}
	leaks := "1"
	if runtime.GOOS == "darwin" {
		leaks = "0"
	}
	// ASan's own data of a worker thread that is just starting when the
	// program ends looks like a leak.
	supp := filepath.Join(t.dir, "lsan.supp")
	if err := os.WriteFile(supp, []byte("leak:pthread_getattr_np\n"), 0o644); err != nil {
		return "", "", 0, &outcome{class: crashed, detail: err.Error()}
	}
	stdout, stderr, code, late = t.command(t.limit, []string{
		"ASAN_OPTIONS=detect_leaks=" + leaks + ":fast_unwind_on_malloc=0",
		"LSAN_OPTIONS=print_suppressions=0:suppressions=" + supp,
	}, bin)
	if late {
		return "", "", 0, &outcome{class: timedOut, detail: "the program"}
	}
	return stdout, stderr, code, nil
}

// test runs p, hardened and plain, for its states and then has the checker refute, for
// every probe, that the states seen there are impossible. A proof of one
// is a hole: a fact from before a write, or a path taken for dead.
func (t *tester) test(p *program, name string) outcome {
	base := filepath.Join(t.dir, name)
	file := base + ".tgn"
	defer os.Remove(file)
	src, _ := p.source(nil)
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		return outcome{class: crashed, detail: err.Error()}
	}
	errs, bad := t.check(file)
	if bad != nil {
		return *bad
	}
	if len(errs) > 0 {
		return outcome{class: rejected, detail: errs[0].Message + " | " + lineOf(src, errs[0].Line)}
	}
	// The hardened build tests the guards that were proved, so it sees a
	// hole that the sanitizers may not: an index past a view, say, that
	// is still inside the array. The plain one is what users run.
	hardOut, stderr, code, bad := t.build(file, base+".hard", "--hardened")
	if bad != nil {
		return *bad
	}
	if provedTestFailed(stderr, code) {
		return outcome{class: falseTest, detail: report(stderr)}
	}
	hardCode := code
	stdout, stderr, code, bad := t.build(file, base+".bin")
	if bad != nil {
		return *bad
	}
	// A failed run-time check ends the program where it stands.
	stopped := p.checked && strings.Contains(stderr, "runtime check failed")
	if code != 0 && !stopped {
		return outcome{class: memory, detail: "exit " + strconv.Itoa(code) + ": " + report(stderr)}
	}
	if hardCode != code || hardOut != stdout {
		return outcome{class: differs, detail: "exit " + strconv.Itoa(hardCode) + ", plain " + strconv.Itoa(code)}
	}

	pending := claims(p.seed, stdout)
	out := outcome{class: fine, made: len(pending)}
	for len(pending) > 0 {
		// The checker stops after ten errors in a function. It assumes
		// what it could not prove, so a claim after an unproved one is
		// asked again without it.
		batch := pending[:min(9, len(pending))]
		src, at := p.source(batch)
		if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
			return outcome{class: crashed, detail: err.Error()}
		}
		errs, bad := t.check(file)
		if bad != nil {
			return *bad
		}
		refuted := map[claim]bool{}
		for _, e := range errs {
			c, ok := at[e.Line]
			if !ok || e.Message != "assertion may not hold" {
				return outcome{class: rejected, detail: "with claims: " + e.Message + " | " + lineOf(src, e.Line)}
			}
			refuted[c] = true
		}
		if len(refuted) == 0 {
			return outcome{class: falseFact, claims: batch, detail: "never @" + strconv.Itoa(batch[0].probe) + " " + batch[0].words}
		}
		var rest []claim
		for _, c := range pending {
			if !refuted[c] {
				rest = append(rest, c)
			}
		}
		pending = rest
	}
	return out
}

// claims picks up to two of the states seen at each probe.
func claims(seed int64, stdout string) []claim {
	seen := map[int][]string{}
	var order []int
	for _, l := range strings.Split(stdout, "\n") {
		head, words, _ := strings.Cut(l, " ")
		id, err := strconv.Atoi(strings.TrimPrefix(head, "@"))
		if err != nil || !strings.HasPrefix(head, "@") {
			continue
		}
		if seen[id] == nil {
			order = append(order, id)
		}
		seen[id] = append(seen[id], words)
	}
	r := rand.New(rand.NewSource(seed))
	var out []claim
	for _, id := range order {
		s := seen[id]
		a, b := s[r.Intn(len(s))], s[r.Intn(len(s))]
		out = append(out, claim{id, a})
		if b != a {
			out = append(out, claim{id, b})
		}
	}
	return out
}

// report is the line of a sanitizer's output that says what is wrong.
func report(stderr string) string {
	for _, l := range strings.Split(stderr, "\n") {
		if strings.Contains(l, "ERROR: ") || strings.Contains(l, "runtime error") || strings.HasPrefix(l, "tygin: ") {
			return l
		}
	}
	return firstLine(stderr)
}

func lineOf(src string, n int) string {
	if ls := strings.Split(src, "\n"); n >= 1 && n <= len(ls) {
		return strings.TrimSpace(ls[n-1])
	}
	return ""
}
