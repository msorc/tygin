package main

import (
	"bytes"
	"encoding/json"
	"os/exec"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/msorc/tygin/internal/static"
)

// runCheck runs 'tygin check' or 'tygin test' on files and returns the
// exit status, standard output and standard error.
func runCheck(t *testing.T, c checkCmd, files ...string) (int, string, string) {
	t.Helper()
	s, err := static.NewSolver()
	if err != nil {
		t.Skip("no SMT solver:", err)
	}
	s.Close()
	var out, errw bytes.Buffer
	c.files, c.out, c.errw = files, &out, &errw
	c.test.cflags, c.test.timeout = "-O0", time.Minute
	return c.run(), out.String(), errw.String()
}

// jsonLines parses the output of -json: the last line is the summary.
func jsonLines(t *testing.T, out string) (lines []map[string]any, sum jsonSummary) {
	t.Helper()
	all := strings.Split(strings.TrimSpace(out), "\n")
	for _, l := range all {
		var m map[string]any
		if err := json.Unmarshal([]byte(l), &m); err != nil {
			t.Fatalf("%v in %s", err, l)
		}
		lines = append(lines, m)
	}
	last := len(all) - 1
	if err := json.Unmarshal([]byte(all[last]), &sum); err != nil || sum.Type != "summary" {
		t.Fatalf("no summary (%v): %s", err, all[last])
	}
	return lines[:last], sum
}

const libSrc = `pub fn half(x: int) -> (r: int) requires x >= 0 ensures r * 2 == x = x / 2
test fn zero() { expect_eq(half(0), 0); }
`

func TestCheckJSON(t *testing.T) {
	t.Chdir(t.TempDir())
	writeSrc(t, "p.tgn", `overflow warn
fn get(a: &arr(int, n), i: int) -> int = a[i]
fn twice(x: int) -> int = x + x
fn main() { println(vec_nw()); let x: int = todo("x"); }
`)
	status, out, errs := runCheck(t, checkCmd{cmd: "check", json: true}, "p.tgn")
	ds, sum := jsonLines(t, out)
	if status != 1 || errs != "" || len(ds) != 3 || sum.OK || sum.Errors != 2 || sum.Warnings != 1 || sum.Todos != 1 {
		t.Fatalf("status %d, stderr %q\n%s", status, errs, out)
	}
	if ds[0]["severity"] != "warning" || ds[0]["line"] != 3.0 || ds[0]["verdict"] != "refuted" {
		t.Errorf("overflow warning: %v", ds[0])
	}
	d := ds[1]
	cx, _ := d["counterexample"].(map[string]any)
	if d["file"] != "p.tgn" || d["line"] != 2.0 || d["column"] != 44.0 || d["severity"] != "error" || d["message"] != "array index may be out of bounds" ||
		d["goal"] != "0 <= i && i < n" || d["verdict"] != "refuted" || cx["i"] == nil || cx["n"] == nil {
		t.Errorf("bounds: %v", d)
	}
	if notes, _ := d["notes"].([]any); len(notes) != 1 || notes[0] != "'a' has length n" {
		t.Errorf("the goal and the counterexample are not notes: %v", d["notes"])
	}
	if notes, _ := ds[2]["notes"].([]any); len(notes) != 1 || !strings.Contains(notes[0].(string), `add import "std/vec"`) || ds[2]["goal"] != nil {
		t.Errorf("import hint: %v", ds[2])
	}
	// The text has them among the notes, in order.
	_, _, errs = runCheck(t, checkCmd{cmd: "check"}, "p.tgn")
	if !strings.Contains(errs, "  = 'a' has length n\n  = cannot prove: 0 <= i && i < n\n  = counterexample: i = ") || !strings.HasSuffix(errs, "\n2 error(s)\n") {
		t.Errorf("text:\n%s", errs)
	}
	// Errors before checking.
	writeSrc(t, "bad.tgn", "fn (\n")
	for _, f := range []string{"bad.tgn", "none.tgn"} {
		status, out, _ := runCheck(t, checkCmd{cmd: "check", json: true}, f)
		if ds, sum := jsonLines(t, out); status != 1 || len(ds) != 1 || ds[0]["file"] != f || sum.OK || sum.Errors != 1 {
			t.Errorf("%s: status %d\n%s", f, status, out)
		}
	}
}

func TestCheckFiles(t *testing.T) {
	t.Chdir(t.TempDir())
	writeSrc(t, "lib.tgn", libSrc)
	writeSrc(t, "a.tgn", "import \"lib\"\nfn main() { println(half(4)); }\n")
	writeSrc(t, "b.tgn", "import \"lib\"\nfn main() { println(half(6)); }\n")
	writeSrc(t, "c.tgn", "fn main() { }\n")
	// The error of the shared file is shown once, and counts for each.
	status, out, errs := runCheck(t, checkCmd{cmd: "check"}, "a.tgn", "c.tgn", "b.tgn")
	if status != 1 || strings.Count(errs, "postcondition may not hold") != 1 || !strings.Contains(errs, "a.tgn: 1 error(s)\n") ||
		!strings.HasSuffix(errs, "b.tgn: 1 error(s), 1 shown above\n2 of 3 file(s) failed\n") || !strings.HasPrefix(out, "ok: c.tgn verified (") {
		t.Errorf("status %d\n%s%s", status, out, errs)
	}
	// Without files: the package, or what to do.
	status, _, errs = runCheck(t, checkCmd{cmd: "check"})
	if status != 2 || !strings.Contains(errs, "no FILE given, and no tygin.pkg in ") || !strings.Contains(errs, "tygin init") {
		t.Errorf("status %d: %s", status, errs)
	}
	writeSrc(t, "tygin.pkg", "package demo\n")
	writeSrc(t, "lib.tgn", strings.Replace(libSrc, "r * 2 == x", "r * 2 <= x", 1))
	status, out, errs = runCheck(t, checkCmd{cmd: "check", json: true})
	_, sum := jsonLines(t, out)
	var names []string
	for _, f := range sum.Files {
		names = append(names, f.File)
	}
	if status != 0 || errs != "" || !sum.OK || strings.Join(names, " ") != "a.tgn b.tgn c.tgn" { // lib.tgn is checked with a.tgn
		t.Errorf("status %d: %s%s", status, out, errs)
	}
}

func TestTestFiles(t *testing.T) {
	t.Setenv("TYGIN_TRACE", "off") // what it says depends on the C compiler
	t.Chdir(t.TempDir())
	writeSrc(t, "tygin.pkg", "package demo\n")
	writeSrc(t, "a.tgn", "test fn one() { println(\"hi\"); expect(true); }\ntest fn two() { expect_eq(1, 2); }\n")
	writeSrc(t, "b.tgn", "fn main() { }\n")
	writeSrc(t, "c.tgn", "test fn three() { let x: int = todo(\"later\"); }\n")
	status, out, errs := runCheck(t, checkCmd{cmd: "test"})
	if status != 1 || errs != "2 of 2 file(s) failed\n" || out != `a.tgn:
ok one
FAIL two
    test 'two' failed at a.tgn:2:17: expected 2, got 1
1 passed, 1 failed
c.tgn:
FAIL three (exit status 4)
    tygin: todo at c.tgn:1:32: later
0 passed, 1 failed
total: 1 passed, 2 failed
` {
		t.Errorf("status %d\n%s%s", status, out, errs)
	}
	status, out, _ = runCheck(t, checkCmd{cmd: "test", json: true}, "a.tgn", "b.tgn")
	ts, sum := jsonLines(t, out)
	if status != 1 || len(ts) != 2 || ts[0]["type"] != "test" || ts[0]["ok"] != true || ts[0]["output"] != "hi\n" || ts[1]["name"] != "two" ||
		sum.OK || *sum.Passed != 1 || *sum.Failed != 1 || !sum.Files[1].OK {
		t.Errorf("status %d\n%s", status, out)
	}
	// One file without tests fails; among several, only if none has any.
	if status, _, errs := runCheck(t, checkCmd{cmd: "test"}, "b.tgn"); status != 1 || errs != "tygin test: b.tgn has no 'test fn'\n" {
		t.Errorf("status %d: %s", status, errs)
	}
	if status, _, errs := runCheck(t, checkCmd{cmd: "test", test: testOptions{pattern: "zz"}}); status != 1 || !strings.Contains(errs, `no test matches -run "zz"`) {
		t.Errorf("status %d: %s", status, errs)
	}
}

// A test that ends and leaves a process with its output open does not hold up
// the others.
func TestLeftProcess(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("no child processes there")
	}
	for _, tool := range []string{"z3", "cc", "sh"} {
		if _, err := exec.LookPath(tool); err != nil {
			t.Skip("needs ", tool)
		}
	}
	file := auditSrc(t, `fn leave() {
  let argv = arr_new(3, "sh");
  argv[1] = "-c";
  argv[2] = "sleep 20 &";
  match spawn_process(argv, Discard, Inherit, Inherit) {
    SpawnFailed(_) => abort("no sh"),
    Spawned(p, i, o, e) => {
      free(i);
      free(o);
      free(e);
      expect_eq(wait_process(p), 0);
    }
  }
  free(argv);
}

test fn passes() { leave(); }

test fn fails() {
  leave();
  expect(false);
}
`)
	var out bytes.Buffer
	c := &checkCmd{cmd: "test", files: []string{file}, test: testOptions{timeout: 15 * time.Second}, out: &out, errw: &out}
	start := time.Now()
	c.run()
	if took := time.Since(start); took > 15*time.Second || !strings.HasPrefix(out.String(), "ok passes\nFAIL fails\n") {
		t.Errorf("after %v:\n%s", took, out.String())
	}
}
