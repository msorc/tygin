package check_test

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
)

var (
	solverOnce sync.Once
	solver     *static.Solver
	solverErr  error
)

// sharedSolver is one solver (one pool of z3 processes and one
// in-memory cache) for every test in the package.
func sharedSolver(t *testing.T) *static.Solver {
	solverOnce.Do(func() { solver, solverErr = static.NewSolver() })
	if solverErr != nil {
		t.Skip(solverErr)
	}
	return solver
}

func overflowFlag(src []byte) bool {
	for _, line := range strings.SplitN(string(src), "\n", 3)[:2] {
		if strings.TrimSpace(line) == "// flags: --check-overflow" {
			return true
		}
	}
	return false
}

// run checks one file and returns its diagnostics as "msg notes...".
// It sets the global check.CheckOverflow from the file's flags, so only
// files without flags may be checked in parallel (see forFiles).
func run(t *testing.T, path string) []string {
	var msgs []string
	for _, e := range diags(t, path) {
		msgs = append(msgs, e.Msg+" "+strings.Join(e.AllNotes(), " "))
	}
	return msgs
}

func diags(t *testing.T, path string) []*diag.Error {
	return diagsWith(t, path, nil)
}

// diagsWith checks path with solver s (nil: the shared one). It gives the
// errors as 'tygin check' shows them: with the loader's notes about names,
// and what it found in a library's pub declarations.
func diagsWith(t *testing.T, path string, s *static.Solver) []*diag.Error {
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	res, perr := load.Load(path, load.Options{})
	if perr != nil {
		return []*diag.Error{res.Hinted(perr)}
	}
	if s == nil {
		s = sharedSolver(t)
	}
	if overflowFlag(src) {
		check.CheckOverflow = true
		defer func() { check.CheckOverflow = false }()
	}
	errs := append(check.Check(res.Prog, s), res.Interface...)
	for i, e := range errs {
		errs[i] = res.Hinted(e)
	}
	return errs
}

// forFiles runs f on every file matching pattern, each as a subtest.
// Files with '// flags:' set a global, so they run first, one at a
// time; the rest run in parallel.
func forFiles(t *testing.T, pattern string, f func(t *testing.T, path string, src []byte)) {
	files, _ := filepath.Glob(pattern)
	srcs := make([][]byte, len(files))
	for i, path := range files {
		src, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		srcs[i] = src
		if overflowFlag(src) {
			t.Run(filepath.Base(path), func(t *testing.T) { f(t, path, src) })
		}
	}
	for i, path := range files {
		if src := srcs[i]; !overflowFlag(src) {
			t.Run(filepath.Base(path), func(t *testing.T) {
				t.Parallel()
				f(t, path, src)
			})
		}
	}
}

func TestExamplesVerify(t *testing.T) {
	forFiles(t, "../../examples/*.tgn", func(t *testing.T, path string, _ []byte) {
		if errs := run(t, path); len(errs) > 0 {
			t.Errorf("%s: %v", path, errs)
		}
	})
}

// The disk proof cache keeps every proof that ever went through, so a
// proof that Z3 finds only by luck stays hidden in TestExamplesVerify.
// This checks the examples again with no cache at all.
func TestExamplesVerifyUncached(t *testing.T) {
	if testing.Short() {
		t.Skip("proves every example again")
	}
	old, had := os.LookupEnv("TYGIN_CACHE")
	os.Setenv("TYGIN_CACHE", "off")
	s, err := static.NewSolver()
	if had {
		os.Setenv("TYGIN_CACHE", old)
	} else {
		os.Unsetenv("TYGIN_CACHE")
	}
	if err != nil {
		t.Skip(err)
	}
	t.Cleanup(s.Close)
	// Each file already checks its declarations in parallel. Running
	// many uncached files at once can exhaust the solver timeout under
	// CPU contention, even when each proof passes on its own.
	files, err := filepath.Glob("../../examples/*.tgn")
	if err != nil {
		t.Fatal(err)
	}
	for _, path := range files {
		t.Run(filepath.Base(path), func(t *testing.T) {
			for _, e := range diagsWith(t, path, s) {
				t.Errorf("%s: %s %s", path, e.Msg, strings.Join(e.AllNotes(), " "))
			}
		})
	}
}

// The files of tests/test (run by 'tygin test') have no 'fn main' and
// otherwise verify.
func TestTestFilesVerify(t *testing.T) {
	forFiles(t, "../../tests/test/*.tgn", func(t *testing.T, path string, _ []byte) {
		for _, e := range run(t, path) {
			if !strings.Contains(e, "has no 'fn main()'") {
				t.Errorf("%s: %v", path, e)
			}
		}
	})
}

func TestRejected(t *testing.T) {
	forFiles(t, "../../tests/fail/*.tgn", func(t *testing.T, path string, src []byte) {
		want := strings.TrimPrefix(strings.SplitN(string(src), "\n", 2)[0], "// expect: ")
		errs := run(t, path)
		if len(errs) == 0 {
			t.Errorf("%s: accepted, want error %q", path, want)
		} else if !strings.Contains(strings.Join(errs, "\n"), want) {
			t.Errorf("%s: got %v, want %q", path, errs, want)
		}
	})
}

// A failed proof does not end the check of its declaration: both
// independent obligations in get are reported, in source order.
func TestMultipleErrors(t *testing.T) {
	errs := run(t, "../../tests/fail/multi_errors.tgn")
	if len(errs) != 2 {
		t.Fatalf("got %d errors, want 2: %v", len(errs), errs)
	}
	if !strings.Contains(errs[0], "array index may be out of bounds") || !strings.Contains(errs[1], "possible division by zero") {
		t.Errorf("got %v", errs)
	}
	// A refuted assertion is not assumed, so it does not hide the next.
	errs = run(t, "../../tests/fail/generic_shadow_guard.tgn")
	if len(errs) != 2 || !strings.Contains(errs[0], "a == 1") || !strings.Contains(errs[1], "b == 1") {
		t.Errorf("got %v", errs)
	}
}

// A structural error does not end its declaration either: each statement
// recovers, and what depends on a failed statement (a poisoned value)
// adds no follow-on errors. The exact messages are listed, so a cascade
// (or a lost error) fails the test.
func TestStructuralRecovery(t *testing.T) {
	cascade := filepath.Join(t.TempDir(), "cascade.tgn")
	if err := os.WriteFile(cascade, []byte(cascadeSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		path string
		want []string
	}{
		{"../../tests/fail/multi_structural.tgn", []string{
			"7:21 expected bool, found int",
			"9:13 unknown variable 'totl'",
			"11:7 array 'tmp' is never freed",
		}},
		{"../../tests/fail/multi_linear.tgn", []string{
			"11:15 'b' was already used up at line 10:8",
			"14:11 unknown function 'shrink'",
			"15:19 array length may be negative",
		}},
		// Errors in clauses drop only the clause (Sig.Partial): the
		// body and callers are checked, without cascades.
		{"../../tests/fail/partial_sig.tgn", []string{
			"8:80 unknown name 'nosuch' in static expression",
			"13:57 'read_int' cannot be called in a static expression (only len(a) and 'spec fn's)",
			"18:47 expected a static int here, found bool",
			"23:70 expected a static bool here, found int",
			"28:38 unknown name 'result' in static expression",
			"34:5 array index may be out of bounds",
		}},
		// Errors in parameter and result types make that parameter (or
		// the result) poison: bodies and calls are still checked.
		{"../../tests/fail/partial_types.tgn", []string{
			"5:25 '1.5' is a float: a float cannot be an index, a length or a measure",
			"9:17 unknown type 'nosuch_type'",
			"14:35 '2.5' is a float: a float cannot be an index, a length or a measure",
			"18:24 '1.5' is a float: a float cannot be an index, a length or a measure",
			"6:9 unknown variable 'nosuch'",
			"11:9 unknown variable 'undefined_var'",
			"23:7 array index may be out of bounds",
		}},
		{"../../tests/fail/partial_types_unknown.tgn", []string{
			"3:10 unknown type 'nosuch_type'",
			"7:17 unknown type 'nosuch_result'",
			"4:9 unknown variable 'oops'",
			"12:19 expected bool, found int",
		}},
		// The code after a '?' whose operand is wrong is still checked.
		{"../../tests/fail/try_bad_operand.tgn", []string{
			"9:13 unknown variable 'nosuch'",
			"12:11 unknown function 'missing'",
			"17:15 '?' would return an error of type low, but 'error_type' returns errors of type bool",
			"18:7 expected str, found int",
			"22:12 '?' needs a result[T, E] or option[T], but this is int",
			"23:10 unknown variable 'undefined'",
		}},
		// A failed call's result is not also reported as leaked.
		{"../../tests/fail/failed_call_result.tgn", []string{
			"28:16 argument 'p' of 'ship' has the wrong index",
			"29:11 precondition of 'need' may not hold",
		}},
		{cascade, []string{
			"9:11 unknown variable 'nosuch'",
			"11:16 unknown variable 'bad'", // and not again at 13:14
			"15:21 argument 'x' of 'pair' should be int, found bool",
			"22:11 unknown function 'make'",
			"30:10 'a' is used up in the 'then' branch but not in the 'else' branch",
			"31:9 expected str, found int",
			"33:13 unknown variable 'zzz'",
			"42:20 unknown variable 'nope'",
			"45:13 array index may be out of bounds",
			"49:28 unknown variable 'oops'",
		}},
	} {
		var got []string
		for _, e := range diags(t, c.path) {
			got = append(got, fmt.Sprintf("%d:%d %s", e.Pos.Line, e.Pos.Col, e.Msg))
		}
		if strings.Join(got, "\n") != strings.Join(c.want, "\n") {
			t.Errorf("%s:\ngot:\n  %s\nwant:\n  %s", filepath.Base(c.path), strings.Join(got, "\n  "), strings.Join(c.want, "\n  "))
		}
	}
}

// cascadeSrc poisons values in many ways: a failed 'let' used by a
// 'match', a generic call, an 'if' and arithmetic; a poisoned length
// reaching a 'requires' and an 'ensures'; an unknown function taking an
// owned array; errors inside branches and loop bodies; an '= expr' body.
const cascadeSrc = `overflow off
enum State { A, B, C } enum option[T: type] { None, Some(value: T) }

fn take(a: arr(int, n)) -> int requires n > 0 { let v = a[0]; free(a); v }
fn pair(x: int) -> (int, int) { (x, x) }
fn id[T: type](x: T) -> T = x

fn f1() -> (r: int) ensures r > 0 {
  let s = nosuch;
  let t = match s { A => 1, B => 2, C => 3 };
  let o = Some(bad);
  let v = match o { Some(x) => x, None => 0 };
  let k = id(bad);
  if k > 0 { println(1); } else { println(2); }
  let (p, q) = pair(true);
  let a = arr_new(p, 0);
  let w = take(a);
  t + v + q + w
}

fn f2(a: arr(int, n)) -> arr(int, 2) {
  var b = make(a);
  b = arr_new(2, 0);
  b
}

fn f3(c: bool) -> int {
  let a = arr_new(2, 0);
  if c {
    free(a);
    let x: str = 1;
  } else {
    let y = zzz;
  }
  5
}

fn f4(a: &arr(int, n)) -> int {
  var i = 0;
  var s = 0;
  while i < n invariant 0 <= i && i <= n decreases n - i {
    s = s + a[i] + nope;
    i = i + 1;
  }
  let v = a[i];
  s
}

fn f5(x: int) -> int = x + oops

fn main() {}
`

// TestOverflowWarnings: the default mode reports a possible overflow as
// an error, a file's 'overflow warn' as a warning, its 'overflow off'
// silences it, --no-check-overflow silences every file, --warn-overflow
// makes every file warn and --check-overflow makes every file an error.
// Not parallel: it sets globals.
func TestOverflowWarnings(t *testing.T) {
	s := sharedSolver(t)
	count := func(path string) (errs, warns int) {
		res, perr := load.Load(path, load.Options{})
		if perr != nil {
			t.Fatal(perr)
		}
		e, w := check.CheckWarn(res.Prog, s)
		return len(e), len(w)
	}
	if e, w := count("../../tests/fail/overflow_default.tgn"); e != 1 || w != 0 {
		t.Errorf("default: %d errors, %d warnings; want 1 and 0", e, w)
	}
	if e, w := count("../../tests/warn/header_warn.tgn"); e != 0 || w != 1 {
		t.Errorf("overflow warn: %d errors, %d warnings; want 0 and 1", e, w)
	}
	if e, w := count("../../tests/warn/off.tgn"); e != 0 || w != 0 {
		t.Errorf("overflow off: %d errors, %d warnings; want 0 and 0", e, w)
	}
	check.NoCheckOverflow = true
	for _, f := range []string{"../../tests/warn/header_warn.tgn", "../../tests/fail/overflow_default.tgn"} {
		if e, w := count(f); e != 0 || w != 0 {
			t.Errorf("--no-check-overflow, %s: %d errors, %d warnings; want 0 and 0", f, e, w)
		}
	}
	check.NoCheckOverflow = false
	check.WarnOverflow = true
	if e, w := count("../../tests/fail/overflow_default.tgn"); e != 0 || w != 1 {
		t.Errorf("--warn-overflow: %d errors, %d warnings; want 0 and 1", e, w)
	}
	check.WarnOverflow = false
	check.CheckOverflow = true
	for _, f := range []string{"../../tests/warn/header_warn.tgn", "../../tests/warn/off.tgn"} {
		if e, w := count(f); e != 1 || w != 0 {
			t.Errorf("--check-overflow, %s: %d errors, %d warnings; want 1 and 0", f, e, w)
		}
	}
	check.CheckOverflow = false
}
