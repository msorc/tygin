package main

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
)

const traceSrc = `type box {
  pub v: int,
}

impl box {
  fn mk(v: int) -> box = box { v: v }

  fn poke(b: &box, n: int) {
    if n > 2 {
      abort("deep in a method");
    }
    b.v = n;
  }
}

fn first[T: Copy](a: &arr(T, n), i: int) -> T =
  if 0 <= i && i < n {
    a[i]
  } else {
    abort("no element")
  }

checked fn pick(a: &arr(int, n), i: int) -> int = a[i]

fn depth(n: int) -> int =
  if n <= 0 {
    0
  } else {
    let r = depth(n - 1);
    if r < 1000 { r + 1 } else { r }
  }

fn work(k: int, tx: sender[int]) {
  let a = arr_new(2, 5);
  let b = mk(1);
  let f = |n: int| -> int {
    if n == 3 {
      abort("in a closure")
    } else {
      n
    }
  };
  if k == 1 {
    b.poke(7);
  } else if k == 2 {
    println(first(a, 9));
  } else if k == 3 {
    println(f(k));
  } else if k == 4 {
    println(pick(a, 8));
  } else if k == 5 {
    println(depth(100000000));
  }
  free(a);
  free(b);
  send(tx, k);
  close(tx);
}

fn main() {
  let (tx, rx) = channel[T = int](1);
  let k = read_int();
  spawn work(k, tx);
  println(recv(rx));
  if k == 6 {
    println(recv(rx));
  }
  close(rx);
  exit(if k == 7 { 2 } else { 0 });
}
`

// traceTgn builds file as 'tygin build' does, but for a line table on macOS too.
func traceTgn(t *testing.T, file, cflags string) string {
	t.Helper()
	res, lerr := load.Load(file, load.Options{})
	if lerr != nil {
		t.Fatal(res.Render(lerr, false))
	}
	solver, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer solver.Close()
	if errs, _ := check.CheckWarn(res.Prog, solver); len(errs) > 0 {
		var b strings.Builder
		printErrors(&b, res, errs, false)
		t.Fatal(b.String())
	}
	bin := filepath.Join(t.TempDir(), "prog")
	if err := compileC(traceable(res.Prog, file, false), bin, traceCFlags(hostTarget, cflags), res.Prog.Links, ""); err != nil {
		t.Fatal(err)
	}
	return bin
}

// stop runs the program with the input and gives what it writes to stderr.
func stop(bin, stdin string, env ...string) string {
	c := exec.Command(bin)
	c.Env = append(c.Environ(), append([]string{"TYGIN_TASK_STACK=1M"}, env...)...)
	c.Stdin = strings.NewReader(stdin)
	var errw bytes.Buffer
	c.Stderr = &errw
	c.Run()
	return errw.String()
}

func traced(args []string, log string) (status int, stdout, stderr string) {
	var out, errw bytes.Buffer
	status = runTrace(args, strings.NewReader(log), &out, &errw)
	return status, out.String(), errw.String()
}

// tracesStops tests the traces of traceSrc, built as bin.
func tracesStops(t *testing.T, bin string) {
	t.Helper()
	spaces := regexp.MustCompile(` +`)
	for _, c := range []struct{ in, want string }{
		{"1", "tygin: aborted at p.tgn:10:7: deep in a method\n poke p.tgn:10\n work p.tgn:44\n"},
		{"2", "tygin: aborted at p.tgn:20:5: no element\n first p.tgn:20\n work p.tgn:46\n"},
		{"3", "tygin: aborted at p.tgn:38:7: in a closure\n (closure) p.tgn:38\n work p.tgn:48\n"},
		{"4", "tygin: runtime check failed at p.tgn:23:53: index 8 is out of bounds for length 2\n pick p.tgn:23\n work p.tgn:50\n"},
		{"6", "tygin: recv on a channel with no senders left (use a 'closed(rx)' arm in a select to stop)\n main p.tgn:66\n"},
	} {
		log := "started\n" + stop(bin, c.in)
		status, out, errs := traced([]string{bin}, log)
		got := strings.Replace(spaces.ReplaceAllString(out, " "), " (closure) p.tgn:36\n", "", 1) // gcc makes two functions of it
		if status != 0 || got != c.want {
			t.Errorf("%s: status %d, %s\ngot\n%s\nwant\n%s\nfrom\n%s", c.in, status, errs, got, c.want, log)
		}
	}
}

// clang writes other line tables than gcc, and Apple's makes functions of
// their own of code that seldom runs, which others do when they are told.
func TestTraceClang(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("no traces on Windows")
	}
	for _, tool := range []string{"z3", "clang"} {
		if _, err := exec.LookPath(tool); err != nil {
			t.Skip("needs ", tool)
		}
	}
	t.Setenv("CC", "clang")
	bin := traceTgn(t, auditSrc(t, traceSrc), "-O2 -gdwarf-5 -mllvm -hot-cold-split=true")
	if raw, err := os.ReadFile(bin); err != nil || !bytes.Contains(raw, []byte(".cold.1\x00")) {
		t.Errorf("no function was split: %v", err)
	}
	tracesStops(t, bin)
}

func TestTrace(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("no traces on Windows")
	}
	for _, tool := range []string{"z3", "cc"} {
		if _, err := exec.LookPath(tool); err != nil {
			t.Skip("needs ", tool)
		}
	}
	file := auditSrc(t, traceSrc)
	bin := traceTgn(t, file, "-O2")
	tracesStops(t, bin)
	spaces := regexp.MustCompile(` +`)
	// The innermost calls of a recursion that is too deep.
	if _, out, _ := traced([]string{bin}, stop(bin, "5")); !regexp.MustCompile(`^tygin: stack overflow .*\n  depth  p.tgn:29 \(\d+ times\)\n(.*\n)*  \.\.\.\n$`).MatchString(out) {
		t.Errorf("stack overflow:\n%s", out)
	}
	// An exit is no error, whatever its status.
	if out := stop(bin, "7"); out != "" {
		t.Errorf("exit: %q", out)
	}
	log := stop(bin, "1")
	if strings.Count(log, "\n") != 2 || !strings.HasSuffix(log, " (tygin trace prog)\n") {
		t.Errorf("the line in the log: %q", log)
	}
	if out := stop(bin, "1", "TYGIN_TRACE=off"); strings.Contains(out, "trace") {
		t.Errorf("TYGIN_TRACE=off: %q", out)
	}
	if out := stop(bin, "1", "TYGIN_TRACE=to"); strings.Contains(out, "trace") {
		t.Errorf("TYGIN_TRACE=to: %q", out)
	}
	if b, _ := os.ReadFile("to"); !strings.HasSuffix(log, string(b)) || len(b) == 0 {
		t.Errorf("the file: %q", b)
	}
	// In a journal, twice, and one of another build.
	other := regexp.MustCompile(`trace [0-9a-f]{8}`).ReplaceAllString(log, "trace 00000000")
	status, out, errs := traced([]string{bin}, strings.ReplaceAll(log+log+other, "tygin: ", "Dec 28 10:00:00 host prog[7]: tygin: "))
	if status != 1 || strings.Count(out, "poke") != 2 || !strings.Contains(errs, "the trace is of the build 00000000, and this program is the build ") {
		t.Errorf("status %d, %s\n%s", status, errs, out)
	}
	if status, _, errs := traced([]string{bin}, "all is well\n"); status != 1 || !strings.Contains(errs, "no line 'tygin: trace ...'") {
		t.Errorf("no trace: status %d, %s", status, errs)
	}
	if status, _, errs := traced([]string{file}, log); status != 1 || !strings.Contains(errs, "not a program for Linux or macOS") {
		t.Errorf("not a program: status %d, %s", status, errs)
	}
	if status, _, _ := traced(nil, log); status != 2 {
		t.Errorf("no program: status %d", status)
	}
	// Without a line table the names are left, and nothing of a stripped one.
	bare := traceTgn(t, file, "-O0 -g0")
	if _, out, errs := traced([]string{bare}, stop(bare, "1")); spaces.ReplaceAllString(out, " ") != "tygin: aborted at p.tgn:10:7: deep in a method\n poke\n work\n" {
		t.Errorf("-g0: %s\n%s", errs, out)
	}
	if _, err := exec.LookPath("strip"); err == nil && runtime.GOOS == "linux" {
		log := stop(bare, "1")
		small := filepath.Join(t.TempDir(), "prog")
		if out, err := exec.Command("strip", "-o", small, bare).CombinedOutput(); err != nil {
			t.Fatalf("%v\n%s", err, out)
		}
		if again := stop(small, "1"); again != log {
			t.Errorf("stripped: %q, want %q", again, log)
		}
		if status, _, errs := traced([]string{small}, log); status != 1 || !strings.Contains(errs, "was it stripped?") {
			t.Errorf("stripped: status %d, %s", status, errs)
		}
	}
}

// The line table names the files as messages do: nothing of the machine
// that builds is in the program.
func TestTraceNoPaths(t *testing.T) {
	if runtime.GOOS != "linux" {
		t.Skip("the line table is in the program on Linux")
	}
	file := auditSrc(t, traceSrc)
	wd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	b, err := os.ReadFile(traceTgn(t, file, "-O2"))
	if err != nil {
		t.Fatal(err)
	}
	if bytes.Contains(b, []byte(wd)) {
		t.Errorf("the program has the path %s", wd)
	}
}

// 'tygin test' names the functions right away.
func TestTraceOfTest(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("no traces on Windows")
	}
	if _, err := exec.LookPath("z3"); err != nil {
		t.Skip("needs z3")
	}
	file := auditSrc(t, `fn half(n: int) -> int = if n > 5 { todo("odd ones") } else { n / 2 }

test fn halves() { expect_eq(half(8), 4); }
`)
	var out bytes.Buffer
	c := &checkCmd{cmd: "test", files: []string{file}, test: testOptions{timeout: time.Minute, cflags: "-g1 -O0"}, out: &out, errw: &out}
	if c.run(); !regexp.MustCompile(`tygin: todo at p.tgn:1:37: odd ones\n      half    p.tgn:1\n      halves  p.tgn:3\n`).MatchString(out.String()) {
		t.Errorf("got\n%s", out.String())
	}
}
