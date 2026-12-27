package main

import (
	"os/exec"
	"runtime"
	"strings"
	"testing"
)

// Recursion that is too deep says so, in main and in a task.
func TestStackOverflow(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the stack is the system's")
	}
	for _, tool := range []string{"z3", "cc"} {
		if _, err := exec.LookPath(tool); err != nil {
			t.Skip("needs ", tool)
		}
	}
	const deep = "fn deep(n: int) -> int = if n <= 0 { 0 } else { let r = deep(n - 1); if r < 1000 { r + 1 } else { r } }\n"
	for name, src := range map[string]string{
		"main": deep + "fn main() { println(deep(read_int())); }",
		"task": deep + `fn work(n: int, tx: sender[int]) { send(tx, deep(n)); close(tx); }
fn main() {
  let (tx, rx) = channel[T = int](1);
  spawn work(read_int(), tx);
  println(recv(rx));
  close(rx);
}`,
	} {
		bin := buildTgn(t, auditSrc(t, src), "-O0")
		run := func(n string) (string, error) {
			c := exec.Command(bin)
			c.Stdin = strings.NewReader(n)
			c.Env = append(c.Environ(), "TYGIN_STACK=1M", "TYGIN_TASK_STACK=1M")
			out, err := c.CombinedOutput()
			return string(out), err
		}
		if out, err := run("10"); err != nil || out != "10\n" {
			t.Errorf("%s: %v, %q", name, err, out)
		}
		if out, err := run("100000000"); err == nil || !strings.HasPrefix(out, "tygin: stack overflow (set TYGIN_STACK") {
			t.Errorf("%s: %v, %q", name, err, out)
		}
	}
}
