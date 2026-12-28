package cgen

import (
	"context"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

func runRuntime(t *testing.T, source string, wantCode int, want string) {
	t.Helper()
	if runtime.GOOS == "windows" {
		t.Skip("the C of these tests is for Unix")
	}
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("needs cc")
	}
	exe := filepath.Join(t.TempDir(), "runtime")
	build := exec.Command("cc", "-O2", "-pthread", "-x", "c", "-", "-o", exe)
	build.Stdin = strings.NewReader(prelude + stackC + traceC + source)
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, exe)
	out, err := cmd.CombinedOutput()
	if cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != wantCode || string(out) != want {
		t.Fatalf("runtime: %v, output %q", err, out)
	}
}

func TestStdinRegistration(t *testing.T) {
	// Supply data at registration, checking that another reader cannot
	// take the buffer lock between the empty check and this point.
	const hook = "/* register: runtime_test.go puts its check here */"
	if !strings.Contains(runtimeC, hook) {
		t.Fatal("no hook in the runtime")
	}
	src := strings.Replace(runtimeC, hook, `
 if (!atomic_load(input_lock)) abort();
 if (write(writer, "7 ", 2) != 2) abort();`, 1)
	runRuntime(t, `
#include <stdatomic.h>
static atomic_int *input_lock;
static int writer;
`+src+`
static void entry(void *arg) {
 input_lock = &tlrt_in.mu;
 if (tl_read_byte() != '7' || tl_read_byte() != ' ' || tl_read_int() != 7) abort();
}
int main(void) {
 int p[2];
 if (pipe(p) || dup2(p[0],0)<0) abort();
 writer=p[1];
 setenv("TYGIN_WORKERS","2",1);
 tlrt_run(entry);
}
`, 0, "")
}

func TestWorkerCreationFailure(t *testing.T) {
	runRuntime(t, `
#include <pthread.h>
#define pthread_create(...) EAGAIN
`+runtimeC+`
static void entry(void *arg) { abort(); }
int main(void) {
 setenv("TYGIN_WORKERS","2",1);
 tlrt_run(entry);
}
`, 2, "tygin: cannot start worker thread (try reducing TYGIN_WORKERS)\n")
}
