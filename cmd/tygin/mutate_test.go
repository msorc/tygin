package main

import (
	"bytes"
	"encoding/json"
	"os/exec"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/check"
)

// mutated runs 'tygin mutate' and returns its exit status and output.
func mutated(t *testing.T, args ...string) (status int, stdout, stderr string) {
	t.Helper()
	if _, err := exec.LookPath("z3"); err != nil {
		t.Skip("z3 not found")
	}
	t.Cleanup(func() {
		check.CheckOverflow, check.WarnOverflow, check.NoCheckOverflow, check.Jobs = false, false, false, 0
	})
	var out, errs bytes.Buffer
	status = runMutate(args, &out, &errs)
	return status, out.String(), errs.String()
}

const accountSrc = `pub fn withdraw(balance: int, amount: int) -> (r: int)
  requires 0 <= amount && amount <= balance
  ensures 0 <= r && r <= balance
{
  balance - amount
}

pub fn fee(amount: int) -> (r: int)
  requires 0 <= amount && amount <= 1000
  ensures r == amount / 100 + 1
{
  amount / 100 + 1
}

pub fn dear(amount: int) -> bool = amount > 500
`

func TestMutate(t *testing.T) {
	file := auditSrc(t, accountSrc)
	status, out, errs := mutated(t, file)
	want := `p.tgn:1:5: withdraw: nothing notices '0', 'balance' or 'amount' as the whole body
p.tgn:15:5: dear: pub, but has no 'ensures', and nothing notices 2 of 2 changes, such as 'false' as the whole body
5 of 12 changes to 3 functions unnoticed; 1 pub function without an 'ensures'
`
	if status != 0 || out != want {
		t.Errorf("status %d, %s\ngot\n%s\nwant\n%s", status, errs, out, want)
	}
	if status, _, _ := mutated(t, "-deny", file); status != 1 {
		t.Errorf("-deny: status %d, want 1", status)
	}
	if status, out, _ := mutated(t, "-deny", "-run", "^fee$", file); status != 0 || !strings.HasPrefix(out, "0 of ") {
		t.Errorf("-run fee: status %d, %s", status, out)
	}
	if status, _, errs := mutated(t, "-run", "nope", file); status != 1 || !strings.Contains(errs, "no function matches") {
		t.Errorf("-run nope: status %d, %s", status, errs)
	}
	status, out, _ = mutated(t, "-json", file)
	var rep mutateReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil || status != 0 {
		t.Fatal(status, err)
	}
	if e := rep.Entries[1]; len(rep.Entries) != 6 || rep.Unnoticed != 5 || rep.Silent != 1 || e != (mutateEntry{Kind: "change", File: "p.tgn", Line: 1, Col: 5, Function: "withdraw", New: "balance", What: "body"}) {
		t.Errorf("json: %+v", rep)
	}
}

// Tests notice what contracts do not, also those of a file that imports the
// changed one, and a loop that a change makes endless.
func TestMutateTests(t *testing.T) {
	file := auditSrc(t, `pub fn sum(n: int) -> int requires n <= 100 {
  var i = 0;
  var s = 0;
  while i != n && i < 100 && s < 1000 {
    i = i + 1;
    s = s + 2;
  }
  s
}
`)
	writeSrc(t, "p_test.tgn", `import "p"
test fn sums() { expect_eq(sum(3), 6); expect_eq(sum(5), 10); }
`)
	status, out, errs := mutated(t, file, "p_test.tgn")
	if status != 0 || !strings.Contains(out, "sum: pub, but has no 'ensures'") || strings.Contains(out, "'s = s + 3;'") || strings.Contains(out, "is left out") {
		t.Errorf("status %d, %s\n%s", status, errs, out)
	}
	if _, out, _ := mutated(t, "-proofs", file, "p_test.tgn"); !strings.Contains(out, "as the whole body") {
		t.Errorf("-proofs: %s", out)
	}
	writeSrc(t, "p_test.tgn", "import \"p\"\ntest fn sums() { expect_eq(sum(3), 7); }\n")
	if status, _, errs := mutated(t, file, "p_test.tgn"); status != 1 || !strings.Contains(errs, "the test 'sums' fails without any change") {
		t.Errorf("a failing test: status %d, %s", status, errs)
	}
}

// A test that imports a changed std module gets the changed one, where
// TYGIN_STD names its directory.
func TestMutateStd(t *testing.T) {
	file := auditSrc(t, "pub fn twice(n: int) -> int requires 0 <= n && n <= 100 = n * 2\n")
	writeSrc(t, "p_test.tgn", "import \"std/p\"\ntest fn twos() { expect_eq(twice(3), 6); }\n")
	t.Setenv("TYGIN_STD", ".")
	status, out, errs := mutated(t, file, "p_test.tgn")
	if want := "p.tgn:1:5: twice: pub, but has no 'ensures'\n0 of 4 changes to 1 function unnoticed; 1 pub function without an 'ensures'\n"; status != 0 || out != want {
		t.Errorf("status %d, %s\n%s", status, errs, out)
	}
}

// In a checked fn a proof that fails becomes a test at run time: that is
// noticed. A generic that nothing uses is not checked, and named.
func TestMutateKinds(t *testing.T) {
	file := auditSrc(t, `checked fn first(a: &arr(int, n)) -> (r: int)
  requires n > 0
  ensures r == a[0]
{
  a[0]
}

pub fn pick[T: type](a: T, b: T) -> T { free(b); a }

pub fn show(a: &arr(int, 3)) { println(first(a)); }

trusted fn magic(x: int) -> (r: int) ensures r == x = x

pub fn use(x: u8) -> (r: int) ensures r == x + 1 { let y = magic(x); y + 1 }
`)
	status, out, errs := mutated(t, file)
	want := `not tried, since nothing here uses these generic functions: pick
0 of `
	if status != 0 || !strings.HasPrefix(out, want) || strings.Contains(out, "without an 'ensures'") {
		t.Errorf("status %d, %s\n%s", status, errs, out)
	}
	writeSrc(t, "p.tgn", "fn f() -> (r: int) ensures r == 2 { 1 }\n")
	if status, _, errs := mutated(t, file); status != 1 || !strings.Contains(errs, "only a program that verifies") {
		t.Errorf("a program that fails: status %d, %s", status, errs)
	}
}
