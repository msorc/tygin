package main

import "testing"

func TestCountChecks(t *testing.T) {
	for script, want := range map[string]int{
		`tygin fmt x.tgn && tygin check x.tgn; tygin run x.tgn`:      2,
		`T=/var/tmp/bin/tygin; $T check a.tgn; ${T} test a.tgn`:      2,
		`T="/var/tmp/bin/tygin"; "$T" check a.tgn; $T doc std/vec`:   1,
		`G=/usr/bin/go; $G run x.go; which tygin; ls .claude; tygin`: 0,
	} {
		if got := countChecks(script); got != want {
			t.Errorf("countChecks(%q) = %d, want %d", script, got, want)
		}
	}
}
