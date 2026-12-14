package check

import (
	"strings"
	"testing"
)

// Every built-in is either allowed in parallel loops or rejected with a
// reason of its own, so that a new one has to be decided.
func TestParallelBuiltinsDecided(t *testing.T) {
	for n := range builtins {
		why := builtinEffect(n)
		if known := !strings.HasPrefix(why, "is not known"); known == parallelBuiltin(n) {
			t.Errorf("built-in %s: allowed %v, but builtinEffect says it %s", n, parallelBuiltin(n), why)
		}
	}
}
