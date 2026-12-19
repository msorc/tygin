package check

import (
	"testing"

	"github.com/msorc/tygin/internal/names"
)

// Every built-in has a signature to show (names.Builtins), and only they do.
func TestBuiltinSignatures(t *testing.T) {
	for n := range builtins {
		if _, ok := names.Builtins[n]; !ok && n != "$fmt" {
			t.Errorf("names.Builtins has no signature for '%s'", n)
		}
	}
	for n := range names.Builtins {
		if !builtins[n] {
			t.Errorf("names.Builtins has '%s', which is no built-in", n)
		}
	}
}
