package main

import "testing"

// At most one of --check-overflow, --warn-overflow and --no-check-overflow.
func TestOverflowFlagsClash(t *testing.T) {
	for _, c := range []struct {
		check, warn, off, clash bool
	}{
		{false, false, false, false},
		{true, false, false, false},
		{false, true, false, false},
		{false, false, true, false},
		{true, true, false, true},
		{true, false, true, true},
		{false, true, true, true},
		{true, true, true, true},
	} {
		if got := overflowFlagsClash(c.check, c.warn, c.off); got != c.clash {
			t.Errorf("overflowFlagsClash(%v, %v, %v) = %v, want %v", c.check, c.warn, c.off, got, c.clash)
		}
	}
}
