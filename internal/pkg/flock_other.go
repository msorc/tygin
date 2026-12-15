//go:build !unix

package pkg

import "os"

const (
	lockShared    = 1
	lockExclusive = 2
)

// flock does nothing where advisory locks are not available: package
// updates there are not serialized between processes.
func flock(f *os.File, mode int) error { return nil }
