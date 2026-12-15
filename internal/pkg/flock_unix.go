//go:build unix

package pkg

import (
	"os"
	"syscall"
)

const (
	lockShared    = syscall.LOCK_SH
	lockExclusive = syscall.LOCK_EX
)

// flock holds an advisory lock until f is closed. The locked
// inode must remain in place while other processes may be waiting.
func flock(f *os.File, mode int) error {
	for {
		err := syscall.Flock(int(f.Fd()), mode)
		if err != syscall.EINTR {
			return err
		}
	}
}
