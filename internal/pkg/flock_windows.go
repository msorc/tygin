package pkg

import (
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"time"
	"unsafe"
)

const (
	lockShared    = 0
	lockExclusive = 2 // LOCKFILE_EXCLUSIVE_LOCK
)

var lockFileEx = syscall.NewLazyDLL("kernel32.dll").NewProc("LockFileEx")

// flock locks the first byte of f until f is closed, and waits for it.
func flock(f *os.File, mode int) error {
	var at syscall.Overlapped
	ok, _, err := lockFileEx.Call(f.Fd(), uintptr(mode), 0, 1, 0, uintptr(unsafe.Pointer(&at)))
	if ok == 0 {
		return fmt.Errorf("cannot lock %s: %w", f.Name(), err)
	}
	return nil
}

// openLock opens what is locked to serialize updates of the files in dir.
// Windows cannot lock a directory, so that is a file in the temporary
// directory, named after dir; it stays there, empty.
func openLock(dir string) (*os.File, error) {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return nil, err
	}
	name := fmt.Sprintf("tygin-%x.lock", sha256.Sum256([]byte(strings.ToLower(abs))))
	return os.OpenFile(filepath.Join(os.TempDir(), name), os.O_CREATE|os.O_RDWR, 0o644)
}

// rename is os.Rename, tried again for a second while another program has
// one of the files open: a reader that is about done, or a virus scanner.
func rename(from, to string) error {
	const sharingViolation = syscall.Errno(32)
	for wait := time.Millisecond; ; wait *= 2 {
		err := os.Rename(from, to)
		if err == nil || wait > 512*time.Millisecond ||
			!errors.Is(err, sharingViolation) && !errors.Is(err, syscall.ERROR_ACCESS_DENIED) {
			return err
		}
		time.Sleep(wait)
	}
}
