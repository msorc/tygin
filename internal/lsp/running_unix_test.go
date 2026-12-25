//go:build unix

package lsp

import "syscall"

func running(pid int) bool { return syscall.Kill(pid, 0) != syscall.ESRCH }
