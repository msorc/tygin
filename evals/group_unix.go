//go:build unix

package main

import (
	"os/exec"
	"syscall"
)

// ownGroup gives cmd its own process group, so that a timeout also ends
// what it started.
func ownGroup(cmd *exec.Cmd) {
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Cancel = func() error { return syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL) }
}
