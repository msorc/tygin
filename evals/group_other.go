//go:build !unix

package main

import "os/exec"

// ownGroup does nothing here: a timeout ends cmd alone.
func ownGroup(cmd *exec.Cmd) {}
