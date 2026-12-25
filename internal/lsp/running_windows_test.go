package lsp

import "os"

func running(pid int) bool {
	p, err := os.FindProcess(pid) // opens the process
	if err != nil {
		return false
	}
	p.Release()
	return true
}
