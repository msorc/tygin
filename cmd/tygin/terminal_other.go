//go:build !windows

package main

import "os"

// showsColors tells whether the terminal f takes the escape codes of colors.
func showsColors(f *os.File) bool { return true }
