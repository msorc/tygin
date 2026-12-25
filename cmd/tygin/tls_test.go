package main

import (
	"os"
	"path/filepath"
	"testing"
)

// Homebrew's OpenSSL is found on macOS only, and only if its headers are
// there; openssl@3 comes before the unversioned name.
func TestBrewOpenSSL(t *testing.T) {
	prefix := t.TempDir()
	expect := func(goos, want string) {
		t.Helper()
		if got := brewOpenSSL(goos, "arm64", prefix); got != want {
			t.Errorf("brewOpenSSL(%q) = %q, want %q", goos, got, want)
		}
	}
	install := func(name string) string {
		t.Helper()
		dir := filepath.Join(prefix, "opt", name)
		inc := filepath.Join(dir, "include", "openssl")
		if err := os.MkdirAll(inc, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(inc, "ssl.h"), nil, 0o644); err != nil {
			t.Fatal(err)
		}
		return dir
	}
	expect("darwin", "")
	plain := install("openssl")
	expect("darwin", plain)
	v3 := install("openssl@3")
	expect("darwin", v3)
	expect("linux", "")
}

// The C compiler's complaints about a missing OpenSSL become one
// readable error (compileC); other failures do not.
func TestMissingOpenSSL(t *testing.T) {
	for msg, want := range map[string]bool{
		"x.c:900:10: fatal error: openssl/ssl.h: No such file or directory":   true,
		"/usr/bin/ld: cannot find -lssl: No such file or directory":           true,
		"ld: library 'crypto' not found":                                      true,
		"error: unable to find dynamic system library \"ssl\" using strategy": true,
		"x.c:12:3: error: expected ';' before '}' token":                      false,
	} {
		if got := missingOpenSSL(msg); got != want {
			t.Errorf("missingOpenSSL(%q) = %v, want %v", msg, got, want)
		}
	}
}
