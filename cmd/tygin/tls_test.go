package main

import "testing"

// The C compiler's complaints about a missing OpenSSL become one
// readable error (compileC); other failures do not.
func TestMissingOpenSSL(t *testing.T) {
	for msg, want := range map[string]bool{
		"x.c:900:10: fatal error: openssl/ssl.h: No such file or directory": true,
		"/usr/bin/ld: cannot find -lssl: No such file or directory":         true,
		"ld: library 'crypto' not found":                                    true,
		"x.c:12:3: error: expected ';' before '}' token":                    false,
	} {
		if got := missingOpenSSL(msg); got != want {
			t.Errorf("missingOpenSSL(%q) = %v, want %v", msg, got, want)
		}
	}
}
