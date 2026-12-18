package main

import "testing"

// The C compiler's complaints about a missing SQLite become one readable
// error (compileC); other failures do not.
func TestMissingSQLite(t *testing.T) {
	for msg, want := range map[string]bool{
		"std/c/sqlite.c:21:10: fatal error: sqlite3.h: No such file or directory": true,
		"std/c/sqlite.c:21:10: fatal error: 'sqlite3.h' file not found":           true,
		"/usr/bin/ld: cannot find -lsqlite3: No such file or directory":           true,
		"ld: library 'sqlite3' not found":                                         true,
		"x.c:12:3: error: expected ';' before '}' token":                          false,
	} {
		if got := missingSQLite(msg); got != want {
			t.Errorf("missingSQLite(%q) = %v, want %v", msg, got, want)
		}
	}
}
