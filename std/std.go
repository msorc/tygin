// Package std embeds the Tygin standard library: the .tgn files next
// to this one. 'import "std/vec"' reads them from the compiler binary,
// so programs build the same wherever tygin runs; $TYGIN_STD replaces
// the embedded copy with a directory. c/ holds the C glue that some of them
// link ('link "c/sqlite.c"'): Go allows no C files beside this one.
package std

import "embed"

//go:embed *.tgn c/*.c
var FS embed.FS
