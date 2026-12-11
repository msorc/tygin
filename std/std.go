// Package std embeds the Tygin standard library: the .tgn files next
// to this one. 'import "std/vec"' reads them from the compiler binary,
// so programs build the same wherever tygin runs; $TYGIN_STD replaces
// the embedded copy with a directory.
package std

import "embed"

//go:embed *.tgn
var FS embed.FS
