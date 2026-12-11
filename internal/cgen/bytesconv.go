package cgen

import (
	"fmt"

	"github.com/misha/tygin/internal/syntax"
)

// Conversions between texts, arr(u8) and arr(int): each copies its
// borrowed argument into a new buffer (sizes through tl_bytes).
var convertBuiltins = map[string]bool{
	"text_to_bytes": true, "bytes_to_text": true, "bytes_to_ints": true, "ints_to_bytes": true,
}

func (g *gen) convertCall(e *syntax.CallE, args []string) string {
	g.counter++
	n := g.counter
	src := g.ctype(e.Args[0].Info().RT)
	if e.Name == "bytes_to_text" {
		g.text = true
		return fmt.Sprintf("({ %s s_%d = %s; tl_text_bytes(s_%d.data, s_%d.len); })", src, n, args[0], n, n)
	}
	dst := g.ctype(e.RT)
	body := "__builtin_memcpy(a_%[1]d.data, s_%[1]d.data, (size_t)s_%[1]d.len);"
	if e.Name != "text_to_bytes" { // element by element: the widths differ
		body = "for (int64_t i_%[1]d = 0; i_%[1]d < s_%[1]d.len; i_%[1]d++) a_%[1]d.data[i_%[1]d] = s_%[1]d.data[i_%[1]d];"
	}
	head := fmt.Sprintf("({ %s s_%d = %s; %s a_%d = { s_%d.len, malloc(tl_bytes(sizeof *a_%d.data, s_%d.len ? s_%d.len : 1)), 0 }; if (!a_%d.data) tl_oom(); ",
		src, n, args[0], dst, n, n, n, n, n, n)
	return head + fmt.Sprintf(body, n) + fmt.Sprintf(" a_%d; })", n)
}
