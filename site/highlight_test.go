package main

import (
	"html"
	"strings"
	"testing"
)

// A literal between """ quotes is one string span over its lines, and the
// code after it is highlighted again.
func TestHighlightBlock(t *testing.T) {
	src := "let s = \"\"\"\n  say \"hi\" // not a comment\n  \"\"\"; let t = f\"\"\"a {n}\"\"\"; fn x() {}\n"
	got := highlightTygin(src)
	lit := html.EscapeString("\"\"\"\n  say \"hi\" // not a comment\n  \"\"\"")
	if !strings.Contains(got, `<span class="s">`+lit+`</span>`) {
		t.Errorf("block not one string:\n%s", got)
	}
	if !strings.Contains(got, `<span class="s">`+html.EscapeString(`f"""a {n}"""`)+`</span>`) || !strings.Contains(got, `<span class="k">fn</span>`) {
		t.Errorf("code after a block:\n%s", got)
	}
}
