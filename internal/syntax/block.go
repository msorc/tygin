package syntax

import (
	"strconv"
	"strings"

	"github.com/msorc/tygin/internal/diag"
)

// Literals between triple quotes: """...""" and f"""...""".
//
// On one line the value is the text between the quotes. Over several
// lines the opening quotes end their line and the closing ones stand
// alone on theirs; the value is the lines between them joined by line
// breaks, without the whitespace that comes before the closing quotes.
// Escapes are the ones of "..." and are replaced after that whitespace
// is removed, so an escape never counts as indentation. A '\' at the
// end of a line joins it with the next one.

// block is a lexed literal between triple quotes.
type block struct {
	text string // the value, with its escapes (and holes of an f-text) still written
	segs []Seg  // where the bytes of text stand in the source
	last diag.Pos
	end  int // index in the source after the closing quotes
}

// lexBlock lexes the literal whose opening quotes are at src[q:]; pos is
// the position of its first character (the 'f' of an f-text). For a str
// (not an f-text) the escapes of text are replaced.
func lexBlock(src string, q int, pos diag.Pos, ftext bool) (block, *diag.Error) {
	var b block
	qpos := pos
	if ftext {
		qpos.Col++
	}
	// The closing quotes: a run of three or more quotes outside an
	// escape; the last three close, the others are text.
	closeAt := -1
	for k := q + 3; k < len(src); {
		switch src[k] {
		case '\\':
			k += 2
		case '"':
			r := 0
			for k+r < len(src) && src[k+r] == '"' {
				r++
			}
			if r >= 3 {
				closeAt = k + r - 3
				k = len(src)
			} else {
				k += r
			}
		default:
			k++
		}
	}
	if closeAt < 0 {
		what := "string literal"
		if ftext {
			what = "f-text literal"
		}
		return b, diag.Errorf(pos, "unterminated %s", what).
			Note(`a literal that opens with """ ends with the next run of three quotes; to hold """ itself write \"""`)
	}
	b.end = closeAt + 3
	body := src[q+3 : closeAt]
	if strings.IndexByte(body, 0) >= 0 {
		return b, zeroByte(pos)
	}
	if !strings.Contains(body, "\n") {
		b.text = body
		b.segs = []Seg{{0, diag.Pos{Line: qpos.Line, Col: qpos.Col + 3, File: pos.File}}}
		b.last = diag.Pos{Line: qpos.Line, Col: qpos.Col + 3 + len(body) + 2, File: pos.File}
	} else if err := lexLines(&b, body, qpos); err != nil {
		return b, err
	}
	if ftext {
		if err := checkFmt(b.text, func(i int) diag.Pos { return Token{Segs: b.segs}.At(i) }); err != nil {
			return b, err
		}
		return b, nil
	}
	s, err := unescapeAll(b.text, func(i int) diag.Pos { return Token{Segs: b.segs}.At(i) })
	b.text = s
	return b, err
}

// lexLines turns the lines of a literal over several lines into its text.
func lexLines(b *block, body string, qpos diag.Pos) *diag.Error {
	lines := strings.Split(body, "\n")
	for i, l := range lines {
		lines[i] = strings.TrimSuffix(l, "\r")
	}
	at := func(n, col int) diag.Pos { return diag.Pos{Line: qpos.Line + n, Col: col, File: qpos.File} }
	if strings.Trim(lines[0], " \t") != "" {
		return diag.Errorf(at(0, qpos.Col+3+len(lines[0])-len(strings.TrimLeft(lines[0], " \t"))), "text after the opening quotes of a literal over several lines").
			Note(`the opening """ ends its line: start the text on the next line, or close the literal on this one`)
	}
	n := len(lines) - 1
	indent := lines[n]
	if strings.Trim(indent, " \t") != "" {
		return diag.Errorf(at(n, 1+len(indent)-len(strings.TrimLeft(indent, " \t"))), "text before the closing quotes of a literal over several lines").
			Note(`the closing """ stands alone on its line, and the whitespace before it is removed from every line: put the closing """ on a line of its own, or write the literal on one line`)
	}
	b.last = at(n, len(indent)+3)
	var out strings.Builder
	join := true // the first line follows the opening quotes: no break before it
	for i, l := range lines[1:n] {
		rest := l
		col := len(indent) + 1
		switch {
		case strings.HasPrefix(l, indent):
			rest = l[len(indent):]
		case strings.Trim(l, " \t") == "" && len(l) < len(indent):
			rest, col = "", 1
		default:
			k := 0
			for k < len(l) && k < len(indent) && l[k] == indent[k] {
				k++
			}
			e := diag.Errorf(at(i+1, k+1), "a line of the text is not indented as the closing quotes are")
			note := "every line begins with the whitespace before the closing \"\"\" (%s here), which is not part of the text"
			lead := l[:len(l)-len(strings.TrimLeft(l, " \t"))]
			if strings.Contains(lead, "\t") != strings.Contains(indent, "\t") {
				note += "; a tab is not the same as spaces"
			}
			return e.Note(note, describeIndent(indent))
		}
		if !join {
			out.WriteByte('\n')
		}
		b.segs = append(b.segs, Seg{out.Len(), at(i+1, col)})
		// An odd number of backslashes at the end: the last one joins
		// the line with the next.
		bs := len(rest) - len(strings.TrimRight(rest, `\`))
		join = bs%2 == 1
		if join {
			rest = rest[:len(rest)-1]
		}
		out.WriteString(rest)
	}
	if len(b.segs) == 0 {
		b.segs = []Seg{{0, at(1, 1)}}
	}
	b.text = out.String()
	if strings.IndexByte(b.text, 0) >= 0 {
		return zeroByte(qpos)
	}
	return nil
}

func describeIndent(s string) string {
	if s == "" {
		return "none"
	}
	t := strings.Count(s, "\t")
	sp := len(s) - t
	switch {
	case t == 0:
		return plural(sp, "space")
	case sp == 0:
		return plural(t, "tab")
	}
	return plural(sp, "space") + " and " + plural(t, "tab")
}

func plural(n int, w string) string {
	if n == 1 {
		return "1 " + w
	}
	return strconv.Itoa(n) + " " + w + "s"
}

// unescapeAll replaces the escapes of a str literal's text; at maps a
// byte of s to the source for errors.
func unescapeAll(s string, at func(int) diag.Pos) (string, *diag.Error) {
	if !strings.Contains(s, `\`) {
		return s, nil
	}
	out := make([]byte, 0, len(s))
	for i := 0; i < len(s); i++ {
		if s[i] != '\\' || i+1 >= len(s) {
			out = append(out, s[i])
			continue
		}
		c, ok := unescape(s[i+1])
		if !ok {
			return "", badEscape(at(i), s[i+1], false)
		}
		out = append(out, c)
		i++
	}
	return string(out), nil
}

// checkFmt checks the holes of an f-text's text that may hold line
// breaks: a hole opens and closes on one line.
func checkFmt(s string, at func(int) diag.Pos) *diag.Error {
	for i := 0; i < len(s); {
		c := s[i]
		switch {
		case c == '\\':
			i += 2
		case (c == '{' || c == '}') && i+1 < len(s) && s[i+1] == c:
			i += 2
		case c == '{':
			e := holeEnd(s, i)
			if e < 0 {
				return diag.Errorf(at(i), "unterminated '{' in f-text literal").
					Note("a hole is '{expr}' and closes on the same line; write '{{' for a literal '{'")
			}
			i = e + 1
		default:
			i++
		}
	}
	return nil
}
