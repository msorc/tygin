package syntax

import (
	"strings"

	"github.com/msorc/tygin/internal/diag"
)

// Interpolated texts: f"total: {n} items, mean {m:.2}".
//
// The lexer makes one FmtLit token (the source between the quotes). The
// parser turns it into a CallE named FmtName whose Args are the holes'
// expressions and whose Fmt lists the literal pieces and the holes in
// order, so every pass that walks call arguments sees the holes.

// FmtName is the name of the CallE that stands for an f-text.
const FmtName = "$fmt"

// FmtPart is a literal piece (Lit, already unescaped) or a hole (Hole;
// its expression is the next unused argument, Spec the text after ':').
// Src is the hole's expression as written: the formatter falls back to it
// when it cannot print the expression on one line, as a hole must be, or
// when the hole holds a comment (Comment).
type FmtPart struct {
	Lit     string
	Hole    bool
	Spec    string
	Src     string
	Comment bool
}

// holeEnd is the index of the '}' that closes the hole opened at src[i]
// ('{'), or -1. Braces nest and a string inside the hole may hold quotes
// and braces; a hole stays on one line.
func holeEnd(src string, i int) int {
	depth := 0
	for ; i < len(src); i++ {
		switch src[i] {
		case '\n':
			return -1
		case '"':
			for i++; i < len(src) && src[i] != '"' && src[i] != '\n'; i++ {
				if src[i] == '\\' {
					i++
				}
			}
			if i >= len(src) || src[i] != '"' {
				return -1
			}
		case '{':
			depth++
		case '}':
			depth--
			if depth == 0 {
				return i
			}
		}
	}
	return -1
}

// scanFmt finds the closing quote of an f"..." literal whose content
// starts at i. '{{' and '}}' are literal braces.
func scanFmt(src string, i int, pos diag.Pos) (int, *diag.Error) {
	for i < len(src) {
		c := src[i]
		switch {
		case c == '\\':
			i += 2
		case c == '"':
			return i, nil
		case c == '\n':
			return 0, diag.Errorf(pos, "unterminated f-text literal")
		case (c == '{' || c == '}') && i+1 < len(src) && src[i+1] == c:
			i += 2
		case c == '{':
			e := holeEnd(src, i)
			if e < 0 {
				return 0, diag.Errorf(pos, "unterminated '{' in f-text literal").
					Note("a hole is '{expr}' and closes on the same line; write '{{' for a literal '{'")
			}
			i = e + 1
		default:
			i++
		}
	}
	return 0, diag.Errorf(pos, "unterminated f-text literal")
}

// ValidFmtSpec tells whether s is a format spec: an optional '<', a
// width and a '.' precision, at least one of them present after '<'.
func ValidFmtSpec(s string) bool {
	s = strings.TrimPrefix(s, "<")
	w := 0
	for w < len(s) && isDigit(s[w]) {
		w++
	}
	rest := s[w:]
	if rest == "" {
		return w > 0
	}
	if rest[0] != '.' || len(rest) == 1 {
		return false
	}
	for i := 1; i < len(rest); i++ {
		if !isDigit(rest[i]) {
			return false
		}
	}
	return true
}

// fmtLit builds the CallE for an f-text token.
func (p *parser) fmtLit(t Token) Expr {
	raw := t.Text
	at := t.At
	fail := func(i int, note, format string, args ...any) {
		e := diag.Errorf(at(i), format, args...)
		if note != "" {
			e.Note("%s", note)
		}
		panic(bail{e})
	}
	call := &CallE{Node: Node{Pos: t.Pos}, Name: FmtName}
	var lit strings.Builder
	flush := func() {
		if lit.Len() > 0 {
			call.Fmt = append(call.Fmt, FmtPart{Lit: lit.String()})
			lit.Reset()
		}
	}
	for i := 0; i < len(raw); {
		c := raw[i]
		switch {
		case c == '\\':
			b, ok := unescape(raw[i+1])
			if !ok {
				panic(bail{badEscape(at(i), raw[i+1], true)})
			}
			lit.WriteByte(b)
			i += 2
		case c == '{' && i+1 < len(raw) && raw[i+1] == '{':
			lit.WriteByte('{')
			i += 2
		case c == '}' && i+1 < len(raw) && raw[i+1] == '}':
			lit.WriteByte('}')
			i += 2
		case c == '}':
			fail(i, "write '}}' for a literal '}'", "single '}' in f-text literal")
		case c == '{':
			end := holeEnd(raw, i)
			body := raw[i+1 : end]
			spec := ""
			if k := specColon(body); k >= 0 {
				body, spec = body[:k], strings.TrimSpace(body[k+1:])
				if !ValidFmtSpec(spec) {
					note := "a spec is an optional width and .precision, like :5, :<5 or :.2"
					if strings.HasPrefix(strings.TrimSpace(body), `"`) { // f"""{"id": {n}}"""
						note = `for JSON or other text with braces, write '{{' and '}}' for the literal ones: {{"id": {n}}}`
					}
					fail(i, note, "bad format spec ':%s'", spec)
				}
			}
			lead := len(body) - len(strings.TrimLeft(body, " \t"))
			body = strings.TrimSpace(body)
			if body == "" {
				fail(i, "write an expression, or '{{' for a literal '{'", "empty hole in f-text literal")
			}
			flush()
			e, comment := p.holeExpr(body, at(i+1+lead))
			call.Fmt = append(call.Fmt, FmtPart{Hole: true, Spec: spec, Src: body, Comment: comment})
			call.Args = append(call.Args, e)
			i = end + 1
		default:
			lit.WriteByte(c)
			i++
		}
	}
	flush()
	return call
}

// specColon is the index of the ':' that starts a spec in a hole's text:
// the last one outside brackets and strings (-1 if none).
func specColon(s string) int {
	depth, k := 0, -1
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '"':
			for i++; i < len(s) && s[i] != '"'; i++ {
				if s[i] == '\\' {
					i++
				}
			}
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		case ':':
			if i+1 < len(s) && s[i+1] == ':' {
				i++
			} else if depth == 0 {
				k = i
			}
		}
	}
	return k
}

// holeExpr parses the expression text of a hole that starts at pos, and
// tells whether it holds a comment.
func (p *parser) holeExpr(text string, pos diag.Pos) (Expr, bool) {
	toks, comments, err := LexFile(pos.File, text)
	if err != nil {
		err.Pos = shiftPos(err.Pos, pos)
		panic(bail{err})
	}
	for i := range toks {
		toks[i].Pos = shiftPos(toks[i].Pos, pos)
	}
	if len(p.aliases) > 0 {
		toks = qualifyToks(toks, p.aliases)
	}
	sp := &parser{toks: toks, lay: p.lay, aliases: p.aliases}
	e := sp.expr()
	if sp.peek().Kind != EOF {
		sp.fail(sp.peek(), "unexpected %s in an f-text hole", sp.peek())
	}
	return e, len(comments) > 0
}

// shiftPos maps a position inside a hole's text (line 1) to the file.
func shiftPos(q, base diag.Pos) diag.Pos {
	q.Line = base.Line
	q.Col += base.Col - 1
	q.File = base.File
	return q
}
