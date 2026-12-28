// Package syntax contains the lexer, AST and parser for Tygin.
package syntax

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/msorc/tygin/internal/diag"
)

type Kind int

const (
	EOF Kind = iota
	Ident
	IntLit
	StrLit
	FloatLit
	FmtLit // f"...": Text is the source between the quotes
	Keyword
	Punct
)

type Token struct {
	Kind Kind
	Text string
	Pos  diag.Pos
	// Raw is the source spelling of a number literal written with '_'
	// (Text has the underscores removed), or of a literal between """
	// quotes (the formatter keeps that form); empty otherwise.
	Raw string
	// End is the position of the last character of a literal between
	// """ quotes (it may be on a later line than Pos); zero otherwise.
	End diag.Pos
	// Segs maps the bytes of Text of a FmtLit between """ quotes to
	// the source, one entry for each line of the literal.
	Segs []Seg
}

// Seg says that byte Off of a token's Text stands at Pos in the source,
// and the bytes after it up to the next Seg stand on the same line.
type Seg struct {
	Off int
	Pos diag.Pos
}

// At is the source position of byte i of the Text of a FmtLit.
func (t Token) At(i int) diag.Pos {
	if len(t.Segs) == 0 {
		q := t.Pos
		q.Col += 2 + i
		return q
	}
	s := t.Segs[0]
	for _, g := range t.Segs {
		if g.Off > i {
			break
		}
		s = g
	}
	s.Pos.Col += i - s.Off
	return s.Pos
}

// endLine is the line the token ends on.
func (t Token) endLine() int {
	if t.End.Line > 0 {
		return t.End.Line
	}
	return t.Pos.Line
}

func (t Token) String() string {
	switch t.Kind {
	case EOF:
		return "end of file"
	case StrLit:
		return fmt.Sprintf("string %q", t.Text)
	}
	return fmt.Sprintf("'%s'", t.Text)
}

var keywords = map[string]bool{
	"fn": true, "lemma": true, "axiom": true, "let": true, "if": true, "else": true,
	"true": true, "false": true, "requires": true, "ensures": true, "decreases": true,
	"assert": true, "assume": true, "int": true, "bool": true, "nat": true, "arr": true,
	"str": true, "float": true, "type": true, "impl": true, "enum": true, "match": true, "where": true,
	"var": true, "while": true, "invariant": true, "forall": true, "exists": true, "spec": true, "spawn": true,
	"import": true, "break": true, "continue": true, "select": true, "for": true, "extern": true,
	"pub": true,
}

var puncts = []string{
	"<==>", "==>", "::", "->", "..", "=>", "==", "!=", ">>>", "<<", ">>", "<=", ">=", "&&", "||", ":=",
	"(", ")", "{", "}", "[", "]", ",", ":", ";", "=", "<", ">",
	"+", "-", "*", "/", "%", "!", "&", ".", "?", "|", "^", "~",
}

// Comment is a source comment. The checker ignores comments; tools such
// as the formatter keep them. Text includes the delimiters.
type Comment struct {
	Pos, End diag.Pos // first and last character
	Text     string
	// Trailing is set when a token comes before the comment on its line.
	Trailing bool
}

// Lex splits src into tokens. Comments are // to end of line and /* */.
func Lex(src string) ([]Token, *diag.Error) {
	toks, _, err := LexFile("", src)
	return toks, err
}

// LexFile is Lex for a named file: every position carries file, and the
// comments are returned too.
func LexFile(file, src string) ([]Token, []Comment, *diag.Error) {
	var toks []Token
	var comments []Comment
	line, col := 1, 1
	i := 0
	adv := func(n int) {
		for k := 0; k < n; k++ {
			if src[i] == '\n' {
				line++
				col = 1
			} else {
				col++
			}
			i++
		}
	}
	for i < len(src) {
		c := src[i]
		if c == ' ' || c == '\t' || c == '\r' || c == '\n' {
			adv(1)
			continue
		}
		trailing := len(toks) > 0 && toks[len(toks)-1].endLine() == line
		if c == '/' && i+1 < len(src) && src[i+1] == '/' {
			start, from := diag.Pos{Line: line, Col: col, File: file}, i
			for i < len(src) && src[i] != '\n' {
				adv(1)
			}
			text := strings.TrimRight(src[from:i], " \t\r")
			end := diag.Pos{Line: start.Line, Col: start.Col + len(text) - 1, File: file}
			comments = append(comments, Comment{Pos: start, End: end, Text: text, Trailing: trailing})
			continue
		}
		if c == '/' && i+1 < len(src) && src[i+1] == '*' {
			start, from := diag.Pos{Line: line, Col: col, File: file}, i
			adv(2)
			for i+1 < len(src) && !(src[i] == '*' && src[i+1] == '/') {
				adv(1)
			}
			if i+1 >= len(src) {
				return nil, nil, diag.Errorf(start, "unterminated block comment")
			}
			adv(1)
			end := diag.Pos{Line: line, Col: col, File: file}
			adv(1)
			comments = append(comments, Comment{Pos: start, End: end, Text: src[from:i], Trailing: trailing})
			continue
		}
		pos := diag.Pos{Line: line, Col: col, File: file}
		switch {
		case isLetter(c):
			j := i
			for j < len(src) && (isLetter(src[j]) || isDigit(src[j])) {
				j++
			}
			word := src[i:j]
			if word == "f" && strings.HasPrefix(src[j:], `"""`) {
				b, err := lexBlock(src, j, pos, true)
				if err != nil {
					return nil, nil, err
				}
				toks = append(toks, Token{Kind: FmtLit, Text: b.text, Pos: pos, Raw: src[i:b.end], End: b.last, Segs: b.segs})
				adv(b.end - i)
				continue
			}
			if word == "f" && j < len(src) && src[j] == '"' {
				end, err := scanFmt(src, j+1, pos)
				if err != nil {
					return nil, nil, err
				}
				if strings.IndexByte(src[j+1:end], 0) >= 0 {
					return nil, nil, zeroByte(pos)
				}
				toks = append(toks, Token{Kind: FmtLit, Text: src[j+1 : end], Pos: pos})
				adv(end + 1 - i)
				continue
			}
			k := Ident
			if keywords[word] {
				k = Keyword
			}
			toks = append(toks, Token{Kind: k, Text: word, Pos: pos})
			adv(j - i)
		case c == '0' && i+1 < len(src) && (src[i+1] == 'x' || src[i+1] == 'b' || src[i+1] == 'o'):
			// 0xff, 0o644, 0b1010 (with '_' allowed): Text is the decimal
			// value, Raw the spelling, which the formatter keeps.
			base, j := 16, i+2
			switch src[i+1] {
			case 'b':
				base = 2
			case 'o':
				base = 8
			}
			digit := func(ch byte) bool {
				if base == 2 {
					return ch == '0' || ch == '1'
				}
				if base == 8 {
					return ch >= '0' && ch <= '7'
				}
				return isDigit(ch) || ch >= 'a' && ch <= 'f' || ch >= 'A' && ch <= 'F'
			}
			for j < len(src) && (digit(src[j]) || src[j] == '_') {
				j++
			}
			if j < len(src) && (isLetter(src[j]) || isDigit(src[j])) || j == i+2 {
				end := j
				if end < len(src) {
					end++
				}
				return nil, nil, diag.Errorf(pos, "malformed number %q", src[i:end])
			}
			v, err := strconv.ParseUint(strings.ReplaceAll(src[i+2:j], "_", ""), base, 64)
			if err != nil {
				return nil, nil, diag.Errorf(pos, "integer literal %s out of range (the largest u64 is 0xffff_ffff_ffff_ffff); write a larger i128 as a product", src[i:j])
			}
			toks = append(toks, Token{Kind: IntLit, Text: strconv.FormatUint(v, 10), Pos: pos, Raw: src[i:j]})
			adv(j - i)
		case isDigit(c):
			j := i
			digits := func() {
				for j < len(src) && (isDigit(src[j]) || src[j] == '_') {
					j++
				}
			}
			digits()
			kind := IntLit
			if n := len(toks); n > 0 && toks[n-1].Kind == Punct && toks[n-1].Text == "." && toks[n-1].Pos.Line == line && toks[n-1].Pos.Col == col-1 {
				// A part of a tuple after '.': an integer only, so
				// 't.0.1.2' is a path, not 't.(0.1).2'.
				toks = append(toks, Token{Kind: IntLit, Text: src[i:j], Pos: pos})
				adv(j - i)
				continue
			}
			// A fraction needs a digit after the '.', so '0..n' stays a
			// range and 'v.f' never follows a number.
			if j+1 < len(src) && src[j] == '.' && isDigit(src[j+1]) {
				kind = FloatLit
				j++
				digits()
			}
			if j < len(src) && (src[j] == 'e' || src[j] == 'E') {
				k := j + 1
				if k < len(src) && (src[k] == '+' || src[k] == '-') {
					k++
				}
				if k < len(src) && isDigit(src[k]) {
					kind = FloatLit
					j = k
					digits()
				}
			}
			// An f32 literal: 1.5f32, 2f32, 1e-3f32.
			if strings.HasPrefix(src[j:], "f32") && (j+3 == len(src) || !isLetter(src[j+3]) && !isDigit(src[j+3])) {
				kind = FloatLit
				j += 3
			}
			if j < len(src) && (isLetter(src[j]) || src[j] == '.' && j+1 < len(src) && isDigit(src[j+1])) {
				ex := diag.Errorf(pos, "malformed number %q", src[i:j+1])
				if src[j] == 'f' {
					ex.Note("the only suffix is f32, for an f32 literal: 1.5f32 (a float literal has none)")
				}
				return nil, nil, ex
			}
			text := ""
			for _, ch := range src[i:j] {
				if ch != '_' {
					text += string(ch)
				}
			}
			tok := Token{Kind: kind, Text: text, Pos: pos}
			if raw := src[i:j]; raw != text {
				tok.Raw = raw
			}
			toks = append(toks, tok)
			adv(j - i)
		case c == '"' && strings.HasPrefix(src[i:], `"""`):
			b, err := lexBlock(src, i, pos, false)
			if err != nil {
				return nil, nil, err
			}
			toks = append(toks, Token{Kind: StrLit, Text: b.text, Pos: pos, Raw: src[i:b.end], End: b.last})
			adv(b.end - i)
		case c == '"':
			j := i + 1
			s := []byte{}
			for j < len(src) && src[j] != '"' {
				if src[j] == '\n' {
					return nil, nil, unterminated(pos)
				}
				if src[j] == '\\' && j+1 < len(src) {
					c, ok := unescape(src[j+1])
					if !ok {
						return nil, nil, badEscape(pos, src[j+1], false)
					}
					s = append(s, c)
					j += 2
					continue
				}
				if src[j] == 0 {
					return nil, nil, zeroByte(pos)
				}
				s = append(s, src[j])
				j++
			}
			if j >= len(src) {
				return nil, nil, unterminated(pos)
			}
			toks = append(toks, Token{Kind: StrLit, Text: string(s), Pos: pos})
			adv(j + 1 - i)
		default:
			matched := false
			for _, p := range puncts {
				if len(src)-i >= len(p) && src[i:i+len(p)] == p {
					toks = append(toks, Token{Kind: Punct, Text: p, Pos: pos})
					adv(len(p))
					matched = true
					break
				}
			}
			if !matched {
				ex := diag.Errorf(pos, "unexpected character %q", c)
				if c == '`' {
					ex.Note("%s", blockNote)
				}
				return nil, nil, ex
			}
		}
	}
	toks = append(toks, Token{Kind: EOF, Pos: diag.Pos{Line: line, Col: col, File: file}})
	return toks, comments, nil
}

const blockNote = `a text over several lines goes between """ quotes, the closing ones alone on their line: """<newline>  text<newline>  """ (see docs/language/text-and-files.md)`

func unterminated(pos diag.Pos) *diag.Error {
	return diag.Errorf(pos, "unterminated string literal").
		Note(`a "..." string ends on its line; %s`, blockNote)
}

// unescape is the byte that '\c' stands for in a str or f-text literal.
func unescape(c byte) (byte, bool) {
	switch c {
	case 'n':
		return '\n', true
	case 't':
		return '\t', true
	case 'r':
		return '\r', true
	case '"', '\\':
		return c, true
	}
	return 0, false
}

// A str is a C string: text_of and print measure it with strlen, so a
// zero byte would make it shorter than the checker knows it to be.
const noZero = "a str ends at its first zero byte, as in C: for data with zero bytes fill an arr(u8) and convert it with bytes_to_text"

func zeroByte(pos diag.Pos) *diag.Error {
	return diag.Errorf(pos, "a zero byte in a string literal").Note("%s", noZero)
}

// badEscape is the error for '\c' in a str literal, or in an f-text.
func badEscape(pos diag.Pos, c byte, ftext bool) *diag.Error {
	e := diag.Errorf(pos, "unknown escape \\%c", c)
	switch c {
	case '0':
		return e.Note("%s", noZero)
	case '{', '}':
		if ftext {
			return e.Note("in an f-text, '%c%c' is one literal '%c': f\"{{x: {1}}}\" is {x: 1}", c, c, c)
		}
		return e.Note("a str has no holes: write '%c' alone (only an f-text doubles it: '%c%c')", c, c, c)
	case 'x', 'u', 'U':
		return e.Note("write the character itself: a literal holds any UTF-8 text; for a byte by its number, append_byte(t, 27)")
	}
	return e.Note(`the escapes are \n \t \r \" \\`)
}

func isLetter(c byte) bool {
	return c == '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
}
func isDigit(c byte) bool { return c >= '0' && c <= '9' }
