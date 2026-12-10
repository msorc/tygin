// Package syntax contains the lexer, AST and parser for Tygin.
package syntax

import (
	"fmt"

	"github.com/misha/tygin/internal/diag"
)

type Kind int

const (
	EOF Kind = iota
	Ident
	IntLit
	StrLit
	Keyword
	Punct
)

type Token struct {
	Kind Kind
	Text string
	Pos  diag.Pos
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
	"assert": true, "int": true, "bool": true, "unit": true, "nat": true, "arr": true,
	"str": true, "type": true, "impl": true, "enum": true, "match": true, "where": true,
	"var": true, "while": true, "invariant": true, "forall": true, "exists": true, "spec": true, "spawn": true,
}

var puncts = []string{
	"==>", "::", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", ":=",
	"(", ")", "{", "}", "[", "]", ",", ":", ";", "=", "<", ">",
	"+", "-", "*", "/", "%", "!", "&", ".",
}

// Lex splits src into tokens. Comments are // to end of line and /* */.
func Lex(src string) ([]Token, *diag.Error) {
	var toks []Token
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
		if c == '/' && i+1 < len(src) && src[i+1] == '/' {
			for i < len(src) && src[i] != '\n' {
				adv(1)
			}
			continue
		}
		if c == '/' && i+1 < len(src) && src[i+1] == '*' {
			start := diag.Pos{Line: line, Col: col}
			adv(2)
			for i+1 < len(src) && !(src[i] == '*' && src[i+1] == '/') {
				adv(1)
			}
			if i+1 >= len(src) {
				return nil, diag.Errorf(start, "unterminated block comment")
			}
			adv(2)
			continue
		}
		pos := diag.Pos{Line: line, Col: col}
		switch {
		case isLetter(c):
			j := i
			for j < len(src) && (isLetter(src[j]) || isDigit(src[j])) {
				j++
			}
			word := src[i:j]
			k := Ident
			if keywords[word] {
				k = Keyword
			}
			toks = append(toks, Token{k, word, pos})
			adv(j - i)
		case isDigit(c):
			j := i
			for j < len(src) && (isDigit(src[j]) || src[j] == '_') {
				j++
			}
			text := ""
			for _, ch := range src[i:j] {
				if ch != '_' {
					text += string(ch)
				}
			}
			toks = append(toks, Token{IntLit, text, pos})
			adv(j - i)
		case c == '"':
			j := i + 1
			s := []byte{}
			for j < len(src) && src[j] != '"' {
				if src[j] == '\n' {
					return nil, diag.Errorf(pos, "unterminated string literal")
				}
				if src[j] == '\\' && j+1 < len(src) {
					switch src[j+1] {
					case 'n':
						s = append(s, '\n')
					case 't':
						s = append(s, '\t')
					case '"':
						s = append(s, '"')
					case '\\':
						s = append(s, '\\')
					default:
						return nil, diag.Errorf(pos, "unknown escape \\%c", src[j+1])
					}
					j += 2
					continue
				}
				s = append(s, src[j])
				j++
			}
			if j >= len(src) {
				return nil, diag.Errorf(pos, "unterminated string literal")
			}
			toks = append(toks, Token{StrLit, string(s), pos})
			adv(j + 1 - i)
		default:
			matched := false
			for _, p := range puncts {
				if len(src)-i >= len(p) && src[i:i+len(p)] == p {
					toks = append(toks, Token{Punct, p, pos})
					adv(len(p))
					matched = true
					break
				}
			}
			if !matched {
				return nil, diag.Errorf(pos, "unexpected character %q", c)
			}
		}
	}
	toks = append(toks, Token{EOF, "", diag.Pos{Line: line, Col: col}})
	return toks, nil
}

func isLetter(c byte) bool {
	return c == '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
}
func isDigit(c byte) bool { return c >= '0' && c <= '9' }
