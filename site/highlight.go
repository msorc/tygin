package main

import (
	"html"
	"strings"
)

var keywords = set(`fn let var if else match while for in return enum type impl trait import as pub spec lemma axiom
requires ensures invariant decreases assert assume ghost spawn select break continue extern link const operator test checked
trusted forall exists old where drop rev step true false after closed channel opaque reveal by parallel owns`)

var typeNames = set(`int nat bool str float text file conn listener arr list unit u8 u16 u32 i8 i16 i32
sender receiver Self option maybe vec map set deque hashmap`)

func set(s string) map[string]bool {
	m := map[string]bool{}
	for _, w := range strings.Fields(s) {
		m[w] = true
	}
	return m
}

func codeBlock(lang, code string) string {
	var body string
	switch lang {
	case "tygin":
		body = highlightTygin(code)
	case "text":
		body = highlightText(code)
	default:
		body = html.EscapeString(code)
	}
	label := lang
	if label == "" {
		label = "text"
	}
	return `<div class="code" data-lang="` + html.EscapeString(label) + `"><pre><code>` + body + "</code></pre></div>"
}

func span(class, s string) string {
	return `<span class="` + class + `">` + html.EscapeString(s) + "</span>"
}

// typePos reports whether the identifier at i follows ':' or '->' (a type, not a call).
func typePos(s string, i int) bool {
	t := strings.TrimRight(s[:i], " ")
	return strings.HasSuffix(t, ":") || strings.HasSuffix(t, "->")
}

func isIdentStart(c byte) bool { return c == '_' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' }
func isIdent(c byte) bool      { return isIdentStart(c) || c >= '0' && c <= '9' }

func highlightTygin(s string) string {
	var b strings.Builder
	prev := "" // previous identifier, to colour declared names
	for i := 0; i < len(s); {
		c := s[i]
		switch {
		case strings.HasPrefix(s[i:], "//"):
			j := strings.IndexByte(s[i:], '\n')
			if j < 0 {
				j = len(s) - i
			}
			b.WriteString(span("c", s[i:i+j]))
			i += j
		case strings.HasPrefix(s[i:], "/*"):
			j := strings.Index(s[i+2:], "*/")
			if j < 0 {
				j = len(s) - i - 4
			}
			b.WriteString(span("c", s[i:i+j+4]))
			i += j + 4
		case c == '"' || (c == 'f' && i+1 < len(s) && s[i+1] == '"' && (i == 0 || !isIdent(s[i-1]))):
			j := i + 1
			if c == 'f' {
				j++
			}
			for j < len(s) && s[j] != '"' && s[j] != '\n' {
				if s[j] == '\\' {
					j++
				}
				j++
			}
			if j < len(s) {
				j++
			}
			if j > len(s) {
				j = len(s)
			}
			b.WriteString(span("s", s[i:j]))
			i = j
		case c >= '0' && c <= '9':
			j := i
			for j < len(s) && (isIdent(s[j]) || (s[j] == '.' && j+1 < len(s) && s[j+1] >= '0' && s[j+1] <= '9')) {
				j++
			}
			b.WriteString(span("n", s[i:j]))
			i = j
		case isIdentStart(c):
			j := i
			for j < len(s) && isIdent(s[j]) {
				j++
			}
			w := s[i:j]
			switch {
			case keywords[w]:
				b.WriteString(span("k", w))
			case prev == "fn" || prev == "lemma" || prev == "axiom" || prev == "spec":
				b.WriteString(span("fnname", w))
			case typeNames[w] || prev == "enum" || prev == "type" || prev == "trait":
				b.WriteString(span("t", w))
			case w[0] >= 'A' && w[0] <= 'Z':
				b.WriteString(span("v", w))
			case w == "result" && j < len(s) && s[j] == '[':
				b.WriteString(span("t", w))
			case j < len(s) && s[j] == '(' && !typePos(s, i):
				b.WriteString(span("call", w))
			default:
				b.WriteString(html.EscapeString(w))
			}
			prev = w
			i = j
			continue
		default:
			b.WriteString(html.EscapeString(s[i : i+1]))
			i++
		}
		if c != ' ' {
			prev = ""
		}
	}
	return b.String()
}

// highlightText colours the compiler's diagnostics; other text stays plain.
func highlightText(s string) string {
	lines := strings.Split(s, "\n")
	for i, l := range lines {
		t := strings.TrimSpace(l)
		switch {
		case strings.HasPrefix(l, "error"):
			lines[i] = span("err", l)
		case strings.HasPrefix(l, "warning"):
			lines[i] = span("warn", l)
		case strings.HasPrefix(t, "-->"):
			lines[i] = span("loc", l)
		case strings.HasPrefix(t, "= "):
			lines[i] = span("note", l)
		case strings.HasPrefix(t, "^"):
			lines[i] = span("caret", l)
		default:
			lines[i] = html.EscapeString(l)
		}
	}
	return strings.Join(lines, "\n")
}
