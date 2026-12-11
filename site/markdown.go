package main

import (
	"html"
	"regexp"
	"strconv"
	"strings"
)

// A small Markdown renderer for exactly the subset the docs use: ATX headings,
// paragraphs, fenced code, tables, nested lists, block quotes, rules, raw
// <details> lines, and inline code, links, strong and emphasis.

type heading struct {
	Level int
	Text  string
	ID    string
}

// section is a heading and the prose under it, for the search index.
type section struct {
	ID, Title, Text string
}

type renderer struct {
	link     func(url string) (href string, ok bool) // rewrites a link target
	headings []heading
	sections []section
	ids      map[string]int
	broken   []string
}

var (
	reFence  = regexp.MustCompile("^\\s{0,3}(`{3,})\\s*([A-Za-z0-9_-]*)\\s*$")
	reHead   = regexp.MustCompile(`^(#{1,6})\s+(.*?)\s*#*\s*$`)
	reHR     = regexp.MustCompile(`^\s{0,3}(-{3,}|\*{3,})\s*$`)
	reMarker = regexp.MustCompile(`^(\s*)([-*+]|\d+[.)])(\s+)(.*)$`)
	reSep    = regexp.MustCompile(`^\s*\|?\s*:?-{2,}:?\s*(\|\s*:?-{2,}:?\s*)*\|?\s*$`)
	reHTML   = regexp.MustCompile(`^\s*</?(details|summary)\b`)
)

func (r *renderer) render(src string) string {
	r.ids = map[string]int{}
	lines := strings.Split(strings.ReplaceAll(src, "\r\n", "\n"), "\n")
	return strings.Join(r.blocks(lines), "\n")
}

func (r *renderer) addText(s string) {
	if len(r.sections) == 0 {
		r.sections = append(r.sections, section{})
	}
	sec := &r.sections[len(r.sections)-1]
	if len(sec.Text) < 1800 {
		sec.Text += plain(s) + " "
	}
}

func indentOf(s string) int {
	n := 0
	for _, c := range s {
		if c == ' ' {
			n++
		} else if c == '\t' {
			n += 4
		} else {
			break
		}
	}
	return n
}

func stripIndent(s string, n int) string {
	i := 0
	for i < len(s) && i < n && s[i] == ' ' {
		i++
	}
	return s[i:]
}

func isBlank(s string) bool { return strings.TrimSpace(s) == "" }

func (r *renderer) startsBlock(l string) bool {
	return reFence.MatchString(l) || reHead.MatchString(l) || reHR.MatchString(l) ||
		strings.HasPrefix(l, ">") || reHTML.MatchString(l) || reMarker.MatchString(l)
}

func (r *renderer) blocks(lines []string) []string {
	var out []string
	for i := 0; i < len(lines); {
		l := lines[i]
		switch {
		case isBlank(l):
			i++
		case reFence.MatchString(l):
			m := reFence.FindStringSubmatch(l)
			fence, lang := m[1], m[2]
			j := i + 1
			var code []string
			for j < len(lines) && !(strings.HasPrefix(strings.TrimSpace(lines[j]), fence) && strings.Trim(strings.TrimSpace(lines[j]), "`") == "") {
				code = append(code, lines[j])
				j++
			}
			out = append(out, codeBlock(lang, strings.Join(code, "\n")))
			i = j + 1
		case reHead.MatchString(l):
			m := reHead.FindStringSubmatch(l)
			lvl, text := len(m[1]), m[2]
			id := r.slug(plain(text))
			r.headings = append(r.headings, heading{lvl, plain(text), id})
			r.sections = append(r.sections, section{ID: id, Title: plain(text)})
			out = append(out, "<h"+strconv.Itoa(lvl)+` id="`+id+`">`+r.inline(text)+
				` <a class="anchor" href="#`+id+`" aria-label="link to this section">&para;</a></h`+strconv.Itoa(lvl)+">")
			i++
		case reHR.MatchString(l):
			out = append(out, "<hr>")
			i++
		case reHTML.MatchString(l):
			out = append(out, strings.TrimSpace(l))
			i++
		case strings.HasPrefix(l, ">"):
			var q []string
			for i < len(lines) && strings.HasPrefix(lines[i], ">") {
				q = append(q, strings.TrimPrefix(strings.TrimPrefix(lines[i], ">"), " "))
				i++
			}
			out = append(out, "<blockquote>\n"+strings.Join(r.blocks(q), "\n")+"\n</blockquote>")
		case strings.HasPrefix(strings.TrimSpace(l), "|") && i+1 < len(lines) && reSep.MatchString(lines[i+1]) && strings.Contains(lines[i+1], "-"):
			j := i + 2
			for j < len(lines) && strings.HasPrefix(strings.TrimSpace(lines[j]), "|") {
				j++
			}
			out = append(out, r.table(lines[i], lines[i+2:j]))
			i = j
		case reMarker.MatchString(l):
			var h string
			h, i = r.list(lines, i)
			out = append(out, h)
		default:
			j := i
			var para []string
			for j < len(lines) && !isBlank(lines[j]) && (j == i || !r.startsBlock(lines[j])) {
				para = append(para, strings.TrimSpace(lines[j]))
				j++
			}
			text := strings.Join(para, " ")
			r.addText(text)
			out = append(out, "<p>"+r.inline(text)+"</p>")
			i = j
		}
	}
	return out
}

func splitRow(l string) []string {
	l = strings.TrimSpace(l)
	l = strings.TrimPrefix(l, "|")
	l = strings.TrimSuffix(l, "|")
	var cells []string
	var cur strings.Builder
	for i := 0; i < len(l); i++ {
		if l[i] == '\\' && i+1 < len(l) && l[i+1] == '|' {
			cur.WriteString(`\|`)
			i++
		} else if l[i] == '|' {
			cells = append(cells, strings.TrimSpace(cur.String()))
			cur.Reset()
		} else {
			cur.WriteByte(l[i])
		}
	}
	return append(cells, strings.TrimSpace(cur.String()))
}

func (r *renderer) table(head string, rows []string) string {
	var b strings.Builder
	b.WriteString("<div class=\"table-wrap\"><table>\n<thead><tr>")
	for _, c := range splitRow(head) {
		b.WriteString("<th>" + r.inline(c) + "</th>")
	}
	b.WriteString("</tr></thead>\n<tbody>\n")
	for _, row := range rows {
		b.WriteString("<tr>")
		for _, c := range splitRow(row) {
			r.addText(c)
			b.WriteString("<td>" + r.inline(c) + "</td>")
		}
		b.WriteString("</tr>\n")
	}
	b.WriteString("</tbody></table></div>")
	return b.String()
}

// list renders the list starting at lines[i] and returns the next line index.
func (r *renderer) list(lines []string, i int) (string, int) {
	first := reMarker.FindStringSubmatch(lines[i])
	base := indentOf(first[1])
	ordered := first[2][0] >= '0' && first[2][0] <= '9'
	tag := "ul"
	start := ""
	if ordered {
		tag = "ol"
		if n, _ := strconv.Atoi(strings.TrimRight(first[2], ".)")); n != 1 {
			start = ` start="` + strconv.Itoa(n) + `"`
		}
	}
	type item struct {
		lines []string
	}
	var items []item
	loose := false
	for i < len(lines) {
		m := reMarker.FindStringSubmatch(lines[i])
		if m == nil || indentOf(m[1]) != base || (m[2][0] >= '0' && m[2][0] <= '9') != ordered {
			break
		}
		content := base + len(m[2]) + len(m[3])
		it := item{lines: []string{m[4]}}
		i++
		for i < len(lines) {
			l := lines[i]
			if isBlank(l) {
				j := i
				for j < len(lines) && isBlank(lines[j]) {
					j++
				}
				if j < len(lines) && indentOf(lines[j]) >= min(content, base+2) {
					for ; i < j; i++ {
						it.lines = append(it.lines, "")
					}
					continue
				}
				break
			}
			if indentOf(l) >= min(content, base+2) {
				it.lines = append(it.lines, stripIndent(l, content))
				i++
				continue
			}
			if r.startsBlock(l) || reHead.MatchString(l) {
				break
			}
			it.lines = append(it.lines, strings.TrimSpace(l)) // lazy continuation
			i++
		}
		items = append(items, it)
		// blank lines between items make the list loose
		j := i
		for j < len(lines) && isBlank(lines[j]) {
			j++
		}
		if j > i && j < len(lines) {
			if m2 := reMarker.FindStringSubmatch(lines[j]); m2 != nil && indentOf(m2[1]) == base {
				loose = true
				i = j
			}
		}
	}
	var b strings.Builder
	b.WriteString("<" + tag + start + ">\n")
	for _, it := range items {
		bl := r.blocks(it.lines)
		for _, l := range it.lines {
			if isBlank(l) {
				loose = true
			}
		}
		if !loose && len(bl) > 0 && strings.HasPrefix(bl[0], "<p>") {
			bl[0] = strings.TrimSuffix(strings.TrimPrefix(bl[0], "<p>"), "</p>")
		}
		b.WriteString("<li>" + strings.Join(bl, "\n") + "</li>\n")
	}
	b.WriteString("</" + tag + ">")
	return b.String(), i
}

// ---- inline ----

func (r *renderer) inline(s string) string {
	var b strings.Builder
	for i := 0; i < len(s); {
		c := s[i]
		switch {
		case c == '\\' && i+1 < len(s) && strings.IndexByte("\\`*_{}[]()#+-.!|<>", s[i+1]) >= 0:
			b.WriteString(html.EscapeString(s[i+1 : i+2]))
			i += 2
		case c == '`':
			n := 0
			for i+n < len(s) && s[i+n] == '`' {
				n++
			}
			end := findRun(s, i+n, n)
			if end < 0 {
				b.WriteString(s[i : i+n])
				i += n
				break
			}
			code := s[i+n : end]
			if len(code) > 2 && code[0] == ' ' && code[len(code)-1] == ' ' {
				code = code[1 : len(code)-1]
			}
			b.WriteString("<code>" + html.EscapeString(strings.ReplaceAll(code, `\|`, "|")) + "</code>")
			i = end + n
		case c == '[':
			if text, url, next, ok := parseLink(s, i); ok {
				b.WriteString(r.linkHTML(text, url))
				i = next
				break
			}
			b.WriteByte('[')
			i++
		case c == '*' && strings.HasPrefix(s[i:], "**"):
			if end := findClose(s, i+2, "**"); end > i+2 {
				b.WriteString("<strong>" + r.inline(s[i+2:end]) + "</strong>")
				i = end + 2
				break
			}
			b.WriteString("**")
			i += 2
		case c == '*':
			prevOK := i == 0 || !isWord(s[i-1])
			if prevOK && i+1 < len(s) && s[i+1] != ' ' {
				if end := findClose(s, i+1, "*"); end > i+1 && s[end-1] != ' ' && (end+1 >= len(s) || !isWord(s[end+1])) {
					b.WriteString("<em>" + r.inline(s[i+1:end]) + "</em>")
					i = end + 1
					break
				}
			}
			b.WriteByte('*')
			i++
		default:
			b.WriteString(html.EscapeString(s[i : i+1]))
			i++
		}
	}
	return b.String()
}

func isWord(c byte) bool {
	return c >= '0' && c <= '9' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c == '_' || c >= 0x80
}

func findRun(s string, from, n int) int {
	for i := from; i < len(s); i++ {
		if s[i] != '`' {
			continue
		}
		k := 0
		for i+k < len(s) && s[i+k] == '`' {
			k++
		}
		if k == n {
			return i
		}
		i += k - 1
	}
	return -1
}

// findClose finds delim at or after from, skipping code spans.
func findClose(s string, from int, delim string) int {
	for i := from; i < len(s); i++ {
		if s[i] == '`' {
			n := 0
			for i+n < len(s) && s[i+n] == '`' {
				n++
			}
			if end := findRun(s, i+n, n); end >= 0 {
				i = end + n - 1
			} else {
				i += n - 1
			}
			continue
		}
		if s[i] == '\\' {
			i++
			continue
		}
		if strings.HasPrefix(s[i:], delim) {
			if delim == "*" && strings.HasPrefix(s[i:], "**") {
				i++
				continue
			}
			return i
		}
	}
	return -1
}

func parseLink(s string, i int) (text, url string, next int, ok bool) {
	depth := 0
	j := i
	for ; j < len(s); j++ {
		switch s[j] {
		case '`':
			n := 0
			for j+n < len(s) && s[j+n] == '`' {
				n++
			}
			if end := findRun(s, j+n, n); end >= 0 {
				j = end + n - 1
			} else {
				j += n - 1
			}
		case '\\':
			j++
		case '[':
			depth++
		case ']':
			depth--
		}
		if depth == 0 {
			break
		}
	}
	if j >= len(s) || depth != 0 || j+1 >= len(s) || s[j+1] != '(' {
		return
	}
	text = s[i+1 : j]
	k, par := j+2, 1
	for ; k < len(s); k++ {
		if s[k] == '(' {
			par++
		} else if s[k] == ')' {
			par--
			if par == 0 {
				break
			}
		}
	}
	if k >= len(s) {
		return
	}
	url = strings.TrimSpace(s[j+2 : k])
	if sp := strings.IndexByte(url, ' '); sp > 0 {
		url = url[:sp]
	}
	return text, url, k + 1, true
}

func (r *renderer) linkHTML(text, url string) string {
	inner := r.inline(text)
	if strings.Contains(url, "://") || strings.HasPrefix(url, "mailto:") {
		return `<a class="ext" href="` + html.EscapeString(url) + `">` + inner + "</a>"
	}
	if strings.HasPrefix(url, "#") {
		return `<a href="` + html.EscapeString(url) + `">` + inner + "</a>"
	}
	if r.link != nil {
		if href, ok := r.link(url); ok {
			return `<a href="` + html.EscapeString(href) + `">` + inner + "</a>"
		}
	}
	r.broken = append(r.broken, url)
	return `<span class="dead" title="` + html.EscapeString(url) + ` (a file in the repository)">` + inner + "</span>"
}

// ---- helpers ----

var rePlain = regexp.MustCompile("`+|\\*\\*|\\\\")

// plain strips inline Markdown for titles and the search index.
func plain(s string) string {
	s = regexp.MustCompile(`\[([^\]]*)\]\([^)]*\)`).ReplaceAllString(s, "$1")
	return strings.TrimSpace(rePlain.ReplaceAllString(s, ""))
}

func (r *renderer) slug(s string) string {
	var b strings.Builder
	for _, c := range strings.ToLower(s) {
		switch {
		case c >= 'a' && c <= 'z', c >= '0' && c <= '9', c == '-', c == '_':
			b.WriteRune(c)
		case c == ' ':
			b.WriteByte('-')
		case c > 127:
			b.WriteRune(c)
		}
	}
	id := b.String()
	if id == "" {
		id = "section"
	}
	n := r.ids[id]
	r.ids[id]++
	if n > 0 {
		id += "-" + strconv.Itoa(n)
	}
	return id
}
