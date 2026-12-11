// Command site builds the Tygin web site from the Markdown in docs/.
//
//	go run ./site            # writes site/dist
//	go run ./site -serve :8080
package main

import (
	"embed"
	"encoding/json"
	"flag"
	"fmt"
	"html/template"
	"io/fs"
	"log"
	"net/http"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"time"
)

//go:embed static/* page.html landing.html
var assets embed.FS

type page struct {
	Src      string // repository path of the Markdown, e.g. docs/language/arrays.md
	Out      string // output path, e.g. docs/language/arrays.html
	Title    string
	NavTitle string
	Body     template.HTML
	TOC      []heading
	Sections []section
}

type navGroup struct {
	Title string
	Items []*page
}

type view struct {
	Page       *page
	Root       string // relative prefix to the site root
	Nav        []navGroup
	Prev, Next *page
	Built      string
	Landing    template.HTML // landing page only
	Taste      template.HTML
	Intro      template.HTML
}

func main() {
	repo := flag.String("repo", ".", "repository root")
	out := flag.String("out", "site/dist", "output directory")
	serve := flag.String("serve", "", "serve the built site on this address (e.g. :8080) after building")
	flag.Parse()

	if err := build(*repo, *out); err != nil {
		log.Fatal(err)
	}
	if *serve != "" {
		fmt.Printf("serving %s on http://localhost%s\n", *out, *serve)
		log.Fatal(http.ListenAndServe(*serve, http.FileServer(http.Dir(*out))))
	}
}

func readFile(repo, rel string) string {
	b, err := os.ReadFile(filepath.Join(repo, rel))
	if err != nil {
		log.Fatal(err)
	}
	return string(b)
}

func build(repo, out string) error {
	// 1. collect sources
	var srcs []string
	err := filepath.WalkDir(filepath.Join(repo, "docs"), func(p string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() && strings.HasSuffix(p, ".md") {
			rel, _ := filepath.Rel(repo, p)
			srcs = append(srcs, filepath.ToSlash(rel))
		}
		return err
	})
	if err != nil {
		return err
	}
	sort.Strings(srcs)
	srcs = append(srcs, "DESIGN.md", "ROADMAP.md")

	pages := map[string]*page{}
	for _, s := range srcs {
		pages[s] = &page{Src: s, Out: outPath(s)}
	}

	// 2. render
	sources := map[string]*page{} // example programs the docs link to
	broken := map[string]bool{}
	for _, p := range pages {
		r := &renderer{}
		r.link = func(url string) (string, bool) {
			target, frag, _ := strings.Cut(url, "#")
			if target == "" {
				return "", false
			}
			t := path.Join(path.Dir(p.Src), target)
			q, ok := pages[t]
			if !ok {
				q, ok = sourcePage(repo, t, sources)
			}
			if !ok {
				return "", false
			}
			href := relPath(p.Out, q.Out)
			if frag != "" {
				href += "#" + frag
			}
			return href, true
		}
		p.Body = template.HTML(r.render(readFile(repo, p.Src)))
		for _, h := range r.headings {
			if h.Level == 1 && p.Title == "" {
				p.Title = h.Text
			}
			if h.Level == 2 || h.Level == 3 {
				p.TOC = append(p.TOC, h)
			}
		}
		if p.Title == "" {
			p.Title = p.Src
		}
		p.NavTitle = p.Title
		p.Sections = r.sections
		for _, b := range r.broken {
			broken[p.Src+" -> "+b] = true
		}
	}
	for b := range broken {
		fmt.Fprintln(os.Stderr, "site: link to a file outside the site:", b)
	}

	nav := buildNav(readFile(repo, "docs/README.md"), pages)

	// 3. write
	if err := os.RemoveAll(out); err != nil {
		return err
	}
	if err := copyStatic(out); err != nil {
		return err
	}
	var flat []*page
	for _, g := range nav {
		flat = append(flat, g.Items...)
	}
	built := time.Now().UTC().Format("2006-01-02")
	tpl := template.Must(template.ParseFS(assets, "page.html", "landing.html"))

	for i, p := range flat {
		v := view{Page: p, Root: rootOf(p.Out), Nav: nav, Built: built}
		if i > 0 {
			v.Prev = flat[i-1]
		}
		if i+1 < len(flat) {
			v.Next = flat[i+1]
		}
		if err := write(out, p.Out, tpl, "page.html", v); err != nil {
			return err
		}
	}

	for src, p := range sources {
		body := "<h1>" + template.HTMLEscapeString(src) + "</h1>\n" + codeBlock(map[string]string{".tgn": "tygin"}[path.Ext(src)], readFile(repo, src))
		p.Body = template.HTML(body)
		if err := write(out, p.Out, tpl, "page.html", view{Page: p, Root: rootOf(p.Out), Nav: nav, Built: built}); err != nil {
			return err
		}
	}

	// landing page: the intro and the example come from docs/README.md
	intro, taste := landingParts(readFile(repo, "docs/README.md"), pages["docs/README.md"], pages)
	lp := &page{Out: "index.html", Title: "Tygin"}
	if err := write(out, "index.html", tpl, "landing.html", view{Page: lp, Root: "", Nav: nav, Built: built, Intro: intro, Taste: taste}); err != nil {
		return err
	}

	// search index
	type entry struct {
		URL, Page, Title, Text string
	}
	var idx []entry
	for _, p := range flat {
		for _, s := range p.Sections {
			title := s.Title
			if title == "" {
				title = p.Title
			}
			u := p.Out
			if s.ID != "" {
				u += "#" + s.ID
			}
			idx = append(idx, entry{u, p.Title, title, strings.TrimSpace(s.Text)})
		}
	}
	js, _ := json.Marshal(idx)
	if err := os.WriteFile(filepath.Join(out, "search-index.js"), append([]byte("window.TYGIN_INDEX="), append(js, ';')...), 0o644); err != nil {
		return err
	}
	fmt.Printf("site: %d pages, %d search entries -> %s\n", len(flat)+1, len(idx), out)
	return nil
}

// sourcePage makes a page for a .tgn or .c file of the repository that a doc links to.
func sourcePage(repo, rel string, sources map[string]*page) (*page, bool) {
	if ext := path.Ext(rel); ext != ".tgn" && ext != ".c" {
		return nil, false
	}
	if p, ok := sources[rel]; ok {
		return p, true
	}
	if st, err := os.Stat(filepath.Join(repo, rel)); err != nil || st.IsDir() {
		return nil, false
	}
	p := &page{Src: rel, Out: "src/" + rel + ".html", Title: rel, NavTitle: rel}
	sources[rel] = p
	return p, true
}

func outPath(src string) string {
	switch src {
	case "DESIGN.md":
		return "docs/design.html"
	case "ROADMAP.md":
		return "docs/roadmap.html"
	}
	if path.Base(src) == "README.md" {
		return strings.TrimSuffix(src, "README.md") + "index.html"
	}
	return strings.TrimSuffix(src, ".md") + ".html"
}

func rootOf(out string) string {
	return strings.Repeat("../", strings.Count(out, "/"))
}

func relPath(from, to string) string {
	rel, err := filepath.Rel(path.Dir(from), to)
	if err != nil {
		return to
	}
	return filepath.ToSlash(rel)
}

var reNavLink = regexp.MustCompile(`^\|\s*\[([^\]]+)\]\(([^)]+)\)`)

// buildNav groups pages as docs/README.md does, with the tutorial chapters as
// their own group and any page the index forgot at the end.
func buildNav(readme string, pages map[string]*page) []navGroup {
	used := map[string]bool{}
	take := func(src string) *page {
		p := pages[src]
		if p == nil || used[src] {
			return nil
		}
		used[src] = true
		return p
	}
	var groups []navGroup
	cur := -1
	for _, l := range strings.Split(readme, "\n") {
		if strings.HasPrefix(l, "### ") {
			groups = append(groups, navGroup{Title: strings.TrimSpace(l[4:])})
			cur = len(groups) - 1
			continue
		}
		if strings.HasPrefix(l, "## ") {
			cur = -1
		}
		m := reNavLink.FindStringSubmatch(l)
		if m == nil || cur < 0 {
			continue
		}
		src := path.Join("docs", strings.SplitN(m[2], "#", 2)[0])
		if strings.HasPrefix(src, "docs/tutorial/") {
			continue // the tutorial has its own group
		}
		if strings.HasPrefix(m[2], "../") {
			src = strings.TrimPrefix(m[2], "../")
		}
		if p := take(src); p != nil {
			p.NavTitle = m[1]
			groups[cur].Items = append(groups[cur].Items, p)
		}
	}
	var tut []*page
	if p := take("docs/tutorial/README.md"); p != nil {
		p.NavTitle = "Introduction"
		tut = append(tut, p)
	}
	var chapters []string
	for s := range pages {
		if strings.HasPrefix(s, "docs/tutorial/") && s != "docs/tutorial/README.md" {
			chapters = append(chapters, s)
		}
	}
	sort.Strings(chapters)
	for _, s := range chapters {
		if p := take(s); p != nil {
			tut = append(tut, p)
		}
	}
	var out []navGroup
	for _, g := range groups {
		if len(g.Items) == 0 {
			continue
		}
		out = append(out, g)
		if g.Title == "Start here" {
			out = append(out, navGroup{Title: "Tutorial", Items: tut})
		}
	}
	if len(out) == 0 || out[0].Title != "Start here" {
		out = append([]navGroup{{Title: "Tutorial", Items: tut}}, out...)
	}
	var more []*page
	var rest []string
	for s := range pages {
		if !used[s] && s != "docs/README.md" {
			rest = append(rest, s)
		}
	}
	sort.Strings(rest)
	for _, s := range rest {
		more = append(more, take(s))
		if s != "DESIGN.md" && s != "ROADMAP.md" {
			fmt.Fprintln(os.Stderr, "site: page not listed in docs/README.md:", s)
		}
	}
	if len(more) > 0 {
		out = append(out, navGroup{Title: "Design and plans", Items: more})
	}
	// the docs index leads the first group
	if idx := pages["docs/README.md"]; idx != nil {
		idx.NavTitle = "Documentation index"
		out[0].Items = append([]*page{idx}, out[0].Items...)
	}
	return out
}

// landingParts takes the intro paragraph and the "A taste" example from the docs index.
func landingParts(readme string, idx *page, pages map[string]*page) (template.HTML, template.HTML) {
	var intro []string
	lines := strings.Split(readme, "\n")
	for i := 1; i < len(lines) && len(intro) < 40; i++ {
		if strings.HasPrefix(lines[i], "**Start here") {
			break
		}
		intro = append(intro, lines[i])
	}
	r := &renderer{link: func(url string) (string, bool) {
		t, _, _ := strings.Cut(url, "#")
		q, ok := pages[path.Join("docs", t)]
		if !ok {
			return "", false
		}
		return q.Out, true
	}}
	introHTML := r.render(strings.Join(intro, "\n"))
	taste := ""
	if _, after, ok := strings.Cut(readme, "## A taste"); ok {
		if _, code, ok := strings.Cut(after, "```tygin\n"); ok {
			code, _, _ = strings.Cut(code, "```")
			taste = codeBlock("tygin", strings.TrimRight(code, "\n"))
		}
	}
	return template.HTML(introHTML), template.HTML(taste)
}

func write(out, rel string, t *template.Template, name string, v view) error {
	dst := filepath.Join(out, filepath.FromSlash(rel))
	if err := os.MkdirAll(filepath.Dir(dst), 0o755); err != nil {
		return err
	}
	f, err := os.Create(dst)
	if err != nil {
		return err
	}
	defer f.Close()
	return t.ExecuteTemplate(f, name, v)
}

func copyStatic(out string) error {
	return fs.WalkDir(assets, "static", func(p string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		b, err := assets.ReadFile(p)
		if err != nil {
			return err
		}
		dst := filepath.Join(out, strings.TrimPrefix(p, "static/"))
		if err := os.MkdirAll(filepath.Dir(dst), 0o755); err != nil {
			return err
		}
		return os.WriteFile(dst, b, 0o644)
	})
}
