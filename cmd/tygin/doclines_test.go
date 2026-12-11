package main

import (
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
)

// TestDocLineRefs checks the `dir/file.tgn:N` references in the Markdown
// files: the file exists and has a line N, and for the note form
// `'name' (dir/file.tgn:N)` that line mentions `name`.
func TestDocLineRefs(t *testing.T) {
	root := filepath.Join("..", "..")
	ref := regexp.MustCompile(`(?:'([A-Za-z0-9_.]+)' \()?\b((?:std|examples|apps|tests)/[A-Za-z0-9_./-]+\.tgn):(\d+)`)
	var files []string
	for _, top := range []string{"README.md", "DESIGN.md", "ROADMAP.md", "CLAUDE.md", "docs", ".claude/skills/tygin"} {
		filepath.WalkDir(filepath.Join(root, top), func(path string, d fs.DirEntry, err error) error {
			if err == nil && !d.IsDir() && strings.HasSuffix(path, ".md") {
				files = append(files, path)
			}
			return nil
		})
	}
	for _, f := range files {
		src, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		for _, m := range ref.FindAllStringSubmatch(string(src), -1) {
			n, _ := strconv.Atoi(m[3])
			data, err := os.ReadFile(filepath.Join(root, m[2]))
			if err != nil {
				t.Errorf("%s: %s:%d: file does not exist", f, m[2], n)
				continue
			}
			lines := strings.Split(string(data), "\n")
			if n < 1 || n > len(lines) {
				t.Errorf("%s: %s:%d: the file has %d lines", f, m[2], n, len(lines))
				continue
			}
			if name := m[1]; name != "" {
				short := name[strings.LastIndex(name, ".")+1:]
				if !strings.Contains(lines[n-1], short) {
					t.Errorf("%s: '%s' (%s:%d): line is %q", f, name, m[2], n, strings.TrimSpace(lines[n-1]))
				}
			}
		}
	}
}
