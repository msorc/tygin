package main

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

// A task is a directory tasks/NAME with
//
//	task.json   this struct
//	prompt.md   what the agent is told
//	start/      files the agent starts with (optional)
//	grade/      behaviour.tgn, contract.tgn, cases/X.{args,in,out}, files/ (each optional)
//	solution/   a reference solution, which must pass every grader
//	wrong/      a solution that verifies but must fail contract.tgn
type task struct {
	Name    string   `json:"-"`
	Kind    string   `json:"kind"`                        // text, cli, json, collections, files, tasks, tcp, repair, proof
	File    string   `json:"file"`                        // the file the agent writes
	HeldOut bool     `json:"held_out,omitempty"`          // not to be used for tuning
	Go      bool     `json:"go,omitempty"`                // graded by cases only, so the Go control can run it
	Allow   []string `json:"allow,omitempty"`             // kinds in audit.go that the task permits
	NoCheck bool     `json:"no_runtime_checks,omitempty"` // a remaining runtime check fails the audit
	dir     string
}

func (t *task) path(elem ...string) string {
	return filepath.Join(append([]string{t.dir}, elem...)...)
}

// loadTasks reads the named tasks of dir, or all of them. The names
// @tuning and @heldout stand for the two parts of the suite.
func loadTasks(dir string, names []string) ([]*task, error) {
	files, err := filepath.Glob(filepath.Join(dir, "*", "task.json"))
	if err != nil {
		return nil, err
	}
	var tasks []*task
	known := map[string]bool{"@tuning": true, "@heldout": true}
	for _, f := range files {
		b, err := os.ReadFile(f)
		if err != nil {
			return nil, err
		}
		t := &task{dir: filepath.Dir(f)}
		t.Name = filepath.Base(t.dir)
		if err := json.Unmarshal(b, t); err != nil {
			return nil, fmt.Errorf("%s: %w", f, err)
		}
		known[t.Name] = true
		part := "@tuning"
		if t.HeldOut {
			part = "@heldout"
		}
		if len(names) == 0 || slices.Contains(names, t.Name) || slices.Contains(names, part) {
			tasks = append(tasks, t)
		}
	}
	for _, n := range names {
		if !known[n] {
			return nil, fmt.Errorf("no task %q in %s", n, dir)
		}
	}
	return tasks, nil
}

// rules ends every Tygin prompt; the Go control does not get it.
const rules = `
The file must pass ` + "`tygin check`" + `. Do not use ` + "`trusted`, `assume`, `axiom`, `extern`, `overflow off`" + `
or ` + "`overflow warn`" + `.
`

// prompt gives the text for the agent. For the Go control the language and
// the file name are replaced, and nothing else.
func (t *task) prompt(lang string) (string, error) {
	b, err := os.ReadFile(t.path("prompt.md"))
	if err != nil {
		return "", err
	}
	if lang == "go" {
		return strings.NewReplacer("Tygin", "Go", t.File, t.file(lang)).Replace(string(b)), nil
	}
	return string(b) + rules, nil
}

// file is the name of the file the agent writes.
func (t *task) file(lang string) string {
	if lang == "go" {
		return strings.TrimSuffix(t.File, ".tgn") + ".go"
	}
	return t.File
}

// hasFile tells whether the task has the given file or directory.
func (t *task) hasFile(elem ...string) bool {
	_, err := os.Stat(t.path(elem...))
	return err == nil
}
