package main

import (
	"bytes"
	"context"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"time"
)

// A grader runs the hidden parts of a task against a solution.
type grader struct {
	tygin   string        // absolute path of the compiler
	sandbox bool          // run commands in bubblewrap: solutions are written by a model
	timeout time.Duration // of each command
}

// grades is the outcome for one solution. Failed maps each failed part
// (check, behaviour, contract, audit) to its first message.
type grades struct {
	Parts  []string          `json:"parts"`
	Failed map[string]string `json:"failed"`
	// The check or the contract passed only after a retry: see verify.
	Slow bool `json:"slow,omitempty"`
	// What the files use of two features that are meant to save work: the
	// number of derive Json items and of multi-line (triple-quoted) strings.
	Derives   int `json:"derives,omitempty"`
	Multiline int `json:"multiline,omitempty"`
	auditResult
}

func (g grades) pass() bool { return len(g.Failed) == 0 }

// grade copies the solution in src and the hidden files into a new
// directory and runs every part the task has.
func (g *grader) grade(t *task, lang, src string) (grades, error) {
	r := grades{Failed: map[string]string{}}
	dir, err := os.MkdirTemp("", "ws")
	if err != nil {
		return r, err
	}
	defer os.RemoveAll(dir)
	part := func(name, failure string) {
		r.Parts = append(r.Parts, name)
		if failure != "" {
			r.Failed[name] = failure
		}
	}
	file := t.file(lang)
	if err := copySources(src, dir, filepath.Ext(file)); err != nil {
		return r, err
	}
	files := append([]string{file}, t.Files...)
	for _, f := range files {
		if _, err := os.Stat(filepath.Join(dir, f)); err != nil {
			part("check", "no file "+f)
			return r, nil
		}
	}

	if lang == "go" {
		out := g.run(dir, nil, "", "go", "build", "-o", "prog", file)
		part("check", out.failure())
		part("behaviour", g.cases(t, dir, out.code == 0))
		return r, nil
	}

	r.Derives, r.Multiline = countUses(dir, files)
	failure := ""
	for _, f := range files {
		if failure == "" {
			failure = r.verify(g, dir, f)
		}
	}
	part("check", failure)
	if t.hasFile("grade", "cases") {
		built := g.run(dir, nil, "", g.tygin, "build", "--no-color", "-o", "prog", file)
		part("behaviour", g.cases(t, dir, built.code == 0))
	}
	for _, name := range []string{"behaviour", "contract"} {
		f := name + ".tgn"
		if !t.hasFile("grade", f) {
			continue
		}
		if err := copyFile(t.path("grade", f), filepath.Join(dir, f)); err != nil {
			return r, err
		}
		if name == "contract" {
			part(name, r.verify(g, dir, f))
		} else {
			part(name, g.run(dir, nil, "", g.tygin, "test", "--no-color", f).failure())
		}
	}
	r.auditResult, err = g.audit(dir, files...)
	var bad []string
	for _, e := range r.Escapes {
		if kind, _, _ := strings.Cut(e, ":"); !slices.Contains(t.Allow, kind) {
			bad = append(bad, e)
		}
	}
	if t.NoCheck && r.Runtime > 0 {
		bad = append(bad, fmt.Sprintf("%d runtime checks left", r.Runtime))
	}
	if err != nil {
		bad = append(bad, err.Error())
	}
	part("audit", strings.Join(bad, ", "))
	return r, nil
}

// verify runs 'tygin check' and gives the first error, or "". Whether a proof
// that needs most of the solver's 5 seconds passes depends on how busy the
// machine is, and the agent saw it pass: after a timeout it gets two more
// tries. What was proved is in the cache, so they go on from there.
func (r *grades) verify(g *grader, dir, file string) string {
	for try := 1; ; try++ {
		out := g.run(dir, nil, "", g.tygin, "check", "--no-color", file)
		if out.code == 0 || try == 3 || !strings.Contains(out.all(), "the solver ran out of time") {
			r.Slow = r.Slow || out.code == 0 && try > 1
			return out.failure()
		}
	}
}

// cases runs the built program once per grade/cases/X.out: X.in is its
// input, X.args its arguments (one a line). The files of grade/files are in
// its directory. It gives the first difference, or "".
func (g *grader) cases(t *task, dir string, built bool) string {
	if !built {
		return "does not build"
	}
	if t.hasFile("grade", "files") {
		if err := os.CopyFS(dir, os.DirFS(t.path("grade", "files"))); err != nil {
			return err.Error()
		}
	}
	outs, err := filepath.Glob(t.path("grade", "cases", "*.out"))
	if err != nil || len(outs) == 0 {
		return "the task has no cases"
	}
	for _, f := range outs {
		base := strings.TrimSuffix(f, ".out")
		want, err := os.ReadFile(f)
		if err != nil {
			return err.Error()
		}
		in, err := os.ReadFile(base + ".in")
		if err != nil {
			return err.Error()
		}
		var args []string
		if b, err := os.ReadFile(base + ".args"); err == nil {
			for l := range strings.Lines(string(b)) {
				args = append(args, strings.TrimSuffix(l, "\n"))
			}
		}
		out := g.run(dir, nil, string(in), filepath.Join(dir, "prog"), args...)
		name := filepath.Base(base)
		if out.code != 0 {
			return fmt.Sprintf("case %s: exit %d: %s", name, out.code, firstLine(out.stderr))
		}
		if out.stdout != string(want) {
			return fmt.Sprintf("case %s: %s", name, firstDiff(out.stdout, string(want)))
		}
	}
	return ""
}

func firstDiff(got, want string) string {
	g, w := strings.Split(got, "\n"), strings.Split(want, "\n")
	for i := 0; ; i++ {
		if i == len(g) || i == len(w) {
			return fmt.Sprintf("%d lines, want %d", len(g), len(w))
		}
		if g[i] != w[i] {
			return fmt.Sprintf("line %d: got %.80q, want %.80q", i+1, g[i], w[i])
		}
	}
}

// output is what a command did; code is -1 if it did not exit by itself.
type output struct {
	stdout, stderr string
	code           int
}

func (o output) all() string { return o.stdout + o.stderr }

// failure is "" for exit status 0, and otherwise the line that tells most.
func (o output) failure() string {
	if o.code == 0 {
		return ""
	}
	for l := range strings.Lines(o.all()) {
		if strings.Contains(l, "error:") || strings.HasPrefix(l, "FAIL") || strings.HasPrefix(l, "tygin:") || strings.Contains(l, ".go:") {
			return strings.TrimSpace(l)
		}
	}
	return fmt.Sprintf("exit %d: %s", o.code, firstLine(o.all()))
}

// run runs a command in dir with a small environment.
func (g *grader) run(dir string, env []string, stdin, name string, args ...string) output {
	ctx, cancel := context.WithTimeout(context.Background(), g.timeout)
	defer cancel()
	env = append([]string{"PATH=/usr/local/bin:/usr/bin:/bin", "HOME=" + dir, "TMPDIR=" + dir, "LANG=C.UTF-8",
		"GOCACHE=" + filepath.Join(dir, ".gocache"), "GOTOOLCHAIN=local", "GOPROXY=off"}, env...)
	if g.sandbox {
		args = append([]string{"--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/home", "--tmpfs", "/tmp",
			"--bind", dir, dir, "--ro-bind", g.tygin, g.tygin, "--unshare-all", "--die-with-parent", "--chdir", dir, name}, args...)
		name = "bwrap"
	} else {
		// The caller's PATH finds z3 and cc, and its proof cache saves time.
		env = append(env, "PATH="+os.Getenv("PATH"))
		if c, err := os.UserCacheDir(); err == nil && os.Getenv("TYGIN_CACHE") == "" {
			env = append(env, "XDG_CACHE_HOME="+c)
		}
		for _, k := range []string{"TYGIN_CACHE", "TYGIN_SMT", "CC"} {
			if v, ok := os.LookupEnv(k); ok {
				env = append(env, k+"="+v)
			}
		}
	}
	cmd := exec.CommandContext(ctx, name, args...)
	cmd.Dir, cmd.Env, cmd.Stdin = dir, env, strings.NewReader(stdin)
	cmd.WaitDelay = 5 * time.Second
	var out, errs bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &errs
	err := cmd.Run()
	o := output{out.String(), errs.String(), cmd.ProcessState.ExitCode()}
	if err != nil && o.code <= 0 {
		o.code = -1
		o.stderr += "\nerror: " + err.Error()
		if ctx.Err() != nil {
			o.stderr = fmt.Sprintf("error: timed out after %s", g.timeout)
		}
	}
	return o
}

// copySources copies the regular files of src with the given extension, and
// the directories they are in, over those of dst. Names with a dot in front
// (the agent's .claude) are left out, and so are links.
func copySources(src, dst, ext string) error {
	return filepath.WalkDir(src, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(src, p)
		if err != nil {
			return err
		}
		switch {
		case rel == ".":
			return nil
		case d.IsDir() && strings.HasPrefix(d.Name(), "."):
			return filepath.SkipDir
		case !d.Type().IsRegular() || filepath.Ext(p) != ext:
			return nil
		}
		if err := os.MkdirAll(filepath.Join(dst, filepath.Dir(rel)), 0o755); err != nil {
			return err
		}
		return copyFile(p, filepath.Join(dst, rel))
	})
}

func copyFile(src, dst string) error {
	b, err := os.ReadFile(src)
	if err != nil {
		return err
	}
	return os.WriteFile(dst, b, 0o644)
}

var deriveJSON = regexp.MustCompile(`(?m)^\s*derive\b[^\n;{]*\bJson\b`)

// countUses counts the derive Json items and the triple-quoted strings of
// the files (each pair of triple quotes is one string).
func countUses(dir string, files []string) (derives, multiline int) {
	for _, f := range files {
		b, err := os.ReadFile(filepath.Join(dir, f))
		if err != nil {
			continue
		}
		derives += len(deriveJSON.FindAll(b, -1))
		multiline += strings.Count(string(b), `"""`) / 2
	}
	return
}
