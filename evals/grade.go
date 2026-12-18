package main

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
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
	if err := copyFile(filepath.Join(src, file), filepath.Join(dir, file)); errors.Is(err, os.ErrNotExist) {
		part("check", "no file "+file)
		return r, nil
	} else if err != nil {
		return r, err
	}

	if lang == "go" {
		out := g.run(dir, nil, "", "go", "build", "-o", "prog", file)
		part("check", out.failure())
		part("behaviour", g.cases(t, dir, out.code == 0))
		return r, nil
	}

	out := g.run(dir, nil, "", g.tygin, "check", "--no-color", file)
	part("check", out.failure())
	if t.hasFile("grade", "cases") {
		built := g.run(dir, nil, "", g.tygin, "build", "--no-color", "-o", "prog", file)
		part("behaviour", g.cases(t, dir, built.code == 0))
	}
	for _, p := range []struct{ name, command string }{{"behaviour", "test"}, {"contract", "check"}} {
		if !t.hasFile("grade", p.name+".tgn") {
			continue
		}
		if err := copyFile(t.path("grade", p.name+".tgn"), filepath.Join(dir, p.name+".tgn")); err != nil {
			return r, err
		}
		part(p.name, g.run(dir, nil, "", g.tygin, p.command, "--no-color", p.name+".tgn").failure())
	}
	r.auditResult, err = g.audit(dir, file)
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

func copyFile(src, dst string) error {
	b, err := os.ReadFile(src)
	if err != nil {
		return err
	}
	return os.WriteFile(dst, b, 0o644)
}
