// Evals measures how well an LLM agent writes Tygin. Run it through
// evals/run.sh; evals/README.md describes it.
package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"time"

	"github.com/msorc/tygin/internal/static"
)

func main() {
	dir := os.Getenv("EVALS_DIR")
	if dir == "" {
		dir = "evals"
	}
	args := os.Args[1:]
	var err error
	switch {
	case len(args) > 0 && args[0] == "selftest":
		err = selftest(dir, args[1:])
	case len(args) > 0 && args[0] == "report":
		err = reportCommand(args[1:])
	case len(args) > 0 && args[0] == "rescan":
		err = rescan(args[1:])
	case len(args) == 0:
		// Sessions cost money: do not start them by accident.
		err = errors.New("say what to run, like 'run.sh -model claude-haiku-5-5 -n 1 @easy' (evals/README.md)")
	default:
		err = runCommand(dir, args)
	}
	if errors.Is(err, flag.ErrHelp) {
		os.Exit(2)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, "evals:", err)
		os.Exit(1)
	}
}

// record is the JSON file of one run.
type record struct {
	Task    string  `json:"task"`
	Lang    string  `json:"lang"`
	Tier    string  `json:"tier"` // not in records from before there were tiers: easy
	HeldOut bool    `json:"held_out"`
	Run     int     `json:"run"`
	Commit  string  `json:"commit"` // of tygin, with "-dirty" for local changes
	Started string  `json:"started"`
	Grades  *grades `json:"grades"` // null if the session failed
	session
}

func (r *record) name() string {
	return fmt.Sprintf("%s.%s.%d", r.Task, r.Lang, r.Run)
}

func runCommand(dir string, args []string) error {
	fs := flag.NewFlagSet("run.sh", flag.ContinueOnError)
	runs := fs.Int("n", 3, "runs per task")
	jobs := fs.Int("j", 4, "sessions at a time")
	model := fs.String("model", "", "model for claude --model (default: the CLI's)")
	outDir := fs.String("out", "", "results directory; runs already in it are kept (default evals/results/TIME-COMMIT, with -go for the control)")
	control := fs.String("std-control", "", "'go': run the Go control instead, on the tasks that have one")
	timeout := fs.Duration("timeout", 0, "limit for one session (default 20m, for hard tasks 45m)")
	claude := fs.String("claude", "claude", "the Claude Code command")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if *runs < 1 || *jobs < 1 {
		return errors.New("-n and -j must be at least 1")
	}
	lang := "tygin"
	switch *control {
	case "":
	case "go":
		lang = "go"
	default:
		return fmt.Errorf("-std-control %s: only 'go' exists", *control)
	}
	names := fs.Args()
	if len(names) == 0 {
		names = []string{"@hard"}
		if lang == "go" {
			names = nil // the tasks that have a control are easy ones
		}
	}
	tasks, err := loadTasks(filepath.Join(dir, "tasks"), names)
	if err != nil {
		return err
	}
	repo, err := filepath.Abs(filepath.Dir(dir))
	if err != nil {
		return err
	}
	home, err := os.UserHomeDir()
	if err != nil {
		return err
	}
	hidden, err := hiddenDirs(repo, home)
	if err != nil {
		return err
	}
	for _, p := range []string{"bwrap", "socat", *claude} {
		if _, err := exec.LookPath(p); err != nil {
			return err
		}
	}
	if _, err := os.Stat("/usr/bin/cc"); err != nil { // the home directory is hidden
		return err
	}
	if _, err := static.FindSolver(); err != nil { // copied into each workspace
		return err
	}
	commit, err := gitCommit(repo)
	if err != nil {
		return err
	}
	if *outDir == "" {
		*outDir = filepath.Join(dir, "results", time.Now().Format("20060102-1504")+"-"+commit)
		if lang != "tygin" {
			*outDir += "-" + lang
		}
	}
	if old, err := readResults(*outDir); err == nil && old.lang != lang {
		return fmt.Errorf("%s has runs in the other language: use a directory for each", *outDir)
	}
	if err := os.MkdirAll(*outDir, 0o755); err != nil {
		return err
	}
	tygin, cleanup, err := buildTygin(repo)
	if err != nil {
		return err
	}
	defer cleanup()

	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()
	g := &grader{tygin: tygin, sandbox: true, timeout: 2 * time.Minute}
	slots := make(chan struct{}, *jobs)
	var wg sync.WaitGroup
	var mu sync.Mutex
	var firstErr error
	for i := range *runs * len(tasks) { // every task once, then again
		t := tasks[i%len(tasks)]
		if lang == "go" && !t.Go {
			continue
		}
		r := &record{Task: t.Name, Lang: lang, Tier: t.Tier, HeldOut: t.HeldOut, Run: i/len(tasks) + 1, Commit: commit}
		if old, err := readRecord(filepath.Join(*outDir, r.name()+".json")); err == nil && old.Status == "ok" {
			continue
		}
		limit := *timeout
		if limit == 0 {
			limit = 20 * time.Minute
			if t.Tier == "hard" {
				limit = 45 * time.Minute
			}
		}
		slots <- struct{}{}
		if ctx.Err() != nil {
			break
		}
		wg.Add(1)
		go func() {
			defer func() { <-slots; wg.Done() }()
			err := runOne(ctx, r, t, g, *claude, *model, filepath.Join(dir, "..", ".claude", "skills", "tygin"), hidden, limit, *outDir)
			mu.Lock()
			defer mu.Unlock()
			if err != nil {
				if firstErr == nil {
					firstErr = err
				}
				return
			}
			fmt.Fprintf(os.Stderr, "%-28s %s\n", r.name(), r.outcome())
		}()
	}
	wg.Wait()
	if firstErr != nil {
		return firstErr
	}
	if ctx.Err() != nil {
		return errors.New("interrupted; run again with -out " + *outDir + " to go on")
	}
	fmt.Println("results in", *outDir)
	return report(os.Stdout, *outDir)
}

// runOne runs one session, grades what it wrote, and stores the record, the
// transcript and the solution in out.
func runOne(ctx context.Context, r *record, t *task, g *grader, claude, model, skill string, hidden []string, timeout time.Duration, out string) error {
	prompt, err := t.prompt(r.Lang)
	if err != nil {
		return err
	}
	w, err := newWorkspace(t, r.Lang, skill, g.tygin)
	if err != nil {
		return err
	}
	defer w.remove()
	base := filepath.Join(out, r.name())
	transcript, err := os.Create(base + ".jsonl")
	if err != nil {
		return err
	}
	defer transcript.Close()
	r.Started = time.Now().UTC().Format(time.RFC3339)
	r.session = runSession(ctx, w, claude, model, prompt, hidden, timeout, transcript)
	if ctx.Err() != nil {
		return nil // interrupted: no record
	}
	for _, file := range append([]string{t.file(r.Lang)}, t.Files...) {
		saved := base + "." + file
		if r.Lang == "go" {
			saved += ".txt" // not a package of this module
		}
		if err := copyFile(filepath.Join(w.work(), file), saved); err != nil && !errors.Is(err, os.ErrNotExist) {
			return err
		}
	}
	if r.Status == "ok" {
		gr, err := g.grade(t, r.Lang, w.work())
		if err != nil {
			return err
		}
		r.Grades = &gr
	}
	return r.write(base + ".json")
}

func (r *record) write(file string) error {
	b, err := json.MarshalIndent(r, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(file, append(b, '\n'), 0o644)
}

// rescan reads the transcripts of a results directory again and updates
// what the records have from them, for records written before a measure
// was added. The grades stay.
func rescan(args []string) error {
	if len(args) != 1 {
		return errors.New("usage: run.sh rescan DIR")
	}
	files, err := filepath.Glob(filepath.Join(args[0], "*.json"))
	if err != nil {
		return err
	}
	for _, f := range files {
		r, err := readRecord(f)
		if err != nil {
			return err
		}
		transcript, err := os.Open(strings.TrimSuffix(f, ".json") + ".jsonl")
		if err != nil {
			return err
		}
		s := parseSession(transcript)
		transcript.Close()
		s.Status, s.Error, s.WallSeconds = r.Status, r.Error, r.WallSeconds
		r.session = s
		if err := r.write(f); err != nil {
			return err
		}
	}
	fmt.Println(len(files), "records updated")
	return nil
}

func gitCommit(repo string) (string, error) {
	rev, err := exec.Command("git", "-C", repo, "rev-parse", "--short", "HEAD").Output()
	if err != nil {
		return "", fmt.Errorf("git rev-parse: %w", err)
	}
	// Only what the agent gets counts: the compiler, std and the skill.
	dirty, err := exec.Command("git", "-C", repo, "status", "--porcelain", "--", "cmd", "internal", "std", ".claude/skills").Output()
	if err != nil {
		return "", fmt.Errorf("git status: %w", err)
	}
	c := strings.TrimSpace(string(rev))
	if len(dirty) > 0 {
		c += "-dirty"
	}
	return c, nil
}

// buildTygin builds the compiler without source paths in it.
func buildTygin(repo string) (bin string, cleanup func(), err error) {
	dir, err := os.MkdirTemp("", "ws")
	if err != nil {
		return "", nil, err
	}
	cleanup = func() { os.RemoveAll(dir) }
	bin = filepath.Join(dir, "tygin")
	cmd := exec.Command("go", "build", "-trimpath", "-o", bin, "./cmd/tygin")
	cmd.Dir, cmd.Stderr = repo, os.Stderr
	if err := cmd.Run(); err != nil {
		cleanup()
		return "", nil, fmt.Errorf("building tygin: %w", err)
	}
	return bin, cleanup, nil
}

// selftest grades, offline, what the outcome is known for: each reference
// solution must pass, and an empty program, the starter files and wrong/
// must not. It prints one line per task and a total.
func selftest(dir string, names []string) error {
	tasks, err := loadTasks(filepath.Join(dir, "tasks"), names)
	if err != nil {
		return err
	}
	tygin, err := filepath.Abs(filepath.Join(dir, "..", "tygin"))
	if err != nil {
		return err
	}
	if bin := os.Getenv("TYGIN_BIN"); bin != "" {
		if tygin, err = filepath.Abs(bin); err != nil {
			return err
		}
	}
	g := &grader{tygin: tygin, timeout: 5 * time.Minute}
	problems := make([][]string, len(tasks))
	slots := make(chan struct{}, max(1, runtime.NumCPU()/4))
	var wg sync.WaitGroup
	for i, t := range tasks {
		wg.Add(1)
		go func() {
			slots <- struct{}{}
			defer func() { <-slots; wg.Done() }()
			problems[i] = g.selftestTask(t)
		}()
	}
	wg.Wait()
	failed := 0
	for i, t := range tasks {
		if len(problems[i]) == 0 {
			fmt.Println("ok", t.Name)
			continue
		}
		failed++
		fmt.Println("FAIL", t.Name)
		for _, p := range problems[i] {
			fmt.Println("  " + p)
		}
	}
	fmt.Printf("%d passed, %d failed\n", len(tasks)-failed, failed)
	if failed > 0 {
		return errors.New("the graders or reference solutions need a fix")
	}
	return nil
}

func (g *grader) selftestTask(t *task) (problems []string) {
	gradeDir := func(src string) grades {
		r, err := g.grade(t, "tygin", src)
		if err != nil {
			problems = append(problems, err.Error())
		}
		return r
	}
	if _, err := t.prompt("tygin"); err != nil {
		problems = append(problems, err.Error())
	}
	// The solution is laid over the starter files, and wrong/ over both.
	over, err := os.MkdirTemp("", "ws")
	if err != nil {
		return append(problems, err.Error())
	}
	defer os.RemoveAll(over)
	overlay := func(src string) {
		if err := copySources(src, over, ".tgn"); err != nil {
			problems = append(problems, err.Error())
		}
	}
	if t.hasFile("start") {
		overlay(t.path("start"))
	}
	overlay(t.path("solution"))
	for part, why := range gradeDir(over).Failed {
		problems = append(problems, fmt.Sprintf("solution/ fails %s: %s", part, why))
	}
	if t.hasFile("start") && gradeDir(t.path("start")).pass() {
		problems = append(problems, "start/ passes already")
	}
	if t.hasFile("grade", "cases") {
		dir, err := os.MkdirTemp("", "ws")
		if err != nil {
			return append(problems, err.Error())
		}
		defer os.RemoveAll(dir)
		for _, f := range append([]string{t.File}, t.Files...) {
			if err := os.WriteFile(filepath.Join(dir, f), []byte("fn main() {}\n"), 0o644); err != nil {
				return append(problems, err.Error())
			}
		}
		if gradeDir(dir).Failed["behaviour"] == "" {
			problems = append(problems, "an empty program passes the cases")
		}
	}
	if t.hasFile("grade", "contract.tgn") {
		overlay(t.path("wrong"))
		r := gradeDir(over)
		if why := r.Failed["check"]; why != "" {
			problems = append(problems, "wrong/ must verify: "+why)
		}
		if r.Failed["contract"] == "" {
			problems = append(problems, "wrong/ passes the contract")
		}
	}
	return problems
}
