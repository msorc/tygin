package main

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"syscall"
	"time"

	"github.com/msorc/tygin/internal/static"
)

// session is what one 'claude -p' run did, from its stream-json output.
type session struct {
	Status      string         `json:"status"` // ok, error (API or CLI failure) or timeout
	Error       string         `json:"error,omitempty"`
	Model       string         `json:"model"`
	CLI         string         `json:"cli"`
	Turns       int            `json:"turns"`
	ToolCalls   map[string]int `json:"tool_calls"`
	Denied      []string       `json:"denied"`       // tool calls that the permissions refused
	Checks      int            `json:"checks"`       // tygin check, run, build, test and bench commands
	CheckErrors []string       `json:"check_errors"` // the first error of each that failed
	FirstOK     *bool          `json:"first_ok"`     // the first of them printed no compiler error; null if there is none
	Tokens      tokens         `json:"tokens"`
	CostUSD     float64        `json:"cost_usd"`
	WallSeconds float64        `json:"wall_seconds"`
}

type tokens struct {
	Input      int `json:"input"`
	CacheRead  int `json:"cache_read"`
	CacheWrite int `json:"cache_write"`
	Output     int `json:"output"`
}

// systemDirs are the top-level directories a session may read: programs,
// libraries and the kernel's. Everything else is hidden from its commands.
var systemDirs = []string{"bin", "sbin", "lib", "lib32", "lib64", "usr", "etc", "opt", "dev", "proc", "sys", "run", "var"}

// hiddenDirs gives the directories to hide, and fails if one of the secret
// paths would still be readable. They are named in the agent's prompt, so
// only top-level directories are given, which say nothing about the rest.
func hiddenDirs(secret ...string) ([]string, error) {
	hidden := []string{"/var/tmp"}
	entries, err := os.ReadDir("/")
	if err != nil {
		return nil, err
	}
	for _, e := range entries {
		if !slices.Contains(systemDirs, e.Name()) && e.IsDir() {
			hidden = append(hidden, "/"+e.Name())
		}
	}
	for _, s := range secret {
		s, err := filepath.EvalSymlinks(s)
		if err != nil {
			return nil, err
		}
		if !slices.ContainsFunc(hidden, func(h string) bool { return strings.HasPrefix(s, h+"/") }) {
			return nil, fmt.Errorf("%s would be readable by the agent: move it below /home", s)
		}
	}
	return hidden, nil
}

// workspace is the directory of one session, outside the repository:
// work/ is the agent's, bin/ has tygin and z3, tmp/ is its TMPDIR.
type workspace struct{ root string }

func (w workspace) work() string { return filepath.Join(w.root, "work") }

// newWorkspace makes the workspace: the starter files and, for Tygin, the
// skill, the compiler and its solver. Its path does not say what it is for.
func newWorkspace(t *task, lang, skill, tygin string) (workspace, error) {
	root, err := os.MkdirTemp("/var/tmp", "ws")
	if err != nil {
		return workspace{}, err
	}
	w := workspace{root}
	err = func() error {
		for _, d := range []string{"work", "bin", "tmp"} {
			if err := os.Mkdir(filepath.Join(root, d), 0o755); err != nil {
				return err
			}
		}
		if t.hasFile("start") {
			if err := os.CopyFS(w.work(), os.DirFS(t.path("start"))); err != nil {
				return err
			}
		}
		if lang == "go" {
			return nil
		}
		if err := os.CopyFS(filepath.Join(w.work(), ".claude", "skills", "tygin"), os.DirFS(skill)); err != nil {
			return err
		}
		// tygin looks for z3 next to itself first. The session's PATH has
		// only /usr/bin, and z3 may be installed anywhere.
		z3, err := static.FindSolver()
		if err != nil {
			return err
		}
		for name, src := range map[string]string{"tygin": tygin, "z3": z3} {
			bin := filepath.Join(root, "bin", name)
			if err := copyFile(src, bin); err != nil {
				return err
			}
			if err := os.Chmod(bin, 0o755); err != nil {
				return err
			}
		}
		return nil
	}()
	if err != nil {
		w.remove()
	}
	return w, err
}

func (w workspace) remove() { os.RemoveAll(w.root) }

// settings gives the CLI's settings for the session: commands run in its OS
// sandbox, which hides the hidden directories except the workspace and has
// no network but loopback, and the file tools work in the workspace only.
// Bash needs its own permission: with the sandbox alone, the CLI would still
// ask about commands it cannot analyse, such as those with $? in them.
// Whatever would ask for permission is denied.
func (w workspace) settings(hidden []string) string {
	b, err := json.Marshal(map[string]any{
		"sandbox": map[string]any{
			"enabled":                  true,
			"failIfUnavailable":        true,
			"autoAllowBashIfSandboxed": true,
			"allowUnsandboxedCommands": false,
			"filesystem": map[string]any{
				"denyRead":   hidden,
				"allowRead":  []string{w.root},
				"allowWrite": []string{filepath.Join(w.root, "tmp")},
			},
			"network": map[string]any{"allowedDomains": []string{}, "allowLocalBinding": true},
		},
		"permissions": map[string]any{
			"defaultMode": "dontAsk",
			"allow":       []string{"Read(/" + w.root + "/**)", "Edit(/" + w.work() + "/**)", "Bash", "Skill"},
			"deny":        []string{"WebFetch", "WebSearch"},
		},
		"autoMemoryEnabled": false,
	})
	if err != nil {
		panic(err)
	}
	return string(b)
}

// passEnv are the caller's variables a session gets: who it runs as and how
// it reaches the API. Nothing else is passed on.
var passEnv = []string{"HOME", "USER", "LOGNAME", "CLAUDE_CONFIG_DIR", "ANTHROPIC_API_KEY", "ANTHROPIC_AUTH_TOKEN", "ANTHROPIC_BASE_URL",
	"CLAUDE_CODE_OAUTH_TOKEN", "HTTPS_PROXY", "HTTP_PROXY", "NO_PROXY"}

func (w workspace) env() []string {
	tmp := filepath.Join(w.root, "tmp")
	env := []string{
		"PATH=" + filepath.Join(w.root, "bin") + ":/usr/bin:/bin",
		"SHELL=/bin/bash", "LANG=C.UTF-8", "TERM=dumb",
		"TMPDIR=" + tmp, "CLAUDE_CODE_TMPDIR=" + tmp, "TYGIN_CACHE=" + filepath.Join(tmp, "proofs"),
		"GOCACHE=" + filepath.Join(tmp, "go-build"), "GOPATH=" + filepath.Join(tmp, "go"), "GOTOOLCHAIN=local", "GOPROXY=off",
		"CLAUDE_CODE_DISABLE_AUTO_MEMORY=1", "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC=1",
		"ENABLE_CLAUDEAI_MCP_SERVERS=false", "DISABLE_AUTOUPDATER=1",
	}
	for _, k := range passEnv {
		if v, ok := os.LookupEnv(k); ok {
			env = append(env, k+"="+v)
		}
	}
	return env
}

// runSession runs claude on the prompt and writes its output to transcript.
func runSession(ctx context.Context, w workspace, claude, model, prompt string, hidden []string, timeout time.Duration, transcript io.Writer) session {
	args := []string{"-p", "--output-format", "stream-json", "--verbose",
		"--setting-sources", "project", "--strict-mcp-config", "--no-chrome", "--no-session-persistence",
		"--permission-mode", "dontAsk", "--tools", "Bash,Read,Edit,Write,Glob,Grep,Skill",
		"--settings", w.settings(hidden)}
	if model != "" {
		args = append(args, "--model", model)
	}
	ctx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, claude, args...)
	cmd.Dir, cmd.Env, cmd.Stdin = w.work(), w.env(), strings.NewReader(prompt)
	// Its own process group, so that a timeout also ends what it started.
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Cancel = func() error { return syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL) }
	cmd.WaitDelay = 5 * time.Second
	var out, errs bytes.Buffer
	cmd.Stdout, cmd.Stderr = io.MultiWriter(&out, transcript), &errs
	start := time.Now()
	err := cmd.Run()
	s := parseSession(&out)
	s.WallSeconds = time.Since(start).Seconds()
	switch {
	case errors.Is(ctx.Err(), context.DeadlineExceeded):
		s.Status, s.Error = "timeout", fmt.Sprintf("no result after %s", timeout)
	case s.Status != "ok" && s.Error == "":
		s.Error = fmt.Sprintf("claude: %v: %s", err, lastLine(errs.String()))
	}
	return s
}

func lastLine(s string) string {
	s = strings.TrimSpace(s)
	return s[strings.LastIndexByte(s, '\n')+1:]
}

// event is the part of a stream-json line that is used here.
type event struct {
	Type       string `json:"type"`
	Subtype    string `json:"subtype"`
	Model      string `json:"model"`
	CLIVersion string `json:"claude_code_version"`
	Message    struct {
		Content json.RawMessage `json:"content"`
	} `json:"message"`
	IsError  bool    `json:"is_error"`
	Result   string  `json:"result"`
	NumTurns int     `json:"num_turns"`
	CostUSD  float64 `json:"total_cost_usd"`
	Usage    struct {
		Input      int `json:"input_tokens"`
		CacheRead  int `json:"cache_read_input_tokens"`
		CacheWrite int `json:"cache_creation_input_tokens"`
		Output     int `json:"output_tokens"`
	} `json:"usage"`
	// Models has the totals of the session: Usage has only those since the
	// last result, and a session with background work has several.
	Models map[string]struct {
		Input      int `json:"inputTokens"`
		CacheRead  int `json:"cacheReadInputTokens"`
		CacheWrite int `json:"cacheCreationInputTokens"`
		Output     int `json:"outputTokens"`
	} `json:"modelUsage"`
	Denials []struct {
		Tool  string          `json:"tool_name"`
		Input json.RawMessage `json:"tool_input"`
	} `json:"permission_denials"`
}

// block is one part of a message: a tool call or its result.
type block struct {
	Type  string `json:"type"`
	ID    string `json:"id"`
	Name  string `json:"name"`
	Input struct {
		Command string `json:"command"`
	} `json:"input"`
	ToolUseID string          `json:"tool_use_id"`
	Content   json.RawMessage `json:"content"`
}

var (
	checkRE = regexp.MustCompile(`\btygin"?\s+(?:-\S+\s+)*(?:check|run|build|test|bench)\b`)
	// The same through a variable: T=/path/to/tygin; $T check x.tgn
	tyginVarRE = regexp.MustCompile(`\b(\w+)=\S*\btygin\b`)
	// The compiler's errors are followed by a place; a program's are not.
	// With -json, an error is an object on a line.
	errorRE = regexp.MustCompile(`(?m)^error: (.*)\n\s+--> |^\{"type":"diagnostic",.*"severity":"error","message":("(?:[^"\\]|\\.)*")`)
)

// countChecks counts the commands in a shell script that check a program.
func countChecks(script string) int {
	for _, m := range tyginVarRE.FindAllStringSubmatch(script, -1) {
		script = strings.NewReplacer("${"+m[1]+"}", "tygin", "$"+m[1]+" ", "tygin ", "$"+m[1]+`"`, `tygin"`).Replace(script)
	}
	return len(checkRE.FindAllString(script, -1))
}

// firstError finds the first compiler error in what a command printed.
func firstError(text string) (msg string, ok bool) {
	m := errorRE.FindStringSubmatch(text)
	if m == nil {
		return "", false
	}
	if m[2] == "" {
		return m[1], true
	}
	if json.Unmarshal([]byte(m[2]), &msg) != nil {
		msg = m[2]
	}
	return msg, true
}

// parseSession reads a transcript. The status is "error" unless it ends
// with a result that is not an error.
func parseSession(r io.Reader) session {
	s := session{Status: "error", ToolCalls: map[string]int{}}
	checks := map[string]bool{} // ids of the Bash calls that run the compiler
	in := bufio.NewReader(r)
	for {
		line, err := in.ReadBytes('\n')
		var e event
		if json.Unmarshal(line, &e) == nil {
			s.add(e, checks)
		}
		if err != nil {
			return s
		}
	}
}

func (s *session) add(e event, checks map[string]bool) {
	var blocks []block
	_ = json.Unmarshal(e.Message.Content, &blocks) // a plain string has no calls
	switch e.Type {
	case "system":
		if e.Subtype == "init" {
			s.Model, s.CLI = e.Model, e.CLIVersion
		}
	case "assistant":
		for _, b := range blocks {
			if b.Type != "tool_use" {
				continue
			}
			s.ToolCalls[b.Name]++
			if n := countChecks(b.Input.Command); n > 0 {
				s.Checks += n
				checks[b.ID] = true
			}
		}
	case "user":
		for _, b := range blocks {
			if b.Type == "tool_result" && checks[b.ToolUseID] {
				msg, failed := firstError(resultText(b.Content))
				if failed {
					s.CheckErrors = append(s.CheckErrors, msg)
				}
				if s.FirstOK == nil {
					ok := !failed
					s.FirstOK = &ok
				}
			}
		}
	case "result":
		s.Turns, s.CostUSD = e.NumTurns, e.CostUSD
		for _, d := range e.Denials {
			s.Denied = append(s.Denied, d.Tool+" "+string(d.Input))
		}
		s.Tokens = tokens{e.Usage.Input, e.Usage.CacheRead, e.Usage.CacheWrite, e.Usage.Output}
		if len(e.Models) > 0 {
			s.Tokens = tokens{}
		}
		for _, m := range e.Models {
			s.Tokens.Input += m.Input
			s.Tokens.CacheRead += m.CacheRead
			s.Tokens.CacheWrite += m.CacheWrite
			s.Tokens.Output += m.Output
		}
		if e.IsError || e.Subtype != "success" {
			s.Error = strings.TrimSpace(e.Subtype + ": " + firstLine(e.Result))
		} else {
			s.Status = "ok"
		}
	}
}

// resultText gives a tool result's text: a string, or a list of text blocks.
func resultText(raw json.RawMessage) string {
	var s string
	if json.Unmarshal(raw, &s) == nil {
		return s
	}
	var parts []struct {
		Text string `json:"text"`
	}
	_ = json.Unmarshal(raw, &parts) // other shapes have no text
	for _, p := range parts {
		s += p.Text + "\n"
	}
	return s
}
