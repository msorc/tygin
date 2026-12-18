package main

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"
)

func allTasks(t *testing.T) []*task {
	t.Helper()
	tasks, err := loadTasks("tasks", nil)
	if err != nil {
		t.Fatal(err)
	}
	return tasks
}

// The prompts are complete and do not say that the work is measured.
func TestPrompts(t *testing.T) {
	held := 0
	tells := regexp.MustCompile(`(?i)\b(grad(e|er|ing)|evals?|evaluation|hidden|benchmark|reference solution|score[sd]? you)\b`)
	for _, task := range allTasks(t) {
		if task.HeldOut {
			held++
		}
		p, err := task.prompt("tygin")
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(p, "`"+task.File+"`") {
			t.Errorf("%s: the prompt does not name %s", task.Name, task.File)
		}
		if m := tells.FindString(p); m != "" {
			t.Errorf("%s: the prompt says %q", task.Name, m)
		}
		if task.Go {
			p, err := task.prompt("go")
			if err != nil {
				t.Fatal(err)
			}
			if strings.Contains(strings.ToLower(p), "tygin") || strings.Contains(p, ".tgn") || !strings.Contains(p, "`"+task.file("go")+"`") {
				t.Errorf("%s: bad Go prompt:\n%s", task.Name, p)
			}
			if task.hasFile("grade", "behaviour.tgn") || task.hasFile("start") || !task.hasFile("grade", "cases") {
				t.Errorf("%s: the Go control can only run cases", task.Name)
			}
		}
	}
	if held != 5 {
		t.Errorf("%d held-out tasks, want 5", held)
	}
}

// Each escape hatch fails the audit; runtime checks are only counted.
func TestAudit(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil {
		t.Skip("no z3")
	}
	tygin, cleanup, err := buildTygin("..")
	if err != nil {
		t.Fatal(err)
	}
	defer cleanup()
	g := &grader{tygin: tygin, timeout: time.Minute}
	for _, c := range []struct {
		src   string
		kinds []string
		count int
	}{
		{"import \"std/hashmap\"\n\nchecked fn f(a: &arr(int, n)) -> int = a[0] + 1\n", nil, 2},
		{"trusted fn f(x: int) -> (r: int) ensures r > x { assume x < 5; 9 }\n", []string{"trusted", "trusted"}, 0},
		{"overflow off\n\nextern fn f(x: int) -> int = \"abs\"\n", []string{"extern", "overflow"}, 0},
		{"axiom a(x: int) ensures x == 1\n\nfn f(x: int) -> (r: int) ensures r == 1 {\n  a(x);\n  x\n}\n", []string{"axiom"}, 0},
	} {
		dir := t.TempDir()
		if err := os.WriteFile(filepath.Join(dir, "x.tgn"), []byte(c.src), 0o644); err != nil {
			t.Fatal(err)
		}
		r, err := g.audit(dir, "x.tgn")
		if err != nil {
			t.Errorf("%s\n%v", c.src, err)
			continue
		}
		var kinds []string
		for _, e := range r.Escapes {
			kind, _, _ := strings.Cut(e, ":")
			kinds = append(kinds, kind)
		}
		slices.Sort(kinds)
		if !slices.Equal(kinds, c.kinds) || r.Runtime != c.count {
			t.Errorf("%s\ngives %+v", c.src, r)
		}
	}
}

const transcript = `{"type":"system","subtype":"init","model":"claude-x-1","claude_code_version":"2.1"}
{"type":"assistant","message":{"content":[{"type":"text","text":"hi"},{"type":"tool_use","id":"a","name":"Bash","input":{"command":"tygin fmt x.tgn && tygin check --no-color x.tgn; tygin run x.tgn"}}]}}
{"type":"user","message":{"content":[{"type":"tool_result","tool_use_id":"a","content":"error: array index may be out of bounds\n  --> x.tgn:1:2\n\nerror: second\n  --> x.tgn:2:2\n"}]}}
{"type":"assistant","message":{"content":[{"type":"tool_use","id":"b","name":"Bash","input":{"command":"echo 1 | tygin run x.tgn"}}]}}
{"type":"user","message":{"content":[{"type":"tool_result","tool_use_id":"b","content":[{"type":"text","text":"error: bad token\n"}]}]}}
`

func TestParseSession(t *testing.T) {
	s := parseSession(strings.NewReader(transcript + `{"type":"result","subtype":"success","is_error":false,"num_turns":3,"permission_denials":[{"tool_name":"Read","tool_input":{"file_path":"/x"}}],"total_cost_usd":0.5,"usage":{"input_tokens":1,"cache_read_input_tokens":2,"cache_creation_input_tokens":3,"output_tokens":4}}`))
	want := session{Status: "ok", Model: "claude-x-1", CLI: "2.1", Turns: 3, ToolCalls: map[string]int{"Bash": 2}, Denied: []string{`Read {"file_path":"/x"}`}, Checks: 3,
		CheckErrors: []string{"array index may be out of bounds"}, Tokens: tokens{1, 2, 3, 4}, CostUSD: 0.5}
	if !reflect.DeepEqual(s, want) {
		t.Errorf("got %+v\nwant %+v", s, want)
	}
	if s := parseSession(strings.NewReader(transcript)); s.Status != "error" {
		t.Errorf("status %q for a transcript without a result", s.Status)
	}
	s = parseSession(strings.NewReader(`{"type":"result","subtype":"success","is_error":true,"result":"API Error: 529"}`))
	if s.Status != "error" || !strings.Contains(s.Error, "529") {
		t.Errorf("API error gives %+v", s)
	}
}

func TestHiddenDirs(t *testing.T) {
	if _, err := hiddenDirs("/usr/bin"); err == nil {
		t.Error("/usr/bin counts as hidden")
	}
}

// fakeClaude writes a script that stands for the claude command.
func fakeClaude(t *testing.T, body string) string {
	t.Helper()
	f := filepath.Join(t.TempDir(), "claude")
	if err := os.WriteFile(f, []byte("#!/bin/sh\n"+body), 0o755); err != nil {
		t.Fatal(err)
	}
	return f
}

// One run from workspace to record, with a stand-in for claude.
func TestRunOne(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil {
		t.Skip("no z3")
	}
	tygin, cleanup, err := buildTygin("..")
	if err != nil {
		t.Fatal(err)
	}
	defer cleanup()
	tasks, err := loadTasks("tasks", []string{"prove_partition"})
	if err != nil {
		t.Fatal(err)
	}
	solution, err := filepath.Abs(tasks[0].path("solution", "partition.tgn"))
	if err != nil {
		t.Fatal(err)
	}
	g := &grader{tygin: tygin, timeout: time.Minute}
	out := t.TempDir()
	run := func(claude string, timeout time.Duration) *record {
		r := &record{Task: tasks[0].Name, Lang: "tygin", Run: 1}
		if err := runOne(context.Background(), r, tasks[0], g, claude, "", "../.claude/skills/tygin", nil, timeout, out); err != nil {
			t.Fatal(err)
		}
		return r
	}
	const result = `echo '{"type":"result","subtype":"success"}'` + "\n"

	// The stand-in sees the starter file, the skill and tygin.
	ok := run(fakeClaude(t, "cat >prompt; grep -q partition prompt && test -f partition.tgn -a -f .claude/skills/tygin/SKILL.md && tygin version >/dev/null && cp "+solution+" . && "+result), time.Minute)
	if ok.Grades == nil || !ok.Grades.pass() {
		t.Errorf("the reference solution gives %+v", ok)
	}
	if again, err := readRecord(filepath.Join(out, "prove_partition.tygin.1.json")); err != nil || again.outcome() != ok.outcome() {
		t.Errorf("stored record: %+v, %v", again, err)
	}
	idle := run(fakeClaude(t, result), time.Minute)
	if idle.Grades == nil || idle.Grades.Failed["contract"] == "" || idle.Grades.Failed["audit"] == "" {
		t.Errorf("the unchanged starter file gives %+v", idle.Grades)
	}
	if r := run(fakeClaude(t, "sleep 30"), 100*time.Millisecond); r.Status != "timeout" || r.Grades != nil {
		t.Errorf("a timeout gives %+v", r)
	}
	if r := run(fakeClaude(t, "echo 'no login' >&2; exit 1"), time.Minute); r.Status != "error" || !strings.Contains(r.Error, "no login") || r.Grades != nil {
		t.Errorf("a failed session gives %+v", r)
	}
}

func TestReport(t *testing.T) {
	write := func(failed string) string {
		dir := t.TempDir()
		rec := `{"task": "wrap", "lang": "tygin", "run": 1, "commit": "abc", "model": "m", "status": "ok", "checks": 4, "grades": {"failed": {` + failed + `}}}`
		if err := os.WriteFile(filepath.Join(dir, "wrap.tygin.1.json"), []byte(rec), 0o644); err != nil {
			t.Fatal(err)
		}
		return dir
	}
	good, bad := write(""), write(`"audit": "uses axiom"`)
	var b strings.Builder
	if err := report(&b, bad); err != nil {
		t.Fatal(err)
	}
	if !regexp.MustCompile(`(?m)^wrap +0/1 +4\.0 .* audit 1$`).MatchString(b.String()) {
		t.Errorf("report:\n%s", b.String())
	}
	b.Reset()
	if err := compare(&b, bad, good); err != nil {
		t.Fatal(err)
	}
	if !regexp.MustCompile(`(?m)^wrap +0/1 +1/1 +better +4\.0 +4\.0 `).MatchString(b.String()) {
		t.Errorf("compare:\n%s", b.String())
	}
}
