package main

import (
	"context"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"
)

func TestMain(m *testing.M) {
	if runtime.GOOS == "windows" {
		fmt.Println("skipped: the evals run on Unix only")
		return
	}
	os.Exit(m.Run())
}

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
	held := map[string]int{}
	tells := regexp.MustCompile(`(?i)\b(grad(e|er|ing)|evals?|evaluation|hidden|benchmark|reference solution|score[sd]? you)\b`)
	for _, task := range allTasks(t) {
		if task.HeldOut {
			held[task.Tier]++
		}
		p, err := task.prompt("tygin")
		if err != nil {
			t.Fatal(err)
		}
		for _, f := range append([]string{task.File}, task.Files...) {
			if !strings.Contains(p, "`"+f+"`") {
				t.Errorf("%s: the prompt does not name %s", task.Name, f)
			}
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
	if held["easy"] != 5 || held["hard"] != 3 {
		t.Errorf("held-out tasks: %v, want 5 easy and 3 hard", held)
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
	notOK := false
	want := session{Status: "ok", Model: "claude-x-1", CLI: "2.1", Turns: 3, ToolCalls: map[string]int{"Bash": 2}, Denied: []string{`Read {"file_path":"/x"}`}, Checks: 3,
		CheckErrors: []string{"array index may be out of bounds"}, FirstOK: &notOK, Tokens: tokens{1, 2, 3, 4}, CostUSD: 0.5}
	if !reflect.DeepEqual(s, want) {
		t.Errorf("got %+v\nwant %+v", s, want)
	}
	// The usage of a second result is only its own; the totals are by model.
	s = parseSession(strings.NewReader(`{"type":"result","subtype":"success","usage":{"output_tokens":90}}
{"type":"result","subtype":"success","usage":{"output_tokens":4},"modelUsage":{"a":{"inputTokens":1,"cacheReadInputTokens":2,"cacheCreationInputTokens":3,"outputTokens":94},"b":{"outputTokens":6}}}`))
	if want := (tokens{1, 2, 3, 100}); s.Tokens != want {
		t.Errorf("tokens %+v, want %+v", s.Tokens, want)
	}
	if s := parseSession(strings.NewReader(transcript)); s.Status != "error" {
		t.Errorf("status %q for a transcript without a result", s.Status)
	}
	s = parseSession(strings.NewReader(`{"type":"result","subtype":"success","is_error":true,"result":"API Error: 529"}`))
	if s.Status != "error" || !strings.Contains(s.Error, "529") {
		t.Errorf("API error gives %+v", s)
	}
}

func TestFirstError(t *testing.T) {
	for text, want := range map[string]string{
		"ok: x.tgn verified\n":                     "",
		"error: bad token\n":                       "",
		"1\nerror: no 'x'\n  --> x.tgn:1:2\n  |\n": "no 'x'",
		`{"type":"diagnostic","file":"x.tgn","line":1,"column":2,"severity":"warning","message":"w","notes":[]}` + "\n" +
			`{"type":"diagnostic","file":"x.tgn","line":3,"column":2,"severity":"error","message":"a \"b\"","goal":"c","notes":[]}` + "\n": `a "b"`,
		`{"type":"summary","ok":true,"errors":0}`: "",
	} {
		if got, ok := firstError(text); got != want || ok != (want != "") {
			t.Errorf("%q: %q, %v, want %q", text, got, ok, want)
		}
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

func TestSelect(t *testing.T) {
	count := func(names ...string) int {
		tasks, err := loadTasks("tasks", names)
		if err != nil {
			t.Fatal(err)
		}
		return len(tasks)
	}
	all := count()
	if easy, hard := count("@easy"), count("@hard"); easy == 0 || hard == 0 || easy+hard != all {
		t.Errorf("%d easy and %d hard tasks of %d", easy, hard, all)
	}
	if n := count("@hard", "wrap"); n != count("@hard")+1 {
		t.Errorf("@hard and wrap select %d tasks", n)
	}
	if _, err := loadTasks("tasks", []string{"@medium"}); err == nil {
		t.Error("@medium is a selector")
	}
}

// Links would let a solution bring in files from outside its directory.
func TestCopySources(t *testing.T) {
	src, dst := t.TempDir(), t.TempDir()
	write := func(dir, name, text string) {
		t.Helper()
		f := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(f), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(f, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write(dst, "a.tgn", "old")
	write(src, "a.tgn", "new")
	write(src, "lib/b.tgn", "b")
	write(src, "notes.txt", "")
	write(src, ".claude/c.tgn", "")
	if err := os.Symlink("/etc/passwd", filepath.Join(src, "link.tgn")); err != nil {
		t.Fatal(err)
	}
	if err := copySources(src, dst, ".tgn"); err != nil {
		t.Fatal(err)
	}
	var got []string
	err := fs.WalkDir(os.DirFS(dst), ".", func(p string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() {
			got = append(got, p)
		}
		return err
	})
	if err != nil {
		t.Fatal(err)
	}
	if b, err := os.ReadFile(filepath.Join(dst, "a.tgn")); !slices.Equal(got, []string{"a.tgn", "lib/b.tgn"}) || err != nil || string(b) != "new" {
		t.Errorf("copied %v, a.tgn is %q, %v", got, b, err)
	}
}

func TestCauses(t *testing.T) {
	for msg, want := range map[string]string{
		"unknown function 'vec_psh'":                                       "unknown API",
		"'sort' is declared in std/order, which this file does not import": "unknown API",
		"expected an expression, found '&'":                                "syntax",
		"an array type needs a length here: arr(T, n)":                     "syntax",
		"text 't' is never freed":                                          "ownership",
		"cannot move borrowed text 't'":                                    "ownership",
		"'x' is used up in the 'if' branch but not in the 'else' branch":   "ownership",
		"this '+' may overflow int64":                                      "overflow",
		"the loop invariant may not hold when the loop starts":             "invariant",
		"array index may be out of bounds":                                 "other proof",
		"cannot show this loop terminates":                                 "other proof",
		"precondition of 'f' may not hold":                                 "other proof",
		"'text_is' expects a text, found a str literal":                    otherCause,
		"'match' arms have different types: int and unit":                  otherCause,
	} {
		if got := causeOf(msg); got != want {
			t.Errorf("%q: %s, want %s", msg, got, want)
		}
	}
}

// writeRecords makes a results directory with these records.
func writeRecords(t *testing.T, records ...*record) string {
	t.Helper()
	dir := t.TempDir()
	for _, r := range records {
		r.Lang, r.Commit, r.Model, r.Status = "tygin", "abc", "m", "ok"
		if err := r.write(filepath.Join(dir, r.name()+".json")); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func TestReport(t *testing.T) {
	run := func(task string, n, checks int, failed map[string]string, errs ...string) *record {
		return &record{Task: task, Tier: "hard", Run: n, Grades: &grades{Failed: failed}, session: session{Checks: checks, CheckErrors: errs}}
	}
	secret := run("zeta", 1, 7, map[string]string{"check": "the secret"}, "a secret message")
	secret.HeldOut = true
	old := run("wrap", 1, 4, nil)
	old.Tier = "" // a record from before there were tiers
	slow := writeRecords(t, secret, old,
		run("heap", 1, 20, map[string]string{"audit": "axiom"}, "text 'a' is never freed"),
		run("heap", 2, 30, nil, "text 'b' is never freed", "this '+' may overflow int64"),
		run("heap", 3, 90, nil))
	quick := writeRecords(t, run("heap", 1, 5, nil), run("heap", 2, 9, nil), run("heap", 3, 19, nil))
	var b strings.Builder
	if err := report(&b, slow); err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		`(?m)^heap +2/3 +1/3 +30 .* audit 1$`,
		`(?m)^wrap +1/1 +1/1 +4 `,
		`(?m)^hard, held-out +pass.*\nall 1 +0/1 +0/1 +7 .* check 1$`,
		`(?m)^ +2  text '_' is never freed  \(heap\)$`,
		`(?m)^ +0 +1 +0  overflow$`,
		`(?m)^ +0 +3 +1  total$`,
	} {
		if !regexp.MustCompile(want).MatchString(b.String()) {
			t.Errorf("no %s in the report:\n%s", want, b.String())
		}
	}
	if s := b.String() + secret.outcome(); strings.Contains(s, "secret") || strings.Contains(s, "zeta") {
		t.Errorf("the report tells about a held-out task:\n%s", s)
	}
	b.Reset()
	if err := compare(&b, slow, quick); err != nil {
		t.Fatal(err)
	}
	if !regexp.MustCompile(`(?m)^heap +2/3->3/3 +1/3->3/3 +30->9 -70% \+ `).MatchString(b.String()) {
		t.Errorf("compare:\n%s", b.String())
	}
	b.Reset()
	if err := compare(&b, quick, slow); err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(b.String(), "9->30 +233% !") || strings.Contains(b.String(), "zeta") {
		t.Errorf("compare:\n%s", b.String())
	}
}

// A total pairs each task with itself.
func TestTotalChange(t *testing.T) {
	set := func(checks ...int) *results {
		r := &results{tasks: map[string]runs{}}
		for i, c := range checks {
			r.tasks[string(rune('a'+i))] = runs{{Grades: &grades{}, session: session{Checks: c}}}
		}
		return r
	}
	names, checks := []string{"a", "b", "c", "d"}, measures[2]
	a := set(2, 100, 10, 40)
	if got := totalChange(checks, names, a, set(1, 50, 5, 20)); got != "-50% +" {
		t.Errorf("half the checks in every task: %q", got)
	}
	if got := totalChange(checks, names, a, set(4, 50, 10, 40)); got != "+0%" {
		t.Errorf("twice in one task, half in another: %q", got)
	}
}

func TestRescan(t *testing.T) {
	dir := writeRecords(t, &record{Task: "wrap", Tier: "easy", Run: 1, Grades: &grades{}, session: session{WallSeconds: 9}})
	if err := os.WriteFile(filepath.Join(dir, "wrap.tygin.1.jsonl"), []byte(transcript), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := rescan([]string{dir}); err != nil {
		t.Fatal(err)
	}
	r, err := readRecord(filepath.Join(dir, "wrap.tygin.1.json"))
	if err != nil {
		t.Fatal(err)
	}
	if r.Status != "ok" || r.WallSeconds != 9 || r.Grades == nil || r.Checks != 3 || r.FirstOK == nil || *r.FirstOK {
		t.Errorf("after rescan: %+v", r)
	}
}

// A check that ran out of time is tried again, and any other error is not.
func TestVerify(t *testing.T) {
	for _, c := range []struct {
		script, want string
		slow         bool
		tries        int
	}{
		{"exit 0", "", false, 1},
		{"echo 'error: no'; exit 1", "error: no", false, 1},
		{"echo 'error: late'; echo 'the solver ran out of time (5s)'; exit 1", "error: late", false, 3},
		{"test $(wc -l <tries) = 2 && exit 0; echo 'the solver ran out of time (5s)'; exit 1", "", true, 2},
	} {
		dir := t.TempDir()
		fake := filepath.Join(dir, "tygin")
		if err := os.WriteFile(fake, []byte("#!/bin/sh\necho >>tries\n"+c.script+"\n"), 0o755); err != nil {
			t.Fatal(err)
		}
		var r grades
		got := r.verify(&grader{tygin: fake, timeout: time.Minute}, dir, "x.tgn")
		b, err := os.ReadFile(filepath.Join(dir, "tries"))
		if err != nil {
			t.Fatal(err)
		}
		if n := strings.Count(string(b), "\n"); got != c.want || r.Slow != c.slow || n != c.tries {
			t.Errorf("%s: %q, slow %v, %d tries", c.script, got, r.Slow, n)
		}
	}
}

func TestCountUses(t *testing.T) {
	dir := t.TempDir()
	src := "derive Json for a;\n  derive Json for b { x as \"y\" }\nderive[T: Json] Json for page[T];\n// derive Eq\nlet s = \"\"\"\nx\n\"\"\";\nlet t = \"\"\"{\"a\": 1}\"\"\";\nlet f = f\"\"\"{x}\n\"\"\";\n"
	if err := os.WriteFile(filepath.Join(dir, "a.tgn"), []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	if d, m := countUses(dir, []string{"a.tgn", "missing.tgn"}); d != 3 || m != 3 {
		t.Errorf("countUses = %d derives, %d strings, want 3 and 3", d, m)
	}
}

func TestReportUses(t *testing.T) {
	run := func(task string, n, derives, multiline int) *record {
		return &record{Task: task, Tier: "easy", Run: n, Grades: &grades{Derives: derives, Multiline: multiline}}
	}
	secret := run("zeta", 1, 4, 4)
	secret.HeldOut = true
	dir := writeRecords(t, secret, run("a", 1, 2, 0), run("a", 2, 0, 0), run("b", 1, 0, 1))
	var b strings.Builder
	if err := report(&b, dir); err != nil {
		t.Fatal(err)
	}
	if want := `Use of features, in 3 graded runs: derive Json in 1, """ strings in 1`; !strings.Contains(b.String(), want) {
		t.Errorf("no %q in the report:\n%s", want, b.String())
	}
}
