package main

import (
	"bytes"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strconv"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
)

// buildTgn verifies and compiles file, and gives the program's path.
func buildTgn(t *testing.T, file, cflags string) string {
	t.Helper()
	res, lerr := load.Load(file, load.Options{})
	if lerr != nil {
		t.Fatal(res.Render(lerr, false))
	}
	solver, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer solver.Close()
	if errs, _ := check.CheckWarn(res.Prog, solver); len(errs) > 0 {
		var b strings.Builder
		printErrors(&b, res, errs, false)
		t.Fatal(b.String())
	}
	bin := filepath.Join(t.TempDir(), hostTarget.exe("prog"))
	if err := compileC(generate(res.Prog, file, false), bin, cflags, res.Prog.Links, ""); err != nil {
		t.Fatal(err)
	}
	return bin
}

func output(t *testing.T, bin, stdin string) string {
	t.Helper()
	c := exec.Command(bin)
	c.Stdin = strings.NewReader(stdin)
	var out, errw bytes.Buffer
	c.Stdout, c.Stderr = &out, &errw
	if err := c.Run(); err != nil {
		t.Fatalf("%v\n%s", err, errw.String())
	}
	return out.String()
}

const asan = "-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined"

// hasASan tells whether the C compiler links the address sanitizer.
func hasASan(t *testing.T) {
	t.Helper()
	if runtime.GOOS == "windows" {
		t.Skip("programs linked with -static have no address sanitizer")
	}
	dir := t.TempDir()
	src := filepath.Join(dir, "x.c")
	writeSrc(t, src, "int main(void) { return 0; }\n")
	args := append(strings.Fields(asan), "-o", filepath.Join(dir, "x"), src)
	if err := ccCommand(cCompiler(), args...).Run(); err != nil {
		t.Skip("no address sanitizer")
	}
}

var deriveItem = regexp.MustCompile(`(?m)^derive\b[^;{]*(;|\{[^}]*\})\n`)

// captureProg has its own meaning for every name that the generated code
// uses, where the language allows it.
const captureProg = `import "std/json" as j
import "lib" as m
import "std/vec"

fn json_field(x: int) -> int = x

fn json_rule(x: int) -> int = x

fn text_eq_2(x: int) -> int = x

spec fn small(x: int) -> bool = x < N

const N = 100

enum color { Red, v, JObj(fs: int, x: text), JArr, V, T, K }

type odd(n)
  requires small(s) && small(len_) && json_rule != 0 - 5
  requires forall k :: 0 <= k && k < n ==> fs[k] <= v
{
  v: int, fs: arr(int, n), s: int, j_: int, len_: int, json_rule: int, json_field: int, ok: int, all: text, k: int,
  k_before: bool, items: arr(int, n), rest: int, key: int, T__1: int, x: int, to_json: m.unitish,
  from_json: m.box[int], odd: m.State, color: color, pair: (color, m.State), many: arr((int, color)),
}

derive j.Json for odd { T__1 as "T__2", strict }

derive j.Json for color;

type gen[s: type] { v: s, x: vec[s], y: arr((s, int)) }

derive[s: j.Json] j.Json for gen[s];

fn again[T: j.Json](t: &text) {
  match j.json_decode[T = T](t) {
    Ok(o) => {
      let t = j.json_encode(o);
      println(t);
      free(t);
      free(o);
    }
    Err(e) => {
      let t = j.decode_error_text(e);
      println(t);
      free(t);
      free(e);
    }
  }
}

fn main() {
  again[T = odd]("""{"v":3,"fs":[1,2],"s":1,"j_":1,"len_":1,"json_rule":1,"json_field":1,"ok":1,"all":"t","k":1,"k_before":true,"items":[1,2],"rest":1,"key":1,"T__2":1,"x":2,"to_json":{"a":1},"from_json":{"x":5},"odd":"B","color":{"JObj":{"fs":3,"x":"y"}},"pair":["v","A"],"many":[[1,"Red"]]}""");
  again[T = odd]("""{"v":3,"fs":[1,2],"s":1,"j_":1,"len_":1,"json_rule":1,"json_field":1,"ok":1,"all":"t","k":1,"k_before":true,"items":[1,2],"rest":1,"key":1,"T__1":1}""");
  again[T = gen[text]]("""{"v":"q","x":["r"],"y":[["s",1]]}""");
}
`

const captureLib = `import "std/json" as j
pub type unitish { pub a: int }
pub enum State { A, B }
pub type box[T: type] { pub x: T }
derive j.Json for unitish;
derive j.Json for State;
derive[T: j.Json] j.Json for box[T];
pub fn json_encode(x: int) -> int = x
`

// What 'tygin emit-derive' prints can take the place of the derives: it
// checks, and the program does the same.
func TestEmitDerive(t *testing.T) {
	dir := t.TempDir()
	writeSrc(t, filepath.Join(dir, "lib.tgn"), captureLib)
	capture := filepath.Join(dir, "capture.tgn")
	writeSrc(t, capture, captureProg)
	if got := output(t, buildTgn(t, capture, "-O1"), ""); !strings.HasPrefix(got, `{"v":3,`) || !strings.Contains(got, "\n.T__1: unknown field\n") || !strings.Contains(got, `{"v":"q"`) {
		t.Errorf("names: %s", got)
	}
	for _, file := range []string{capture, "../../examples/json_derive.tgn"} {
		t.Run(filepath.Base(file), func(t *testing.T) {
			t.Parallel()
			var out, errw bytes.Buffer
			if code := runEmitDerive([]string{file}, &out, &errw); code != 0 {
				t.Fatal(errw.String())
			}
			b, err := os.ReadFile(file)
			if err != nil {
				t.Fatal(err)
			}
			src := deriveItem.ReplaceAllString(string(b), "")
			if strings.Contains(src, "\nderive") {
				t.Fatalf("a derive is left:\n%s", src)
			}
			swapped := filepath.Join(t.TempDir(), "swapped.tgn")
			writeSrc(t, swapped, src+"\n"+out.String())
			writeSrc(t, filepath.Join(filepath.Dir(swapped), "lib.tgn"), captureLib)
			got, want := output(t, buildTgn(t, swapped, "-O1"), ""), output(t, buildTgn(t, file, "-O1"), "")
			if got != want {
				t.Errorf("got:\n%s\nwant:\n%s", got, want)
			}
			if f, ferr := format.Source("", out.String()); file != capture && (ferr != nil || f != out.String()) {
				t.Errorf("not formatted: %v", ferr)
			}
		})
	}
}

func TestEmitDeriveErrors(t *testing.T) {
	dir := t.TempDir()
	none, bad := filepath.Join(dir, "none.tgn"), filepath.Join(dir, "bad.tgn")
	writeSrc(t, none, "fn main() {}\n")
	writeSrc(t, bad, "import \"std/json\"\ntype a { x: str }\nderive Json for a;\n")
	for _, c := range []struct {
		args []string
		want string
	}{
		{[]string{none}, "has no 'derive'"},
		{[]string{bad}, "a 'str' lives for the whole run"},
		{nil, "usage:"},
		{[]string{"-x", none}, "unknown flag -x"},
		{[]string{filepath.Join(dir, "nope.tgn")}, "nope.tgn"},
	} {
		var out, errw bytes.Buffer
		if code := runEmitDerive(c.args, &out, &errw); code == 0 || !strings.Contains(errw.String(), c.want) {
			t.Errorf("%v: %d %s", c.args, code, errw.String())
		}
	}
}

// Nothing leaks or is freed twice when a decode fails at any place.
func TestDeriveASan(t *testing.T) {
	hasASan(t)
	// The tests of the file as a program of their own.
	b, err := os.ReadFile("../../tests/test/json_derive.tgn")
	if err != nil {
		t.Fatal(err)
	}
	src := string(b)
	var calls []string
	for _, m := range regexp.MustCompile(`(?m)^test fn (\w+)`).FindAllStringSubmatch(src, -1) {
		calls = append(calls, m[1]+"();")
	}
	src = strings.ReplaceAll(src, "\ntest fn ", "\nfn ")
	src = regexp.MustCompile(`\bexpect(_eq)?\(`).ReplaceAllString(src, "holds$1(")
	src += "\nfn holds(ok: bool) { if !ok { println(\"FAILED\"); } }\nfn holds_eq(a: int, b: int) { holds(a == b); }\n" +
		"fn main() { " + strings.Join(calls, " ") + " println(\"done\"); }\n"
	file := filepath.Join(t.TempDir(), "asan.tgn")
	writeSrc(t, file, src)
	if got := output(t, buildTgn(t, file, asan), ""); got != "done\n" {
		t.Errorf("got %s", got)
	}
}

// ---- random types and values ----

// rtype is a random type: how Tygin writes it, and a random value of it, as
// JSON the way json_encode writes it.
type rtype struct {
	src   string
	value func(r *rand.Rand) string
}

type deriveGen struct {
	r     *rand.Rand
	decls strings.Builder
	named []rtype // records and enums
}

func pick(r *rand.Rand, s ...string) string { return s[r.Intn(len(s))] }

var scalarTypes = []rtype{
	{"int", func(r *rand.Rand) string {
		return pick(r, "0", "-1", "7", "9223372036854775807", "-9223372036854775808", strconv.FormatInt(int64(r.Uint64()), 10))
	}},
	{"u64", func(r *rand.Rand) string {
		return pick(r, "0", "18446744073709551615", "9223372036854775808", strconv.FormatUint(r.Uint64(), 10))
	}},
	{"bool", func(r *rand.Rand) string { return pick(r, "true", "false") }},
	{"float", func(r *rand.Rand) string { return pick(r, "0.0", "-1.5", "3.25", "1e-07", "100000.0") }},
	{"text", func(r *rand.Rand) string { return pick(r, `""`, `"a"`, `"\"\\\n"`, `"caf\u0001é"`, `"null"`) }},
}

var fixedTypes = []rtype{
	{"u8", func(r *rand.Rand) string { return pick(r, "0", "255", strconv.Itoa(r.Intn(256))) }},
	{"i8", func(r *rand.Rand) string { return pick(r, "-128", "127") }},
	{"u16", func(r *rand.Rand) string { return pick(r, "0", "65535") }},
	{"i16", func(r *rand.Rand) string { return pick(r, "-32768", "32767") }},
	{"u32", func(r *rand.Rand) string { return pick(r, "0", "4294967295") }},
	{"i32", func(r *rand.Rand) string { return pick(r, "-2147483648", "2147483647") }},
}

func list(r *rand.Rand, of func(*rand.Rand) string) string {
	var parts []string
	for i := r.Intn(4); i > 0; i-- {
		parts = append(parts, of(r))
	}
	return "[" + strings.Join(parts, ",") + "]"
}

// typ is a random type; deep bounds how far it nests.
func (g *deriveGen) typ(deep int) rtype {
	all := append(append([]rtype(nil), scalarTypes...), fixedTypes...)
	if deep == 0 || g.r.Intn(3) == 0 {
		all = append(all, g.named...)
		return all[g.r.Intn(len(all))]
	}
	e := g.typ(deep - 1)
	kind := g.r.Intn(5)
	if kind == 2 && e.src[0] == '(' {
		kind = 0 // std/map verifies for some tuples only (docs/limitations.md)
	}
	switch kind {
	case 0:
		return rtype{"arr(" + e.src + ")", func(r *rand.Rand) string { return list(r, e.value) }}
	case 1:
		return rtype{"vec[" + e.src + "]", func(r *rand.Rand) string { return list(r, e.value) }}
	case 2:
		return rtype{"map[text, " + e.src + "]", func(r *rand.Rand) string {
			var parts []string
			for _, k := range []string{"a", "b c", "d"} {
				if r.Intn(2) == 0 {
					parts = append(parts, fmt.Sprintf("%q:%s", k, e.value(r)))
				}
			}
			return "{" + strings.Join(parts, ",") + "}"
		}}
	case 3:
		f := g.typ(deep - 1)
		if strings.HasPrefix(e.src, "arr") || strings.HasPrefix(f.src, "arr") {
			return e // a tuple in a field cannot hold an array
		}
		return rtype{"(" + e.src + ", " + f.src + ")", func(r *rand.Rand) string { return "[" + e.value(r) + "," + f.value(r) + "]" }}
	}
	if strings.HasPrefix(e.src, "option") {
		return e
	}
	return rtype{"option[" + e.src + "]", func(r *rand.Rand) string {
		if r.Intn(2) == 0 {
			return "null"
		}
		return e.value(r)
	}}
}

type rfield struct {
	name, key string
	ty        rtype
}

func (g *deriveGen) fields(n int) (fs []rfield, opts []string) {
	words := []string{"v", "x", "fs", "s", "j", "key", "rest", "id", "name", "t", "ok", "out", "items", "tail", "n", "k"}
	g.r.Shuffle(len(words), func(i, j int) { words[i], words[j] = words[j], words[i] })
	for i := 0; i < n; i++ {
		f := rfield{name: words[i], key: words[i], ty: g.typ(2)}
		if g.r.Intn(3) == 0 {
			f.key = "as-" + f.name
			opts = append(opts, fmt.Sprintf("%s as %q", f.name, f.key))
		}
		fs = append(fs, f)
	}
	return fs, opts
}

func object(fs []rfield) func(r *rand.Rand) string {
	return func(r *rand.Rand) string {
		var parts []string
		for _, f := range fs {
			parts = append(parts, fmt.Sprintf("%q:%s", f.key, f.ty.value(r)))
		}
		return "{" + strings.Join(parts, ",") + "}"
	}
}

func (g *deriveGen) record(name string) {
	fs, opts := g.fields(1 + g.r.Intn(6))
	var decl []string
	for _, f := range fs {
		decl = append(decl, f.name+": "+f.ty.src)
	}
	if g.r.Intn(2) == 0 {
		opts = append(opts, "strict")
	}
	fmt.Fprintf(&g.decls, "type %s { %s }\nderive Json for %s { %s }\n", name, strings.Join(decl, ", "), name, strings.Join(opts, ", "))
	g.named = append(g.named, rtype{name, object(fs)})
}

func (g *deriveGen) enum(name string) {
	var decl []string
	var values []func(r *rand.Rand) string
	for i := 0; i < 1+g.r.Intn(4); i++ {
		v := fmt.Sprintf("V%d_%s", i, name)
		if g.r.Intn(2) == 0 {
			decl = append(decl, v)
			values = append(values, func(*rand.Rand) string { return strconv.Quote(v) })
			continue
		}
		fs, _ := g.fields(1 + g.r.Intn(3))
		var ps []string
		for i := range fs {
			fs[i].key = fs[i].name
			ps = append(ps, fs[i].name+": "+fs[i].ty.src)
		}
		decl = append(decl, v+"("+strings.Join(ps, ", ")+")")
		obj := object(fs)
		values = append(values, func(r *rand.Rand) string { return fmt.Sprintf("{%q:%s}", v, obj(r)) })
	}
	fmt.Fprintf(&g.decls, "enum %s { %s }\nderive Json for %s;\n", name, strings.Join(decl, ", "), name)
	g.named = append(g.named, rtype{name, func(r *rand.Rand) string { return values[r.Intn(len(values))](r) }})
}

// Values of random types survive the round trip, and damaged ones give an
// error and leak nothing.
func TestDeriveRandom(t *testing.T) {
	hasASan(t)
	seed := int64(1)
	if s := os.Getenv("TYGIN_DERIVE_SEED"); s != "" {
		seed, _ = strconv.ParseInt(s, 10, 64)
	}
	r := rand.New(rand.NewSource(seed))
	g := &deriveGen{r: r}
	g.decls.WriteString("import \"std/json\"\nimport \"std/map\"\nimport \"std/vec\"\n")
	for i := 0; i < 10; i++ {
		if i%3 == 1 {
			g.enum(fmt.Sprintf("e%d", i))
		} else {
			g.record(fmt.Sprintf("r%d", i))
		}
	}
	g.decls.WriteString(`
fn again[T: Json](t: &text) {
  match json_decode[T = T](t) {
    Ok(x) => {
      let out = json_encode(x);
      println(out);
      free(out);
      free(x);
    }
    Err(e) => {
      let msg = decode_error_text(e);
      println(f"error: {msg}");
      free(msg);
      free(e);
    }
  }
}

fn one(t: &text) {
  if len(t) < 2 { println("?"); }
`)
	for i, n := range g.named {
		fmt.Fprintf(&g.decls, "  else if t[0] == %d { let rest = slice(t, 1, len(t)); again[T = %s](rest); free(rest); }\n", '0'+i, n.src)
	}
	g.decls.WriteString(`}

fn main() {
  var more = true;
  while more decreases * {
    match read_line() {
      Line(t) => { one(t); free(t); }
      Eof => { more = false; }
    }
  }
}
`)
	src := g.decls.String()
	file := filepath.Join(t.TempDir(), "random.tgn")
	writeSrc(t, file, strings.ReplaceAll(src, " decreases *", ""))
	bin := buildTgn(t, file, asan)

	var in strings.Builder
	var want []string // "" for an error
	for i := 0; i < 1500; i++ {
		k := r.Intn(len(g.named))
		v := g.named[k].value(r)
		w := v
		if i%3 == 2 { // damaged: a token of it replaced
			at := regexp.MustCompile(`"(?:[^"\\]|\\.)*"|[\w.-]+`).FindAllStringIndex(v, -1)
			if len(at) == 0 {
				continue
			}
			p := at[r.Intn(len(at))]
			if strings.HasPrefix(v[p[1]:], ":") {
				continue // a name: an unknown one is an error in some places only
			}
			v, w = v[:p[0]]+pick(r, `[[[[[{}]]]]]`, "tru")+v[p[1]:], ""
		}
		fmt.Fprintf(&in, "%d%s\n", k, v)
		want = append(want, w)
	}
	got := strings.Split(strings.TrimSuffix(output(t, bin, in.String()), "\n"), "\n")
	lines := strings.Split(in.String(), "\n")
	if len(got) != len(want) {
		t.Fatalf("%d lines, want %d\n%s", len(got), len(want), src)
	}
	bad := 0
	for i, w := range want {
		if isErr := strings.HasPrefix(got[i], "error: "); isErr != (w == "") || !isErr && got[i] != w {
			if bad++; bad < 5 {
				t.Errorf("in   %s\ngot  %s\nwant %s", lines[i], got[i], w)
			}
		}
	}
	if bad > 0 {
		t.Errorf("%d wrong (TYGIN_DERIVE_SEED=%d)\n%s", bad, seed, src)
	}
}
