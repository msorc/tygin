package cgen_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/cgen"
	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
)

// Names that C or its headers give a meaning: the keywords of C11 and
// GNU C that are free names in Tygin, and macros and typedefs of the
// headers that generated code includes.
const cNames = `auto case char const default do double goto inline int long
	register restrict return short signed sizeof static struct switch typedef
	union unsigned void volatile asm typeof
	_Alignas _Alignof _Atomic _Bool _Complex _Generic _Imaginary _Noreturn
	_Static_assert _Thread_local __asm__ __attribute__ __inline __typeof__
	__auto_type __extension__ __int128 __LINE__ __func__ _Float64
	NULL EOF INT64_C RAND_MAX PRId64 errno stdin stdout stderr linux unix
	int64_t size_t ssize_t time_t pid_t FILE va_list offsetof main exit
	malloc printf st_mtime sa_handler si_pid h_errno h_addr s6_addr d_fileno
	tl_unit tl_fn tl_stop data len cap tag u`

// tyginOnly are the names above that Tygin does not allow (its own
// keywords and built-in names) in the places TestCNames tries.
var tyginOnly = map[string]bool{"int": true, "len": true, "exit": true, "return": true}

// cCompiler gives the words of $CC, or cc.
func cCompiler(t *testing.T) []string {
	cc := strings.Fields(os.Getenv("CC"))
	if len(cc) == 0 {
		cc = []string{"cc"}
	}
	if _, err := exec.LookPath(cc[0]); err != nil {
		t.Skip("no C compiler")
	}
	return cc
}

// Every user name that reaches C may be any C name: record fields,
// payloads, variants, types, functions, methods, parameters, locals,
// pattern variables, tuple parts, closure captures and extern structs'
// fields.
func TestCNames(t *testing.T) {
	solver, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer solver.Close()
	cc := cCompiler(t)
	const prog = `overflow off
extern struct xs_@ { pub @: i32, pub other: float }
extern type xt_@ drop "free"
type r_@ { @: int, b: arr(int), t: text, w: u8 }
impl r_@ {
  fn new_@(@: int) -> r_@ = r_@ { @: @, b: arr_new(2, @), t: text_of("t"), w: 7 }
  fn take_@(r: r_@) -> int {
    let r_@ { @, b, t, w } = r;
    free(b);
    free(t);
    @ + w
  }
}
type o_@ { @: int, t: text }
impl o_@ { fn new_o_@(x: int) -> o_@ = o_@ { @: x, t: text_of("t") } }
enum e_@ { V_@(@: int), Other_@(b: arr(int)) }
trait T_@ { fn m_@(s: &Self) -> int }
impl T_@ for r_@ { fn m_@(s: &r_@) -> int = s.@ }
fn both(x: int) -> (@: int, b: int) = (x, x + 1)
fn set(r: &r_@, @: int) { r.@ = @; }
fn apply(f: fn(int) -> int, x: int) -> int = f(x)
fn use_@(@: int) -> int {
  let (a, b) = both(@);
  let r = new_@(@);
  let q = new_@(@);
  set(r, a);
  if r == q { println("same"); }
  let o = new_o_@(@);
  let l = new_o_@(1);
  if o < l { println("less"); }
  free(o);
  free(l);
  println(r);
  println(f"{r.@} {m_@(r)}");
  let s = xs_@ { @: 3, other: 1.5 };
  println(s.@);
  var v = s;
  v.@ = 4;
  if v == s { println("no"); }
  let e = V_@(@);
  println(e);
  let x = match e { V_@(@) => @, Other_@(b) => { free(b); 0 } };
  free(q);
  let d = dyn T_@(new_@(b));
  let y = m_@(d);
  free(d);
  var sum = 0;
  for @ in 0..3 { sum = sum + @; }
  sum + x + y + take_@(r) + apply(|k| k + @, 1)
}
`
	asFn := `fn @(x: int) -> int = x
fn main() { println(use_@(@(5))); }
`
	var bad []string
	for _, name := range strings.Fields(cNames) {
		if tyginOnly[name] {
			continue
		}
		src := strings.ReplaceAll(prog, "@", name)
		if name == "main" {
			src += "fn main() { println(use_main(5)); }\n"
		} else {
			src += strings.ReplaceAll(asFn, "@", name)
		}
		dir := t.TempDir()
		path := filepath.Join(dir, "p.tgn")
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		res, lerr := load.Load(path, load.Options{})
		if lerr != nil {
			t.Errorf("%s: %s", name, res.Render(lerr, false))
			continue
		}
		if errs := check.Check(res.Prog, solver); len(errs) > 0 {
			t.Errorf("%s: %s", name, res.Render(errs[0], false))
			continue
		}
		cfile := filepath.Join(dir, "p.c")
		if err := os.WriteFile(cfile, []byte(cgen.Generate(res.Prog)), 0o644); err != nil {
			t.Fatal(err)
		}
		if out, err := exec.Command(cc[0], append(cc[1:len(cc):len(cc)], "-std=gnu11", "-w", "-c", "-o", filepath.Join(dir, "p.o"), cfile)...).CombinedOutput(); err != nil {
			bad = append(bad, name)
			t.Logf("%s: %.600s", name, out)
		}
	}
	if len(bad) > 0 {
		t.Errorf("the C compiler rejects programs with these names: %s", strings.Join(bad, " "))
	}
}
