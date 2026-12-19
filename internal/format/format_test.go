package format_test

import (
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// corpus is every Tygin file in the repository.
func corpus(t *testing.T) []string {
	var files []string
	for _, pat := range []string{"examples/*.tgn", "apps/*.tgn", "apps/*/*.tgn", "std/*.tgn", "tests/fail/*.tgn", "tests/fail/*/*.tgn", "tests/stdin/*.tgn", "tests/test/*.tgn"} {
		fs, err := filepath.Glob(filepath.Join("..", "..", pat))
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, fs...)
	}
	if len(files) < 50 {
		t.Fatalf("found only %d files", len(files))
	}
	return files
}

// dump prints an AST without positions, checker annotations and source
// layout, so two parses of equivalent programs give the same text.
func dump(v reflect.Value, b *strings.Builder) {
	switch v.Kind() {
	case reflect.Pointer, reflect.Interface:
		if v.IsNil() {
			b.WriteString("nil")
			return
		}
		dump(v.Elem(), b)
	case reflect.Struct:
		if v.Type() == reflect.TypeOf(diag.Pos{}) {
			return
		}
		b.WriteString(v.Type().Name() + "{")
		for i := 0; i < v.NumField(); i++ {
			f := v.Type().Field(i)
			switch f.Name {
			case "Pos", "End", "VarPos", "BindPos", "NamePos", "RT", "InstPos",
				"Imports", "Items", "Comments", "Layout", "Src":
				continue
			}
			b.WriteString(f.Name + ":")
			dump(v.Field(i), b)
			b.WriteString(" ")
		}
		b.WriteString("}")
	case reflect.Slice:
		b.WriteString("[")
		for i := 0; i < v.Len(); i++ {
			dump(v.Index(i), b)
			b.WriteString(",")
		}
		b.WriteString("]")
	default:
		fmt.Fprintf(b, "%#v", v.Interface())
	}
}

func dumpProg(p *syntax.Program) string {
	var b strings.Builder
	dump(reflect.ValueOf(p), &b)
	for _, im := range p.Imports {
		b.WriteString(" import " + im.Path + " as " + im.Alias)
	}
	return b.String()
}

func comments(p *syntax.Program) []string {
	var out []string
	for _, c := range p.Comments {
		// Continuation lines of block comments keep their text but may
		// lose trailing spaces.
		var lines []string
		for _, l := range strings.Split(c.Text, "\n") {
			lines = append(lines, strings.TrimRight(l, " \t\r"))
		}
		out = append(out, strings.Join(lines, "\n"))
	}
	sort.Strings(out)
	return out
}

// tricky exercises comment placement and rarely used syntax.
const tricky = `/* file
   header */ // and more
import "a" ;
import "b/c.tgn"
link "m" // libm
link "glue.c";
extern type h drop "h_free" ;
extern fn ef(x: int, t: &text(n)) -> (r: int) requires x > 0 ensures r >= x // c
  = "c_ef";
extern fn eg(c: &h)
extern fn ew(a: &arr(int, n), b: &arr(u8, n)) ensures a[0] > 0 writes a , // first
  b requires n > 0 = "c_ew"
enum E { A, /* inline */ B }
enum F(ok: bool) { X(int, y: bool) where ok, Z where !ok }
type t(n) // the type
  requires n >= 0 // inv
  requires n < 10
{
  // first field
  a: int(n), // a
  b: arr(int, n * 2),

  c: &str,
}
type u {}
impl t {
  fn mk(n: nat) -> t(n) requires n < 10 = t { a: n, b: arr_new(n * 2, 0), c: "x\n\"y\"\\" }

  // drop
  fn drop(x: t(n)) { let t { a, b: bb, c } = x; free(bb); }
}
spec fn sorted(a: arr(int)) -> bool
spec fn sq(x: int) -> int = x * x
axiom ax(a: int) requires a > 0 ensures a * a > 0;
lemma lm(a: nat) ensures a * a >= 0 decreases a { if a > 0 { lm(a - 1) } }
fn q(a: &arr(int, n)) -> bool requires forall i :: 0 <= i && i < n ==> a[i] >= 0 && (exists j: bool :: j) = true
fn hof(f: fn(int, &arr(int)) -> bool, g: fn(x: int) -> (r: int) requires x > 0 ensures r > x) -> (fn(y: int) -> int requires y != 0) requires true = h
type cb { f: fn(), g: fn(int) -> (fn(int) -> int ensures result > 0), h: fn(int) -> (int, bool) }
fn main() {
  let w = (1.5e3, 0.0, 2E-1) /* floats */;
  let x = -(-1) - (2 - 3) * -4 + f[n = 3, T = int](1, (2, 3), ()) /* mid */ + (if true { 1 } else { 2 });
  let y = { let z = 1; z } // trailing
  ;
  var k: nat = 0;
  if x > 0 { } else if x < 0 { k = 1; } else {
    // nothing
  }
  -1;
  match e { A => {} B => { k = 2; }, _ => 3 }
  {
    k = 1;
  };
  while k < 3 // loop
    invariant k <= 3 decreases 3 - k { k = k + 1; }
  for j in (k - 1)..k + 2 // range
    invariant j >= 0 invariant true { if j > 1 { continue; } }
  a[i + 1] = (1, 2).x;
  let (p, q) = (o.f, V[i = 1]);
  // end of main
}
// end of file
`

func TestFormatTricky(t *testing.T) {
	prog, perr := syntax.Parse(tricky)
	if perr != nil {
		t.Fatal(perr)
	}
	roundTrip(t, "tricky", prog)
}

// f-texts print back as written: escapes, braces, holes with strings and
// braces inside, specs.
func TestFormatFmtLiterals(t *testing.T) {
	src := "fn main() {\n  println(f\"a\\n{{x}}\\t\\\"q\\\" {n + 1:5} {m:.2} {\"}\"} {p.f:<8}\");\n}\n"
	prog, perr := syntax.Parse(src)
	if perr != nil {
		t.Fatal(perr)
	}
	if got := format.Program(prog); got != src {
		t.Errorf("f-text changed:\n%s\nwant\n%s", got, src)
	}
	roundTrip(t, "fmt", prog)
}

// Degenerate f-texts (no holes, only holes, only braces) and holes that
// hold blocks or comments, which must stay on one line, keep their form.
func TestFormatFmtEdgeCases(t *testing.T) {
	for _, lit := range []string{
		`f""`, `f"abc"`, `f"{n}"`, `f"{n}{n}{b}"`, `f"{n:3}{m:<8.2}"`,
		`f"{{"`, `f"}}"`, `f"{{}}"`, `f"}}{{{n}}}"`, `f"{{{{{n:5}}}}}"`,
		`f"{"x"}"`, `f"{"}\"{"}"`, `f"a\r\n\t\"\\{n}"`, `f"{f"{n}"}"`,
		`f"{if b { 1 } else { 2 }}"`, `f"{if b { let k = 1; k } else { 2 }:4}"`,
		`f"{match c { A => { let k = 1; k } B(x) => x }}"`, `f"{n /* c */}"`,
	} {
		src := "fn main() {\n  let t = " + lit + ";\n}\n"
		prog, perr := syntax.Parse(src)
		if perr != nil {
			t.Fatalf("%s: %v", lit, perr)
		}
		if got := format.Program(prog); got != src {
			t.Errorf("f-text changed:\n%s\nwant\n%s", got, src)
		}
		roundTrip(t, lit, prog)
	}
}

func roundTrip(t *testing.T, f string, prog *syntax.Program) {
	once := format.Program(prog)
	prog2, perr := syntax.Parse(once)
	if perr != nil {
		t.Errorf("%s: formatted output does not parse: %v\n%s", f, perr, once)
		return
	}
	if a, b := dumpProg(prog), dumpProg(prog2); a != b {
		t.Errorf("%s: formatting changed the AST\n%s", f, firstDiff(a, b))
	}
	if a, b := comments(prog), comments(prog2); !reflect.DeepEqual(a, b) {
		t.Errorf("%s: formatting changed the comments\nbefore %q\nafter  %q", f, a, b)
	}
	twice := format.Program(prog2)
	if once != twice {
		t.Errorf("%s: formatting is not idempotent\n%s\n%s", f, firstDiff(once, twice), once)
	}
	for i, l := range strings.Split(once, "\n") {
		if strings.TrimRight(l, " \t") != l {
			t.Errorf("%s:%d: trailing whitespace in formatted output", f, i+1)
		}
	}
	if testing.Verbose() && f == "tricky" {
		t.Log("\n" + once)
	}
}

func TestFormatCorpus(t *testing.T) {
	for _, f := range corpus(t) {
		src, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		prog, perr := syntax.Parse(string(src))
		if perr != nil {
			continue // a test of a parse error
		}
		roundTrip(t, f, prog)
	}
}

func firstDiff(a, b string) string {
	al, bl := strings.Split(a, "\n"), strings.Split(b, "\n")
	for i := 0; i < len(al) || i < len(bl); i++ {
		var x, y string
		if i < len(al) {
			x = al[i]
		}
		if i < len(bl) {
			y = bl[i]
		}
		if x != y {
			n := 0
			for n < len(x) && n < len(y) && x[n] == y[n] {
				n++
			}
			from := n - 60
			if from < 0 {
				from = 0
			}
			cut := func(s string) string {
				if len(s) > n+60 {
					return s[from : n+60]
				}
				return s[from:]
			}
			return fmt.Sprintf("line %d:\n  -%s\n  +%s", i+1, cut(x), cut(y))
		}
	}
	return "(no difference)"
}

// The formatted examples and apps must still verify.
func TestFormattedProgramsVerify(t *testing.T) {
	solver, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer solver.Close()
	var files []string
	for _, pat := range []string{"examples/*.tgn", "apps/*.tgn"} {
		fs, _ := filepath.Glob(filepath.Join("..", "..", pat))
		files = append(files, fs...)
	}
	read := func(path string) ([]byte, error) {
		src, err := os.ReadFile(path)
		if err != nil {
			return nil, err
		}
		out, ferr := format.Source(path, string(src))
		if ferr != nil {
			return nil, ferr
		}
		return []byte(out), nil
	}
	for _, f := range files {
		src, _ := os.ReadFile(f)
		check.CheckOverflow = strings.Contains(strings.Join(strings.SplitN(string(src), "\n", 3)[:2], "\n"), "// flags: --check-overflow")
		res, lerr := load.Load(f, load.Options{ReadFile: read})
		if lerr != nil {
			t.Errorf("%s: %v", f, lerr)
			continue
		}
		for _, e := range check.Check(res.Prog, solver) {
			t.Errorf("%s (formatted): %v %v", f, e, e.AllNotes())
		}
	}
	check.CheckOverflow = false
}

func TestFormatStyle(t *testing.T) {
	src := `// header
import "lib/x"
enum  E{A,B}
fn f(a:&arr(int,n),i:int)->int requires 0<=i&&i<n {a[i]} // get
fn g(x: int) -> (r: int) requires x > 0 && x < 1000000000 ensures r == x + 1 && r > 1 decreases x { x + 1 }
fn main() {
  let x = (1 + 2) * 3;   // nine
  let y = 1_000;
  let z: float = 1_000.25e-3+-2.0E10*0.5;
  let w: f32 = 1_000.5f32*2f32+-1e3f32;
  if x > 0 { println(x); } else { println(y) }


  var i = 0;
  while i < 3 invariant i <= 3 decreases 3 - i { i = i + 1; }
  for j in 0..i+1 invariant i==3 { println(j); }
}
`
	want := `// header
import "lib/x"
enum E { A, B }
fn f(a: &arr(int, n), i: int) -> int requires 0 <= i && i < n { a[i] }  // get
fn g(x: int) -> (r: int)
  requires x > 0 && x < 1000000000
  ensures r == x + 1 && r > 1
  decreases x
{
  x + 1
}
fn main() {
  let x = (1 + 2) * 3;  // nine
  let y = 1_000;
  let z: float = 1_000.25e-3 + -2.0E10 * 0.5;
  let w: f32 = 1_000.5f32 * 2f32 + -1e3f32;
  if x > 0 {
    println(x);
  } else {
    println(y)
  }

  var i = 0;
  while i < 3 invariant i <= 3 decreases 3 - i {
    i = i + 1;
  }
  for j in 0..i + 1 invariant i == 3 {
    println(j);
  }
}
`
	got, err := format.Source("t.tgn", src)
	if err != nil {
		t.Fatal(err)
	}
	if got != want {
		t.Errorf("got:\n%s\nwant:\n%s\n%s", got, want, firstDiff(got, want))
	}
}

// Associated types: declarations in traits, bindings in impls,
// projections in types and static arguments, bounds on them in the
// brackets, kept in source order.
func TestFormatAssoc(t *testing.T) {
	src := `trait Iter {
  type Item;
  // the next one
  fn next(it: &Self) -> option[Self.Item]
  type Key: Ord + Copy;
}
impl[T: Copy] Iter for box[T] {
  fn next(b: &box[T]) -> option[T] = None
  type Item = T;
  type Key = (T as Iter).Item;
}
fn f[I: Iter, I.Item: Ord + Copy, (I as Iter).Key: Show](it: &I) -> arr(I.Item.Key) = arr_empty[T = I.Item](0)
`
	prog, perr := syntax.Parse(src)
	if perr != nil {
		t.Fatal(perr)
	}
	roundTrip(t, "assoc", prog)
	out := format.Program(prog)
	for _, want := range []string{"  type Item;\n  // the next one\n  fn next", "  type Key: Ord + Copy;\n}", "  type Item = T;\n  type Key = (T as Iter).Item;\n}",
		"fn f[I: Iter, I.Item: Ord + Copy, (I as Iter).Key: Show](it: &I) -> arr(I.Item.Key)"} {
		if !strings.Contains(out, want) {
			t.Errorf("formatted output lacks %q:\n%s", want, out)
		}
	}
	// Instantiation substitutes the base and resolves the projection.
	d := prog.Decls[len(prog.Decls)-1]
	inst := syntax.InstantiateWith(d, map[string]syntax.TypeExpr{"I": &syntax.TNamed{Name: "ctr"}}, func(p *syntax.TProj) syntax.TypeExpr {
		if b, ok := p.Base.(*syntax.TNamed); ok && b.Name == "ctr" {
			return &syntax.TInt{}
		}
		return nil
	})
	if got := syntax.TypeString(inst.Params[0].Ty) + " " + syntax.TypeString(inst.Ret.Tys[0]); got != "&ctr arr(int.Key)" {
		t.Errorf("instance types: %s", got)
	}
}

// Equality constraints and trait objects that fix associated types
// print as written and survive cloning.
func TestFormatAssocEq(t *testing.T) {
	src := `fn f[T: Copy, I: Iter[Item = vec[T]] + Show, J: Iter, J.Item: Table[Key = int, Value = T]](it: &I, d: &dyn Iter[Item = T]) -> int {
  let e = dyn Iter[Item = int](3);
  0
}
`
	prog, perr := syntax.Parse(src)
	if perr != nil {
		t.Fatal(perr)
	}
	roundTrip(t, "assoc_eq", prog)
	out := format.Program(prog)
	for _, want := range []string{"fn f[T: Copy, I: Iter[Item = vec[T]] + Show, J: Iter, J.Item: Table[Key = int, Value = T]](it: &I, d: &dyn Iter[Item = T])",
		"dyn Iter[Item = int](3)"} {
		if !strings.Contains(out, want) {
			t.Errorf("formatted output lacks %q:\n%s", want, out)
		}
	}
	d := prog.Decls[0]
	inst := syntax.Instantiate(d, map[string]syntax.TypeExpr{"T": &syntax.TInt{}})
	if got := syntax.TypeString(inst.Params[1].Ty); got != "&dyn Iter[Item = int]" {
		t.Errorf("instance type: %s", got)
	}
	ps := syntax.CloneParams(d.TypeParams)
	if got := syntax.EqsString("Iter", ps[1].Eqs, syntax.TypeString); got != "[Item = vec[T]]" {
		t.Errorf("cloned constraints: %s", got)
	}
}

// A plain trait bound ('A: Iter', parsed as a static parameter) before
// an equality constraint that names it keeps its place, in a function's
// brackets and an impl's.
func TestFormatEqOrder(t *testing.T) {
	src := `fn chain[A: Iter, B: Iter[Item = A.Item]](a: A, b: B) -> int = 0

impl[A: Iter, B: Iter[Item = A.Item]] Iter for chained[A, B] {
  type Item = A.Item;
}
`
	prog, perr := syntax.Parse(src)
	if perr != nil {
		t.Fatal(perr)
	}
	out := format.Program(prog)
	for _, want := range []string{"fn chain[A: Iter, B: Iter[Item = A.Item]](a: A, b: B)",
		"impl[A: Iter, B: Iter[Item = A.Item]] Iter for chained[A, B]"} {
		if !strings.Contains(out, want) {
			t.Errorf("formatted output lacks %q:\n%s", want, out)
		}
	}
}

// Chains of method calls that do not fit are broken before every call;
// the result is stable, also when the source was already broken.
func TestFormatChain(t *testing.T) {
	for _, c := range []struct{ name, src, want string }{
		{"short chains go on one line", `fn f(v: &vec[int]) {
  v
    .one(1)
    .two(2);
}
`, `fn f(v: &vec[int]) {
  v.one(1).two(2);
}
`},
		{"a plain receiver keeps the first call", `fn f(a: &app) {
  a.log.info("something quite long").number("number", 12345).text("text", a.text)?.done();

  a.more();
}
`, `fn f(a: &app) {
  a.log.info("something quite long")
    .number("number", 12345)
    .text("text", a.text)?
    .done();

  a.more();
}
`},
		{"a call as the receiver stands alone", `fn f() -> json =
  json_object().with("id", JInt(o.id)).with("item", JStr(copy(o.item))).with("n", JInt(1)).data[0]
`, `fn f() -> json =
  json_object()
    .with("id", JInt(o.id))
    .with("item", JStr(copy(o.item)))
    .with("n", JInt(1)).data[0]
`},
		{"fields before a call go with it; a result that ends in '?'", `fn f() -> result[int, text] {
  let x = 1;
  first_function_of_the_chain(x, "with text").inner.value.second_function(x, "more text")?
}
`, `fn f() -> result[int, text] {
  let x = 1;
  first_function_of_the_chain(x, "with text")
    .inner.value.second_function(x, "more text")?
}
`},
		{"one call is not a chain", `fn f() {
  let t = receiver.only_one_call("a text that is far too long to fit on a line of eighty columns");
}
`, `fn f() {
  let t = receiver.only_one_call("a text that is far too long to fit on a line of eighty columns");
}
`},
		{"a match arm", `fn f(x: option[int]) {
  match x {
    Some(v) => out.log_info("the value that was found").log_int("value", v).log_end(),
    None => {}
  }
}
`, `fn f(x: option[int]) {
  match x {
    Some(v) => out.log_info("the value that was found")
      .log_int("value", v)
      .log_end(),
    None => {}
  }
}
`},
		{"a closure with a block does not break a chain that fits", `fn f() {
  list.each(|x: int| {
    println(x);
    println(x + 1);
  }).done();
}
`, `fn f() {
  list.each(|x: int| {
    println(x);
    println(x + 1);
  }).done();
}
`},
		{"a group in parentheses is a receiver", `fn f() {
  (first_function_of_the_chain(x, "with a text").second_function(x, "more text")).third(x);
}
`, `fn f() {
  (first_function_of_the_chain(x, "with a text").second_function(x, "more text"))
    .third(x);
}
`},
	} {
		got, err := format.Source("t.tgn", c.src)
		if err != nil {
			t.Errorf("%s: %v", c.name, err)
			continue
		}
		if got != c.want {
			t.Errorf("%s:\n%s\nwant:\n%s", c.name, got, c.want)
		}
		if again, err := format.Source("t.tgn", got); err != nil || again != got {
			t.Errorf("%s: not stable: %v\n%s", c.name, err, again)
		}
	}
}

// Parts of arrays and borrowed locals.
func TestFormatViews(t *testing.T) {
	src := "fn main() {\n  let  t=& v.data [i] ;\n  f(a[0 ..i+1], a[ i+1..len( a )][1..2]);\n  let u =&a[(if c {0} else {1})..n];\n}\n"
	want := "fn main() {\n  let t = &v.data[i];\n  f(a[0..i + 1], a[i + 1..len(a)][1..2]);\n  let u = &a[(if c { 0 } else { 1 })..n];\n}\n"
	got, err := format.Source("t.tgn", src)
	if err != nil {
		t.Fatal(err)
	}
	if got != want {
		t.Errorf("got:\n%s\nwant:\n%s", got, want)
	}
}
