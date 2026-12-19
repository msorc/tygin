package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
)

func doc(t *testing.T, args ...string) (string, string, int) {
	t.Helper()
	t.Setenv("TYGIN_STD", "")
	var out, errb bytes.Buffer
	code := runDoc(args, &out, &errb)
	return out.String(), errb.String(), code
}

func TestDocList(t *testing.T) {
	out, _, code := doc(t)
	if code != 0 || !strings.Contains(out, "std/vec ") || !strings.Contains(out, "Growable vectors.") ||
		!strings.Contains(out, "float32 version of std/vec3 (generated)") {
		t.Errorf("code %d\n%s", code, out)
	}
}

func TestDocModuleAndName(t *testing.T) {
	out, _, code := doc(t, "std/vec", "vec_push")
	want := "-- std/vec\n\n// vec_push moves x in at the end."
	if code != 0 || !strings.HasPrefix(out, want) || !strings.Contains(out, "pub fn vec_push[T: type](v: vec[T](n, c), x: T)") ||
		!strings.Contains(out, "\n  ensures same_value(r.data[n], x)") || strings.Contains(out, "vec_pop") {
		t.Errorf("code %d\n%s", code, out)
	}
	whole, _, _ := doc(t, "vec")
	if !strings.Contains(whole, "pub type vec[T: type](n, c)") || !strings.Contains(whole, "pub fn vec_pop") {
		t.Errorf("module:\n%s", whole)
	}
	again, _, _ := doc(t, "std/vec")
	if again != whole {
		t.Errorf("output differs between runs")
	}
}

func TestDocByNameVariantsAndTraits(t *testing.T) {
	out, _, code := doc(t, "Hash")
	if code != 0 || !strings.Contains(out, "-- std/hash") || !strings.Contains(out, "pub trait Hash {") {
		t.Errorf("code %d\n%s", code, out)
	}
	out, _, code = doc(t, "vec_push")
	if code != 0 || !strings.HasPrefix(out, "-- std/vec\n") {
		t.Errorf("code %d\n%s", code, out)
	}
}

func TestDocFile(t *testing.T) {
	dir := t.TempDir()
	f := filepath.Join(dir, "m.tgn")
	src := "// Mine.\n\n// double doubles.\npub fn double(x: int) -> int ensures result == 2 * x = x * 2\n\nfn hidden() { }\npub enum color { red, green }\n"
	if err := os.WriteFile(f, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	out, _, code := doc(t, f)
	if code != 0 || !strings.Contains(out, "// double doubles.\npub fn double(x: int) -> int\n  ensures result == 2 * x") ||
		strings.Contains(out, "hidden") || !strings.Contains(out, "pub enum color { red, green }") || !strings.Contains(out, "// Mine.") {
		t.Errorf("code %d\n%s", code, out)
	}
	out, _, code = doc(t, f, "green")
	if code != 0 || !strings.Contains(out, "pub enum color") {
		t.Errorf("variant: code %d\n%s", code, out)
	}
}

func TestDocErrors(t *testing.T) {
	for _, c := range []struct {
		args []string
		want string
	}{
		{[]string{"vec_psh"}, "did you mean 'vec_push' of std/vec?"},
		{[]string{"std/vc"}, "did you mean 'std/vec'?"},
		{[]string{"vec", "vec_psh"}, "did you mean 'vec_push'?"},
		{[]string{"nofile.tgn"}, "no such file"},
	} {
		_, errs, code := doc(t, c.args...)
		if code != 1 || !strings.Contains(errs, c.want) {
			t.Errorf("%v: code %d, stderr %q", c.args, code, errs)
		}
	}
	if _, _, code := doc(t, "-bogus"); code != 2 {
		t.Errorf("flag: code %d", code)
	}
}

func TestDocSearch(t *testing.T) {
	out, _, code := doc(t, "-search", "push", "back")
	lines := strings.Split(strings.TrimSpace(out), "\n")
	if code != 0 || len(lines) == 0 || !strings.HasPrefix(lines[0], "std/deque") || !strings.Contains(lines[0], "deque_push_back") {
		t.Errorf("code %d\n%s", code, out)
	}
	again, _, _ := doc(t, "-search", "push", "back")
	if again != out {
		t.Errorf("search order is not stable")
	}
	if _, _, code := doc(t, "-search", "zzzqqq"); code != 1 {
		t.Errorf("no match: code %d", code)
	}
}

// The hints are notes of the rendered error: check the three files of
// tests/fail whose errors carry one.
func TestUnknownNameHintsRendered(t *testing.T) {
	t.Setenv("TYGIN_STD", "")
	solver, err := static.NewSolver()
	if err != nil {
		t.Skip("no solver:", err)
	}
	for file, want := range map[string]string{
		"unknown_std_import.tgn": `'vec_new' is in std/vec: add import "std/vec"`,
		"unknown_std_typo.tgn":   `did you mean 'vec_push'? it is in std/vec: add import "std/vec"`,
		"unknown_name_typo.tgn":  `did you mean 'total_len'?`,
	} {
		res, lerr := load.Load("../../tests/fail/"+file, load.Options{})
		if lerr != nil {
			t.Fatal(res.Render(lerr, false))
		}
		var got strings.Builder
		for _, e := range check.Check(res.Prog, solver) {
			got.WriteString(res.Render(e, false))
		}
		if !strings.Contains(got.String(), want) {
			t.Errorf("%s: want %q in\n%s", file, want, got.String())
		}
	}
}

// A package import path inside a project (tests/pkg/app replaces the
// package by a local directory).
func TestDocPackagePath(t *testing.T) {
	old, _ := os.Getwd()
	if err := os.Chdir("../../tests/pkg/app"); err != nil {
		t.Fatal(err)
	}
	defer os.Chdir(old)
	out, _, code := doc(t, "example.com/demo/geom/shapes")
	if code != 0 || !strings.Contains(out, "// Rectangles of bounded sides") || !strings.Contains(out, "pub fn area(r: &rect(w, h)) -> int(w * h)") ||
		!strings.Contains(out, "  ensures 0 <= r && r <= 1000000") {
		t.Errorf("code %d\n%s", code, out)
	}
	out, _, code = doc(t, "example.com/demo/geom/shapes", "side")
	if code != 0 || strings.Contains(out, "area") || !strings.Contains(out, "pub fn side") {
		t.Errorf("code %d\n%s", code, out)
	}
	if _, errs, code := doc(t, "example.com/demo/nope/x"); code != 1 || errs == "" {
		t.Errorf("unknown package: code %d %q", code, errs)
	}
}

// Private fields are not listed: another file cannot use them.
func TestDocPrivateFields(t *testing.T) {
	out, _, _ := doc(t, "std/args", "args")
	if !strings.HasSuffix(out, "pub type args {\n  pub rest: arr(text),\n  // private fields\n}\n") {
		t.Errorf("%s", out)
	}
	out, _, _ = doc(t, "std/deque", "deque") // all private, with a 'requires'
	if !strings.HasSuffix(out, "\n{\n  // private fields\n}\n") {
		t.Errorf("%s", out)
	}
	f := filepath.Join(t.TempDir(), "m.tgn")
	if err := os.WriteFile(f, []byte("pub type p { pub x: int }\npub type q { y: int }\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	out, _, _ = doc(t, f)
	if !strings.Contains(out, "pub type p {\n  pub x: int,\n}\n\npub type q {\n  // private fields\n}\n") {
		t.Errorf("%s", out)
	}
}
