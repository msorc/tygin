package load_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/load"
)

func TestUnknownNameHints(t *testing.T) {
	t.Setenv("TYGIN_STD", "")
	res, err := load.LoadSource("a.tgn", "import \"std/hash\"\nfn main() { }\n", load.Options{})
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct{ msg, want string }{
		{"unknown function 'vec_new'", `'vec_new' is in std/vec: add import "std/vec"`},
		{"unknown function 'vc_push'", `did you mean 'vec_push'? it is in std/vec: add import "std/vec"`},
		{"unknown type 'vec'", `'vec' is in std/vec`},
		{"unknown function 'zzzzzzzz'", ""},
		{"unknown function 'ab'", ""},
	} {
		out := res.Render(diag.Errorf(diag.Pos{Line: 2, Col: 1}, "%s", c.msg), false)
		if c.want == "" {
			if strings.Contains(out, "= ") {
				t.Errorf("%s: unexpected note\n%s", c.msg, out)
			}
			continue
		}
		if !strings.Contains(out, c.want) {
			t.Errorf("%s: want %q in\n%s", c.msg, c.want, out)
		}
	}
}

func TestUnknownNameHintFollowsTygingStd(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "mine.tgn"), []byte("pub fn only_mine() -> int = 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Setenv("TYGIN_STD", dir)
	res, err := load.LoadSource("a.tgn", "fn main() { }\n", load.Options{})
	if err != nil {
		t.Fatal(err)
	}
	out := res.Render(diag.Errorf(diag.Pos{Line: 1, Col: 1}, "unknown function 'only_mine'"), false)
	if !strings.Contains(out, `add import "std/mine"`) {
		t.Errorf("%s", out)
	}
}
