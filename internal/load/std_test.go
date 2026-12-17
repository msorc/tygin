package load_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/load"
)

func TestStdImport(t *testing.T) {
	t.Setenv("TYGIN_STD", "")
	opt := memFS(map[string]string{
		"deep/dir/app.tgn": "import \"std/hashmap\" as hm\nimport \"std/vec\"\nfn main() { }\n",
	})
	res, err := load.Load("deep/dir/app.tgn", opt)
	if err != nil {
		t.Fatal(res.Render(err, false))
	}
	var paths []string
	for _, f := range res.Files {
		paths = append(paths, f.Path)
	}
	if got := strings.Join(paths, " "); got != "std/hash.tgn std/hashmap.tgn std/vec.tgn deep/dir/app.tgn" {
		t.Errorf("files = %s", got)
	}
}

func TestStdUnknownAndOverride(t *testing.T) {
	t.Setenv("TYGIN_STD", "")
	_, err := load.LoadSource("a.tgn", "import \"std/nope\"\nfn main() { }\n", load.Options{})
	if err == nil || !strings.Contains(err.Msg, `unknown standard library module "nope"`) || !strings.Contains(strings.Join(err.Notes, " "), "vec") {
		t.Errorf("err = %v", err)
	}
	dir := t.TempDir()
	if werr := os.WriteFile(filepath.Join(dir, "mine.tgn"), []byte("pub fn mine() -> int = 1\n"), 0o644); werr != nil {
		t.Fatal(werr)
	}
	t.Setenv("TYGIN_STD", dir)
	res, err := load.LoadSource("a.tgn", "import \"std/mine\"\nfn main() { println(mine()); }\n", load.Options{})
	if err != nil {
		t.Fatal(res.Render(err, false))
	}
	if f := res.File("std/mine.tgn"); !f.Std || f.Disk != filepath.Join(dir, "mine.tgn") {
		t.Errorf("file = %+v", f)
	}
}
