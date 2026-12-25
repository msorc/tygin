package lsp

import (
	"path/filepath"
	"runtime"
	"testing"
)

func TestURIs(t *testing.T) {
	want := map[string]string{"file:///a/b%20c/x.tgn": "/a/b c/x.tgn", "file://localhost/a/x.tgn": "/a/x.tgn"}
	if runtime.GOOS == "windows" {
		want = map[string]string{
			"file:///c%3A/b%20c/x.tgn":    `c:\b c\x.tgn`, // as VS Code writes it
			"file:///C:/x.tgn":            `C:\x.tgn`,
			"file://host/share/dir/x.tgn": `\\host\share\dir\x.tgn`,
		}
	}
	for uri, path := range want {
		if got := uriToPath(uri); got != path {
			t.Errorf("uriToPath(%q) = %q, want %q", uri, got, path)
		}
		if got := uriToPath(pathToURI(path)); got != path {
			t.Errorf("%q came back as %q", path, got)
		}
	}
	if abs, _ := filepath.Abs("x y.tgn"); uriToPath(pathToURI("x y.tgn")) != abs {
		t.Errorf("a relative path gives %q", pathToURI("x y.tgn"))
	}
}
