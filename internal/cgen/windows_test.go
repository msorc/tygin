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

// What Windows lacks is found where main can reach it, also through
// function values, closures, trait objects and the standard library, and
// nowhere else.
func TestUnsupportedOnWindows(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil {
		t.Skip("needs z3")
	}
	const dial = `
fn dial() -> bool =
  match connect_tcp("localhost", 80) {
    ConnectFailed(code) => false,
    Connected(c) => close_conn(c),
  }
`
	for _, c := range []struct{ name, src, want string }{
		{"dead", dial + "fn main() {\n  println(1);\n}\n", ""},
		{"call", dial + "fn main() {\n  println(dial());\n}\n", "3 connect_tcp: programs for Windows have no sockets"},
		{"value", dial + "fn main() {\n  let d = dial;\n  println(d());\n}\n", "3 connect_tcp: programs for Windows have no sockets"},
		{"closure", dial + "fn main() {\n  let d = || dial();\n  println(d());\n}\n", "3 connect_tcp: programs for Windows have no sockets"},
		{"dyn", dial + `
trait Asks {
  fn ask(x: &Self) -> bool;
}
impl Asks for int {
  fn ask(x: &int) -> bool = dial()
}
fn main() {
  let d = dyn Asks(3);
  println(ask(d));
  free(d);
}
`, "3 connect_tcp: programs for Windows have no sockets"},
		{"chmod", "fn main() {\n  println(chmod(\"/tmp/x\", 420));\n}\n", "2 chmod: programs for Windows have no permission bits and owners of files"},
		{"std", `import "std/http_client"
fn main() {
  match http_get(text_of("http://localhost/")) {
    Ok(r) => free(r),
    Err(e) => free(e),
  }
}
`, "3 connect_t"},
	} {
		t.Run(c.name, func(t *testing.T) {
			file := filepath.Join(t.TempDir(), "p.tgn")
			if err := os.WriteFile(file, []byte(c.src), 0o644); err != nil {
				t.Fatal(err)
			}
			res, err := load.Load(file, load.Options{})
			if err != nil {
				t.Fatal(err.Msg)
			}
			solver, serr := static.NewSolver()
			if serr != nil {
				t.Fatal(serr)
			}
			if errs := check.Check(res.Prog, solver); len(errs) > 0 {
				t.Fatalf("%v: %s", errs[0].Pos, errs[0].Msg)
			}
			if errs := cgen.Unsupported(res.Prog, "linux"); errs != nil {
				t.Errorf("on Linux: %v", errs)
			}
			got := ""
			if errs := cgen.Unsupported(res.Prog, "windows"); len(errs) > 0 {
				got = strings.Join([]string{strings.Split(errs[0].Pos.String(), ":")[0], errs[0].Msg}, " ")
			}
			if c.want == "" && got != "" || !strings.HasPrefix(got, c.want) {
				t.Errorf("got %q, want %q", got, c.want)
			}
			if guarded := strings.HasPrefix(cgen.GenerateFile(res.Prog, file, cgen.NoLines), "#ifdef _WIN32\n#error"); guarded != (c.want != "") {
				t.Errorf("the C has an #error for Windows: %v", guarded)
			}
		})
	}
}
