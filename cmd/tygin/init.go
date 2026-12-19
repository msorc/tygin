package main

import (
	"bytes"
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"

	"github.com/msorc/tygin"
	"github.com/msorc/tygin/internal/pkg"
)

// 'tygin init' (docs/tooling.md, "Starting a project").

const initUsage = `usage: tygin init [-name NAME] [-skill] [DIR]
  Starts a project in DIR (default: the current directory, made if it does
  not exist): the manifest tygin.pkg, main.tgn with a test, .gitignore, and
  in .claude/skills/tygin the skill that teaches a coding agent the Tygin of
  this compiler. Files that exist are left alone.
  -name NAME  the package's name, such as github.com/you/project
              (default: the directory's name)
  -skill      write only the skill, replacing files of an older version
`

const initMain = `// The contract is all that a caller knows of largest: 'tygin check' proves
// it for every array, and main and the test rely on it.
fn largest(a: &arr(int, n)) -> (r: int)
  requires n > 0
  ensures forall k :: 0 <= k && k < n ==> a[k] <= r
{
  var r = a[0];
  for i in 1..n invariant forall k :: 0 <= k && k < i ==> a[k] <= r {
    if a[i] > r {
      r = a[i];
    }
  }
  r
}

fn main() {
  let a = arr_new(3, 10);
  a[1] = 42;
  println(largest(a));
  free(a);
}

test fn largest_is_an_element() {
  let a = arr_new(3, -5);
  a[2] = -1;
  expect_eq(largest(a), -1);
  free(a);
}
`

// initIgnore names the binary that 'tygin build main.tgn' writes.
const initIgnore = "/main\n"

// runInit implements 'tygin init': exit status 1 if a file cannot be
// written, 2 for bad usage.
func runInit(args []string, stdout, stderr io.Writer) int {
	fset := flag.NewFlagSet("init", flag.ContinueOnError)
	fset.SetOutput(stderr)
	fset.Usage = func() { fmt.Fprint(stderr, initUsage) }
	name := fset.String("name", "", "")
	skillOnly := fset.Bool("skill", false, "")
	if err := fset.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	if fset.NArg() > 1 || *skillOnly && *name != "" {
		fset.Usage()
		return 2
	}
	dir := "."
	if fset.NArg() == 1 {
		dir = fset.Arg(0)
	}
	var err error
	if *skillOnly {
		err = updateSkill(dir, stdout)
	} else {
		err = initProject(dir, *name, stdout)
	}
	if err != nil {
		fmt.Fprintln(stderr, "tygin init:", err)
		return 1
	}
	return 0
}

func initProject(dir, name string, out io.Writer) error {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return err
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	if name == "" {
		name = filepath.Base(abs)
	}
	manifest := filepath.Join(dir, pkg.ManifestName)
	if exists(manifest) {
		fmt.Fprintf(out, "kept  %s\n", manifest)
	} else {
		if _, err := pkg.Init(dir, name); err != nil {
			return fmt.Errorf("%w (-name NAME)", err)
		}
		fmt.Fprintf(out, "wrote %s for package %s\n", manifest, name)
	}
	for _, f := range []struct{ name, text string }{{"main.tgn", initMain}, {".gitignore", initIgnore}} {
		file := filepath.Join(dir, f.name)
		if exists(file) {
			fmt.Fprintf(out, "kept  %s\n", file)
			continue
		}
		if err := os.WriteFile(file, []byte(f.text), 0o644); err != nil {
			return err
		}
		fmt.Fprintf(out, "wrote %s\n", file)
	}
	// The skill is kept or written as a whole: its files refer to each other.
	if skill := filepath.Join(dir, filepath.FromSlash(tygin.SkillDir)); exists(skill) {
		fmt.Fprintf(out, "kept  %s ('tygin init -skill' updates it to this compiler's)\n", skill)
		return nil
	}
	return updateSkill(dir, out)
}

// updateSkill writes the skill's files where they differ from this
// compiler's, and names files of the directory that are not part of it.
func updateSkill(dir string, out io.Writer) error {
	root := filepath.Join(dir, filepath.FromSlash(tygin.SkillDir))
	skill := tygin.Skill()
	wrote, same := 0, 0
	err := fs.WalkDir(skill, ".", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		file := filepath.Join(root, filepath.FromSlash(path))
		if d.IsDir() {
			return os.MkdirAll(file, 0o755)
		}
		want, err := fs.ReadFile(skill, path)
		if err != nil {
			return err
		}
		if got, err := os.ReadFile(file); err == nil && bytes.Equal(got, want) {
			same++
			return nil
		}
		wrote++
		return os.WriteFile(file, want, 0o644)
	})
	if err != nil {
		return err
	}
	if wrote == 0 {
		fmt.Fprintf(out, "kept  %s: it is this compiler's\n", root)
	} else {
		fmt.Fprintf(out, "wrote %s (%d files", root, wrote)
		if same > 0 {
			fmt.Fprintf(out, ", %d unchanged", same)
		}
		fmt.Fprintln(out, ")")
	}
	return filepath.WalkDir(root, func(file string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		rel, err := filepath.Rel(root, file)
		if err != nil {
			return err
		}
		if _, err := fs.Stat(skill, filepath.ToSlash(rel)); err != nil {
			fmt.Fprintf(out, "note: %s is not part of this compiler's skill; delete it if an older version left it\n", file)
		}
		return nil
	})
}

// exists also sees a symbolic link that leads nowhere.
func exists(file string) bool {
	_, err := os.Lstat(file)
	return err == nil
}
