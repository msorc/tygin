# Tooling: projects, imports, formatter, language server, tests

## Starting a project

`tygin init [DIR]` makes `DIR` (default: the current directory) a project:

| File | What it is |
|---|---|
| `tygin.pkg` | the manifest of the [package](packages.md): its name (`-name NAME`, default the directory's name) and version |
| `main.tgn` | a program with a contract and a `test fn`, ready for `tygin test` and `tygin run main.tgn` |
| `.gitignore` | the binary of `tygin build main.tgn` |
| `.claude/skills/tygin/` | the skill: how to write Tygin, for coding agents that read such files |

It never overwrites anything. Each line of its output says `wrote` or `kept`,
and what is there already is kept, the skill as a whole:

```text
$ tygin init
wrote tygin.pkg for package myapp
kept  main.tgn
wrote .gitignore
wrote .claude/skills/tygin (24 files)
```

`tygin init -service [DIR]` starts with a whole program in place of the small
`main.tgn`: the [stockroom](service.md), a REST service over SQLite in five files with
an end-to-end test, to change into your own. Its files import each other, so
all are written or none: if `DIR` has a different file of one of these names,
that is an error. Only the `main.tgn` of a plain `tygin init` is replaced, and
only if nobody has changed it.

```sh
tygin init -service shop
cd shop
tygin test
tygin run main.tgn -- --port 8080
```

The skill is embedded in the compiler, so it describes the language and the
library of that very version. After an upgrade, `tygin init -skill [DIR]`
replaces its files by the new ones and touches nothing else; it names files in
the directory that are not part of the skill, such as those of an older
version, for you to delete.

`tygin init` is the only command that creates a manifest; `tygin pkg` works on
an existing one.

## Files and imports

A program can be split into several files. A file may start with
`import` lines; each one makes the **`pub` declarations** of another
file visible in this one, under their own names or, with `as`, behind a
prefix ([qualified imports](#qualified-imports)):

```tygin
import "lib/ints"        // lib/ints.tgn, next to this file
import "lib/arrays.tgn"  // the extension is optional
```

The rules:

- A path is relative to the directory of the file that contains the
  `import` (an absolute path also works). `.tgn` is added if missing.
- `link "m"` and `link "glue.c"` lines (C libraries and C files for the
  build, [Calling C](language/ffi.md)) go with the imports, before all
  declarations; a `link` path is also relative to its file.
- `import` lines come before all declarations; an optional `;` may end
  them.
- Each file is loaded once, however many files import it.
- Import cycles are errors (`import cycle: a.tgn imports b.tgn
  imports a.tgn`), reported at the import that closes the cycle.

### Visibility: `pub`

A top-level declaration is private to its file unless it is marked
`pub`. A file sees its own declarations and the `pub` ones of the files
it imports, and nothing else:

```tygin
// lib/area.tgn
pub fn square_area(s: int) -> (r: int)
  requires 0 <= s && s <= 1000
  ensures r == s * s
= square(s)

fn square(s: int) -> (r: int)  // a helper: private to lib/area.tgn
  requires 0 <= s && s <= 1000
  ensures r == s * s
= s * s
```

- `pub` goes before `fn`, `spec fn`, `lemma`, `axiom`, `checked fn` and
  the other function forms, `type`, `enum`, `trait`, `const`,
  `extern fn`, `extern type` and `extern struct`, and before each
  function of an `impl T { ... }` block, and before a record's fields
  (`pub id: int`; a field without it is used only in its record's file
  and `impl` blocks: [Records](language/records.md#private-fields)). An enum's variants are `pub`
  with the enum, a trait's methods with the trait. An impl of a trait
  and an `operator` line take no `pub`: they apply wherever their trait
  and types are visible. `main`, `test fn` and `bench fn` take none
  either.
- **Imports are not transitive.** If `app` imports `arrays` and
  `arrays` imports `ints`, `app` sees nothing of `ints` until it imports
  it too; the error says which import to add:

```
error: 'one' is declared in tests/fail/lib/vis_base.tgn, which this file does not import
  --> tests/fail/visibility_transitive.tgn:5:32
  |
5 | fn main() { println(api(1) + one()); }
  |                                ^
  = add 'import "lib/vis_base"' (imports are not transitive: a file sees only what it imports itself)
```

- `pub import "x"` passes the `pub` names of `x` on: a file that
  imports this one sees them as if it imported `x` itself. A file that
  gathers others under one import is made of `pub import` lines
  ([apps/lib/measure.tgn](../apps/lib/measure.tgn)). `pub import` takes
  no `as`.
- Naming a private declaration of another file is an error
  (`'helper' is private to lib/vis_lib.tgn`) with a note on where to
  write `pub`.
- The signature of a `pub` function names only `pub` types: a caller
  could not otherwise name what it passes or gets back. Its contract may
  name private `spec fn`s, which callers then carry along without
  stating them themselves: `std/hashmap` keeps the parts of the map's
  invariant that only the library reads behind private predicates.
- Names of different files clash only where they meet. Two files may
  each have a private `helper`, and the file that imports both may
  declare a third ([apps/shapes.tgn](../apps/shapes.tgn)). A name that
  two imported files both make visible is an error where it is used
  (import one of them with `as`), and so is a declaration named like
  one the file imports:

```
error: 'twice' is also declared in tests/fail/lib/dup_lib.tgn, which this file imports
  --> tests/fail/import_duplicate.tgn:6:1
  |
6 | fn twice(x: int) -> int = x + x
  | ^
  = declared at tests/fail/lib/dup_lib.tgn:4:5; rename one of them, or import tests/fail/lib/dup_lib.tgn with 'as'
```

- A method call `x.f(...)` names `f` like a call `f(x, ...)`: from the
  file's own declarations and those it imports. When no such function is
  visible, it calls a field `f` of function type.
- Diagnostics, hover and generated C name a declaration that another
  file of the program also declares with a prefix made from its file
  name (`area.square`, `perimeter.square`), the way qualified imports
  do; all other names keep their spelling.

### The standard library

An import path that starts with `std/` names a module of the standard
library: `import "std/vec"`, `import "std/hashmap" as hm`. It works
from any file in any directory, because the library (the `.tgn` files of
the repository's [std/](../std) directory) is embedded in the `tygin`
binary. The modules are `vec`, `map`, `set`, `deque`, `hashmap`, `hash`,
`slotmap` and `order` ([collections](language/collections.md)), `iter`
([iterators](language/iterators.md)), `default`
([traits](language/traits.md#static-methods)), `mset` and `perm`
([specifications](language/specs.md)), `time` and `tz`, `utf8`, `json`,
`bytes` and `files` ([texts and files](language/text-and-files.md)),
`text`, `path` and `args` ([text tools](language/text-tools.md)),
`math` and `mathf` ([floats](language/floats.md)), and `vec2`, `vec3`,
`mat3`, `mat4`, `quat`, `geom`, `bvh`, `grid3`, `predicates` and
`predicates_float` with their `f32` twins (`vec2f`, ...;
[geometry](language/geometry.md)). Diagnostics
inside them name the file `std/vec.tgn`. An unknown module is an error
that lists the available ones:

```
error: unknown standard library module "vecs"
  = available: bvh, bvhf, bytes, default, deque, files, geom, ... vec3, vec3f
```

A name used without its import, or a guessed one, is repaired where it is
made: the error names the module that declares it, or what was probably
meant, with its signature.

```
error: unknown function 'vec_new'
  = 'vec_new' is in std/vec: add import "std/vec"
    fn vec_new[T: Copy](init: T) -> vec[T](0, 16)
error: unknown function 'vec_append'
  = did you mean 'vec_push'? it is in std/vec: add import "std/vec"
    fn vec_push[T: type](v: vec[T](n, c), x: T) -> (r: vec[T](n + 1, _))
```

The note covers functions, types, constants, enum variants, traits, spec
fns and lemmas: the file's own, the `pub` ones of its imports, the
built-ins and what std declares `pub` (a name that several modules
declare lists each). A typo is found by its letters; another language's
word by its meaning: `append`, `length`, `contains`, `remove`,
`toString`, `strings.Split` and the like, with the module's prefix and the
type of the first argument, so `v.push(x)`, `len(m)` of a map and
`t.split(..)` find `vec_push`, `map_size` and `text_split`. There are at
most three suggestions, the best first, and none when nothing is close.
Unknown fields, variants, types, bounds and modules get the same note. A
call with the wrong number of arguments, or one of the wrong type, shows
the function's `signature:`. A module imported `as m` already gets `write
'm.name'`.

#### Looking up the library: `tygin doc`

`tygin doc` prints what a module offers without opening its source. It
needs no solver and no checkout: it reads the embedded std (or
`$TYGIN_STD`).

```
tygin doc                    # every std module, one line each
tygin doc std/vec            # the pub declarations of a module, in source order
tygin doc std/vec vec_push   # one declaration
tygin doc vec_push           # find a std declaration by name
tygin doc -search sort array # names and doc comments of all std, best match first
tygin doc lib/stock.tgn      # a file of your own, or a package import path
```

Each declaration prints its doc comment, its signature and its `requires`
and `ensures` on lines of their own; types and enums print their `pub`
fields (`// private fields` stands for the others) and variants, traits their methods, and trait impls their method
signatures. A bare word that is a std module name (`vec`) means the
module; any other bare word is looked up as a declaration, a variant or
a trait method. The output is plain text in a fixed order (source order
in a module; best match, then module, then source order in a search), so
`tygin doc std/vec > vec.api` committed at two revisions shows with
`git diff` which contracts changed. An unknown module or name exits 1
with a close suggestion.

`TYGIN_STD=/path/to/dir` replaces the embedded library by a directory of
`.tgn` files (to try a modified library). The language server then
links definitions into that directory; with the embedded copy it has no
file to open, so go-to-definition on a std name gives no location (hover
still works). Inside `std/`, files import each other by plain names
(`import "hash"`). Relative imports of your own files work as before; a
path starting with `std/` always means the library.

### Versioned packages

An import path that starts with a host name, such as
`import "github.com/you/geom/shapes" as geom`, names a file of a
versioned package: a git repository fetched at a tag `vX.Y.Z` into a
module cache by `tygin pkg get`, listed in the project's manifest
`tygin.pkg` and pinned (commit and content hash) in `tygin.lock`.
Loading never touches the network; it finds `tygin.pkg` by walking up
from the file, resolves the import to the cache and checks the hash.
Everything else on this page (`pub`, `as`, diagnostics, `overflow`
header lines) works the same for package files, which diagnostics name
`github.com/you/geom@v1.2.0/shapes.tgn`. See [Packages](packages.md).

### Qualified imports

`import "path" as name` keeps the file's `pub` declarations behind a
prefix: the importer writes `name.f(...)`, `name.T`, `name.T(i)`,
`name.V` (a variant, also in `match` arms) and `name.T { ... }`, and
nothing of the file is visible without the prefix. The importer's own names never clash
with the file's, so a program can define its own `max` next to
`ints.max` ([apps/inventory.tgn](../apps/inventory.tgn), with
[apps/lib/stock.tgn](../apps/lib/stock.tgn)):

```tygin
import "lib/stock" as stock
import "lib/ints" as ints

fn max(a: int, b: int) -> int = if a > b { a } else { b }

fn describe(l: stock.level) -> str =
  match l {
    stock.Empty => "empty",
    stock.Low => "low",
    stock.Plenty => "plenty",
  }
```

Inside the imported file nothing changes: it uses its own names without
a prefix. Diagnostics, hover and generated C name the declarations
`stock.take`, `stock.item` and so on. The rules:

- A qualified name is an import name, a `.` and a declaration of that
  file. A name after another `.` is a field (`o.price`), so `v.f` reads
  a field as before. A local variable that has the name of an import is
  shadowed by the import in `name.x`.
- `stock.nope(...)`, where the file declares no `nope`, is an error
  naming the file, with the closest declared name as a suggestion.
  Writing `take(...)` for a declaration of a file you imported as
  `stock` is an error that says to write `stock.take`.
- Declarations are always written unqualified: `fn stock.extra()` is an
  error.
- Qualified imports are not transitive: if `stock` imports `ints` (with
  or without `as`), the importer of `stock` does not see `stock.ints`.
  Import `ints` yourself to use it. `stock.f` names a `pub f` of
  `stock`, or one that `stock` passes on with `pub import`.
- A file is imported either with `as` everywhere or without it
  everywhere; mixing the two is an error that shows both imports. Two
  files may import the same file under different names; it is loaded
  once, and its declarations are named after the first import name the
  loader meets (with a number added if another file already uses that
  name, e.g. `ints2.max`).
- The same import name twice in one file is an error.
- `impl stock.item { ... }` in another file is allowed, as for plain
  imports: the rule is "functions in an `impl` block of the type".

The loader puts imported files first (in dependency order) and the
importing file last, so a lemma may call lemmas from the files it
imports, and an enum may be used in the payloads of enums declared after
it. Diagnostics name the file they point into, and so do notes that cite
a declaration in another file (`'stock.take' (lib/stock.tgn:25)
requires n <= q`, `in 'first[int]', needed at line 8:11 of the main
file`).

A file without `fn main` is a library. `tygin check lib.tgn` checks it
on its own (and says so), also as the files that import it will see it: a
`pub` declaration that names a private type is an error there, too
([visibility](#visibility-pub)). `build` and `run` need a `main`. Library
files are checked again, as part of the whole program, by everything that
imports them. [apps/scores.tgn](../apps/scores.tgn) imports
[apps/lib/ints.tgn](../apps/lib/ints.tgn) and
[apps/lib/arrays.tgn](../apps/lib/arrays.tgn); the libraries live in
a subdirectory so `tests/run.sh` does not try to run them as programs.

An `impl T` block may be in a different file from `type T`; the
encapsulation rule is still "only functions in an `impl T` block", not
"only functions in T's file".

## Checking

`tygin check FILE...` proves each file with what it imports, and prints
one `ok:` line for it, or its diagnostics. Without a file it checks the
[package](packages.md) the working directory is in: every `.tgn` file
under the directory of `tygin.pkg`, except those that another one
imports, because they are checked with it. The exit status is 1 if any
file fails, 2 for wrong usage.

With several files the output is grouped by file, in order. They share
one solver, so what they have in common is proved once, and an error in
a file that several import is shown once:

```text
$ tygin check a.tgn b.tgn
error: postcondition may not hold
  --> lib.tgn:1:57
  ...
a.tgn: 1 error(s)
b.tgn: 1 error(s), 1 shown above
2 of 2 file(s) failed
```

### JSON output

`tygin check -json` prints one JSON object per line on standard output:
each error and warning, also of a file that cannot be read or parsed, and
a summary at the end. The exit status is the same as without it.

```json
{"type":"diagnostic","file":"a.tgn","line":2,"column":44,"severity":"error","message":"array index may be out of bounds","notes":["'a' has length n"],"verdict":"refuted","goal":"0 <= i && i < n","counterexample":{"i":"-1","n":"0"}}
{"type":"summary","ok":false,"errors":1,"warnings":0,"obligations":2,"todos":0,"files":[{"file":"a.tgn","ok":false,"errors":1,"warnings":0,"obligations":2,"todos":0}]}
```

| Field | Meaning |
|---|---|
| `file`, `line`, `column` | as in the text: lines and columns (in bytes) from 1; line 0 for a problem that is not in a file, such as a missing solver |
| `severity` | `error` or `warning`; every warning is listed, while the text stops after three overflows |
| `notes` | the `=` lines of the text, without the goal and the counterexample |
| `verdict` | of a failed proof: `refuted` (the facts allow the goal to be false), `timeout` or `unknown` (the solver gave up) |
| `goal` | of a failed proof: what could not be proved |
| `counterexample` | the values of your names that break the goal, as text; with `"counterexample_partial": true` some facts about slices were left out to find it |
| `obligations` | the proofs sent to the solver: none if all were in the cache |
| `todos` | the calls of [`todo`](language/basics.md#ending-the-program-abort-todo-exit) |

In `files`, `errors` counts all errors of that file; the total counts the
ones printed. `tygin test -json` adds an object for each test,
`{"type":"test","file":..,"name":..,"ok":..,"output":..}`, with a
`reason` such as `exit status 4` if there is one, and `passed` and
`failed` in the summary.

## Formatter

```sh
tygin fmt FILE...          # rewrite the files in canonical style
tygin fmt -check FILE...   # list the files that would change; exit 1 if any
```

A file that does not parse is left alone and its error is printed (exit
status 2). The formatter only rearranges whitespace and comments, so the
formatted program always parses to the same syntax tree, and formatting
twice gives the same result as formatting once (`go test
./internal/format` checks both for every file in the repository, and
checks that the formatted examples still verify).

Everything in `examples/` and `apps/`, and every code block in `README.md`
and `docs/`, is in this style. `tests/run.sh` fails if an example or app
is not, so run `tygin fmt` on a file before committing it.

The style:

- Two spaces of indentation, one space around binary operators and after
  commas and colons, and one statement per line.
- Parentheses you wrote are kept. Others are added only where the grammar
  needs them.
- **Written on one line, kept on one line.** A block, `if`/`else`,
  `match` or enum body stays on one line if you wrote it on one line, it
  has no statements and no comments, and the line fits in 80 columns.
  Otherwise it is broken: one statement, arm or variant per line. A
  construct you broke over several lines stays broken.
- **Function, `type` and `while` headers.** The header with its
  `requires`, `ensures`, `decreases` and `invariant` clauses stays on one
  line if you wrote it that way and it fits in 80 columns. Otherwise each
  clause goes on its own line, indented one level, and the body's `{` (or
  `= expr`) starts a line of its own:

```tygin
fn clamp(x: int, lo: int, hi: int) -> (r: int)
  requires lo <= hi
  ensures lo <= r && r <= hi
{
  if x < lo { lo } else if x > hi { hi } else { x }
}
```

- A `= expr` body written on the header line stays there if it fits;
  otherwise it moves to the next line, indented one level (a `match` or
  `if` body may instead break after its first line).
- A long chain of one operator (`a + b + c`, `p && q && r`) in a
  statement or result is filled onto continuation lines that start with
  the operator.
- A chain of method calls that is the value of a statement, a result or
  the body of an arm goes on one line if it fits. Otherwise it is broken
  before every call; the first call stays with a plain receiver. A
  trailing `?`, field or index stays with its call. Other long
  expressions are not wrapped.

```tygin
fn log_order(out: log_handle, id: int, item: &text) {
  out.log_info("order received")
    .log_int("id", id)
    .log_text("item", item)
    .log_end();
}
```

- Record fields go one per line, with a trailing comma.
- Comments are kept. A comment on a line of its own stays before the
  declaration, statement, field or arm that follows it. A comment after
  code stays at the end of that line, and consecutive end-of-line
  comments are aligned. A comment in the middle of an expression moves to
  the end of the line where that expression ends.
- At most one blank line is kept between items, and none at the start or
  end of a block.

The repository's examples are not all in this style (several put
`print(...); println(...);` on one line); they are left as written.

## Language server

`tygin lsp` speaks the Language Server Protocol over stdin and stdout.
It supports:

- **Incremental sync**: the client sends only the edited ranges
  (positions in UTF-16 code units, as LSP requires).
- **Diagnostics** for every open file, from the parser, the loader and the
  checker, published after each change. Edits are debounced (250 ms) and
  checks run one at a time, so a burst of typing costs one check. The
  message holds the notes, including the counterexample. An error inside
  an imported file is shown on the `import` line that brought the file
  in, with a link (`relatedInformation`) to the real place. In a library
  file the "no `fn main`" error is not shown. Unsaved changes of open
  files are used when other open files import them.
- **Formatting** (`textDocument/formatting`), with the formatter above.
- **Hover on a local** (a parameter, `let`, `var`, tuple part, record or
  `match` binding, where it is bound or used) shows the type the checker
  inferred, with its index, and the facts known about that index at that
  point. In

  ```tygin
fn f(a: &arr(int, n), k: nat) -> int requires k < n {
  let j = k + 1;
  a[k] + j
}
```

  hovering over `j` shows `j: int(j)`, known here: `j == k + 1`, `k >= 0`, `k < n`.

  A `var` shows the type of its value at that point (inside a loop body:
  any value the invariant allows, so the facts are the invariant and the
  loop condition). In a generic function each instance is listed. The
  types come from the last check of the file, so they appear a moment
  after typing stops; a declaration with an error has types up to the
  error.
- **Hover** on a function, lemma, type, enum or variant name shows its
  declaration (and the file it comes from), also for qualified names
  like `stock.take`; on an import name it shows the import; on a static
  parameter of the enclosing function it shows its declared sort, and on
  `derive` the signatures that the line stands for.
- **Go to definition** for functions, types, enums, variants, parameters
  and locals (the binding the name refers to), across imported files,
  [packages](packages.md) included: their definitions open the read-only
  copy in the module cache.
- **Completion** of locals bound earlier in the function (with their
  inferred types), top-level functions, lemmas, `spec fn`s, types, enums
  and variants of the program and the files it imports, import names,
  built-ins and keywords. After `stock.` it offers the declarations of the
  file imported as `stock`; after `v.`, with `v` a local record, its
  fields.

- **Find references** (`textDocument/references`) for functions, lemmas,
  spec fns, types, enums, variants, traits and their methods, extern
  types, record fields, parameters (also the static parameters and result
  names of a declaration, and the `n` of `f[n = e]`) and locals (`let`,
  `var`, `for`, `match` and `select` arms, closures, quantifiers). Locals
  are scoped by block, so a shadowing `let x` is a different symbol from
  the `x` it hides. References are searched in the file, the files it
  imports and every other open file that shares a file with it; a
  qualified use `m.f` counts as a use of `f` in the file imported as `m`,
  and the `f` of a method call `x.f(..)` is a use of the function `f`
  (or of the field, when a record has a field `f` of function type: the
  checker's rule), so rename, references, definition and hover follow
  method calls.
- **Rename** (`textDocument/rename`, with `prepareRename`) changes the
  declaration and all references, in every file involved (unsaved
  buffers are used), and keeps the `m.` of qualified uses. It refuses
  keywords and built-ins (`println`, `len`, `option`, ...), `main`, anything
  declared in the standard library (`std/...`) or in a package from the
  module cache (`github.com/u/lib@v1.0.0/...`), a new name that is not an
  identifier or is a keyword or built-in, an `extern fn` without a
  `= "symbol"` (renaming it would change the C symbol), a field name
  that several types declare (the server has no types, so it cannot tell
  which one `x.f` means), and the index of a type or enum that is also
  read through a value (`r.n`). Every other rename is checked before it
  is offered: the server reloads the program with the edits and requires
  that every name still means what it meant, so a new name that clashes
  with a declaration, or is captured by or captures a local of the same
  name, is an error and not a broken program. A shorthand pattern
  `let order { id, price } = o;` becomes `id: new` when the local is
  renamed and `new: id` when the field is. A field or variant whose type
  has a `derive Json` without `id as "name"` changes its name in JSON too;
  the server shows a warning that says what to write to keep it.
- **Outline** (`textDocument/documentSymbol`: functions, impl and trait
  methods, enums with their variants, records with their fields, traits,
  extern types) and **workspace symbols** (`workspace/symbol`: a
  case-insensitive substring over the open files and what they import).
- **Quick fixes** (`textDocument/codeAction`), driven by the diagnostics
  the checker already gives:
  - "array `a` is never freed" (also texts, records and linear enums:
    "never used up"; files: "never closed") offers `free(a);` (or
    `close_file(f);`) after the last statement of the block that holds the
    `let`/`var`. It is offered only when that statement ends with `;`, so
    the block has no result expression the new line could get in front of.
  - an error with the note "'T' is only 'Ord' here, so its values must
    be used exactly once" (a generic copies or drops a value whose bound
    has no `Copy`) offers ` + Copy` after the bounds of `T` in the
    nearest `fn name[...]` or `impl[...]` that declares it.
  - "unknown variable/function `coutn`" offers the closest visible names
    (locals, declarations, built-ins) within an edit distance of 2.
  - "array index may be out of bounds" in a `while` loop without an
    `invariant` offers `invariant true` after the condition, for you to
    strengthen. (The bounds of counters are
    [inferred](language/loops.md#what-you-need-not-write).)

Possible int64 overflows ([overflow checking](language/overflow.md))
are **errors** by default, like any other failed proof. In a file whose
header says `overflow warn` they show as **warnings** (severity
Warning, so they do not mark the file as failing), and `overflow off`
hides them. `tygin lsp --warn-overflow` makes them warnings in every
file, `tygin lsp --no-check-overflow` hides them everywhere and
`tygin lsp --check-overflow` makes them errors even in files that say
`off` or `warn`. A contract that can never hold
([Diagnostics](diagnostics.md#contracts-that-can-never-hold)) is always a
warning.

References and rename resolve names from the token stream of each file
(scopes by braces, statement ends and arm bodies) instead of from checker
results, so they work while the program has errors; they need the file to
parse and load. Not supported yet: completion that knows block scopes (a
local bound in an earlier, closed block of the same function is still
offered), renaming an import alias, a field name shared by several types,
and renaming through the built-in prelude enums (`option`, `result`, ...).

### Neovim

With Neovim 0.11 or later:

```lua
vim.filetype.add({ extension = { tygin = "tygin" } })
vim.lsp.config("tygin", {
  cmd = { "tygin", "lsp" },
  filetypes = { "tygin" },
  root_markers = { ".git" },
})
vim.lsp.enable("tygin")
```

Then `vim.lsp.buf.format()` formats, `K` hovers, `gd` (or
`vim.lsp.buf.definition()`) jumps to a definition, `grr` (or
`vim.lsp.buf.references()`) lists references, `grn` (or
`vim.lsp.buf.rename()`) renames, `gra` (or `vim.lsp.buf.code_action()`)
offers the quick fixes and `<C-x><C-o>` completes.

### VS Code and similar editors

Any client that can start a language server from a command works; give
it the command `tygin lsp` and the file pattern `*.tgn`. In VS Code
that takes a small extension using `vscode-languageclient`:

```js
// extension.js
const { LanguageClient } = require("vscode-languageclient/node");
let client;
exports.activate = () => {
  client = new LanguageClient("tygin", "Tygin",
    { command: "tygin", args: ["lsp"] },
    { documentSelector: [{ scheme: "file", language: "tygin" }] });
  client.start();
};
exports.deactivate = () => client && client.stop();
```

with `"contributes": { "languages": [{ "id": "tygin", "extensions":
[".tgn"] }] }` in its `package.json`. The client then offers F12, Shift+F12
(references), F2 (rename), the outline, Ctrl+T (workspace symbols) and the
light bulb (quick fixes) from the capabilities the server advertises. Helix (`languages.toml`) and
Emacs (`eglot-server-programs`) need only the command:

```toml
# ~/.config/helix/languages.toml
[[language]]
name = "tygin"
scope = "source.tgn"
file-types = ["tygin"]
language-servers = ["tygin"]

[language-server.tgn]
command = "tygin"
args = ["lsp"]
```

## Testing

`tygin test FILE...` runs the tests of files. A test is a `test fn`:

```tygin
fn clamp(x: int, lo: int, hi: int) -> (r: int)
  requires lo <= hi
  ensures lo <= r && r <= hi
{
  if x < lo { lo } else if x > hi { hi } else { x }
}

fn main() {
  println(clamp(15, 0, 10));
}

test fn clamp_outside() {
  expect_eq(clamp(15, 0, 10), 10);
  expect(clamp(-3, 0, 10) == 0);
}
```

```sh
tygin test file.tgn            # run every test, in source order
tygin test file.tgn -run clamp # only tests whose name matches the regexp
tygin test file.tgn -v         # show the output of passing tests too
tygin test a.tgn b.tgn         # several files; those without tests are fine
tygin test                     # every file with tests in the package (tygin.pkg)
```

```text
ok clamp_outside
1 passed
```

A failure shows where and why, and the exit status is 1 when any test
fails (or no file has one):

```text
FAIL clamp_outside
    test 'clamp_outside' failed at file.tgn:15:3: expected 10, got 11
1 passed, 1 failed
```

What a test is:

- It takes no parameters and has no `requires`, `ensures` or `decreases`.
  It returns unit, or a `result` or an `option`
  ([below](#tests-that-can-fail-with-)). It cannot be called (not from other tests, not
  as a function value, not with `spawn`); put shared setup in an ordinary
  `fn`.
- It is verified like any `fn`: indices, bounds, linearity (free what you
  allocate), termination. A test that fails verification is a compile
  error, and `tygin check`, `run` and `build` verify tests too, but
  `run` and `build` do not emit them. `main` is optional with `tygin test`.
- Only the tests of the files you name run; the tests of imported files are
  checked but not run.

`expect(cond)` and `expect_eq(got, want)` test at run time what the solver
cannot know: floats, strs, input, results of `extern fn` calls, values of
tasks. `expect_eq` takes two ints, bools, floats, strs, records or enums
of one type (records and enums with payloads are compared field by field
and shown like `print` does, and are borrowed, so free them afterwards;
use `expect(text_eq(a, b))` for texts); on a mismatch it prints `expected
<want>, got <got>`. A failed expectation stops that test. Both can be
used anywhere outside erased code, not only in tests (outside a test the
program stops with exit status 1 and `expectation failed at ...`).
Prove what you can (`assert`, lemma calls): a proved fact costs nothing
at run time. `expect` assumes nothing afterwards.

Each test runs in its own process (one binary, started once per test with
the test's name), so a test that crashes, deadlocks (exit status 3) or runs
too long (`-timeout`, default one minute) fails only itself, leaks do not
carry over, and tests may use tasks and channels, `extern fn`s and the
collections (`import "std/vec"`). Output of a passing test is
hidden unless `-v`. The other flags (`-j`, `--check-overflow`, `--warn-overflow`, `--no-check-overflow`, `--cflags`,
`--ldflags`, `-g`, `--hardened`) work as for `run`.

In this repository, `tests/run.sh` runs `tygin test` on every file of
`examples/` and `apps/` that has a `test fn`, and on each `tests/test/X.tgn`,
whose standard output must be `X.out` and exit status `X.code` (default 0).

### Tests that can fail with `?`

A test may return `result[T, E]` or `option[T]`, so that its body can use
[`?`](language/errors.md#the--operator) and `defer`. `Ok` and `Some` pass,
whatever they hold; an `Err` or a `None` fails the test, and the error is
shown, if its type can be printed, and freed. A test has no value to give,
so its result is mostly `result[unit, E]` and its last expression `Ok(())`:

```tygin
fn half(x: int) -> result[int, text] =
  if x % 2 == 0 { Ok(x / 2) } else { Err(f"{x} is odd") }

test fn halves() -> result[unit, text] {
  expect_eq(half(8)?, 4);
  let r = half(half(6)?)?;  // Err("3 is odd"): the test ends here
  expect_eq(r, 1);
  Ok(())
}
```

```text
FAIL halves
    test 'halves' failed at file.tgn:4:1: the test returned Err("3 is odd")
```

## Benchmarks

`tygin bench FILE.tgn` times the `bench fn`s of a file, like `go test
-bench`:

```tygin
fn sum_to(n: int) -> int requires 0 <= n && n <= 1000000 {
  var s = 0;
  for i in 0..n invariant 0 <= s && s <= 1000000 * i {
    s = s + i;
  }
  s
}

fn main() {
  println(sum_to(10));
}

bench fn sum_1000() {
  let n = black_box(1000);
  if 0 <= n && n <= 1000000 {
    black_box(sum_to(n));
  }
}
```

```sh
tygin bench file.tgn                 # every benchmark, about 1 s each
tygin bench file.tgn -run sum        # only names matching the regexp
tygin bench file.tgn -time 200ms     # time to spend on each benchmark
tygin bench file.tgn -v              # show the output of the benchmarks too
```

```text
sum_1000             813539  294.7 ns/op
array_fill_1000      330690  725.1 ns/op
```

The columns are the name, the number of times the body ran in the timed
batch, and the time per run. The program is built once with the default C flags
(`--cflags` changes them) and started once per benchmark, so one benchmark
cannot disturb another. Inside the process the harness calls the body
once to warm up, then in batches of `n` calls: `n` starts at 1 and grows
(by the predicted ratio, at most 100 times per step) until a batch takes
at least `-time`; that batch is reported. A benchmark is shaped like a
test: no parameters, no contract, no result but a `result` or `option` (an
`Err` or `None` fails it), never called, verified like
any `fn` (so free what it allocates), not emitted by `run` and `build`,
and only the root file's benchmarks run. Setup that should not be timed
has no place yet: everything in the body is timed, so keep it small.

`black_box(x)` takes an int, bool or float and gives it back, but the
checker knows nothing about the result (a fresh value, no facts) and the C
compiler cannot see through it (an empty `asm` that may change the
value). Without it `-O2` deletes work whose result is unused, or folds a
loop over constants into a number: pass a result you must compute to
`black_box`, and an input you do not want folded as `black_box(1000)`.
Because the result is unknown to the checker, a precondition on it needs
an `if` (as above). `black_box` works anywhere outside erased code.

### Speed of the generated code

Proved indices cost nothing at run time, so an array loop compiles to
the C loop you would write by hand, and the C compiler can vectorize it
(run it on several elements at once). With gcc, `tygin` adds
`-fvect-cost-model=dynamic` to its default `-O2` for this; clang does it
by itself. [`examples/kernels.tgn`](../examples/kernels.tgn) has typical
loops of games and geometry tools as benchmarks. What to know when a
loop matters:

- **A float sum runs one element at a time**: adding in another order
  rounds differently, so the compiler keeps the order written. Keep four
  running sums and add them at the end (`dot_lanes` in the example, over
  3x faster than `dot`).
- **Int division does not vectorize**, since ints are 64-bit. Divide by
  a power of two with `>>` (`blend` in the example).
- **More cores**: a [parallel loop](language/parallel.md) runs the same
  C loop on ranges of the iterations.
- `--cflags "-O2 -fvect-cost-model=dynamic -march=native"` also uses
  your processor's wider vectors; the program may then not run on older
  ones. `--cflags` replaces the defaults, so repeat those you want.
  Never add `-ffast-math`: it breaks what the checker assumes about
  [floats](language/floats.md).

### Verification time of the repository

`make bench-check` (or `tests/bench_check.sh`) runs `tygin check` on every
file of `examples/`, `apps/` and `std/` with the proof cache off
(`TYGIN_CACHE=off`, so every proof goes to the solver), and prints the
milliseconds per file, slowest first, and the total:

```text
   27262 ms  examples/collections.tgn
   10065 ms  examples/slices.tgn
    ...
   61260 ms  total over 90 files (wall 61694 ms, 0 failed)
```

`tests/bench_check.sh -u` keeps the directory order, and files named on
the command line are timed alone (`tests/bench_check.sh examples/sorted.tgn`).
Compare the numbers before and after a change to the checker, the solver
options or the library; times vary with the machine, so look at ratios.

## Building for another platform

`tygin build -target` compiles a program for another system:

```sh
tygin build app.tgn -target linux/arm64 -o app-arm64
```

The targets are `linux/amd64`, `linux/arm64`, `darwin/arm64` (macOS on
Apple Silicon) and `windows/amd64` ([below](#programs-for-windows)). The proofs
hold for all of them, and the generated C is the same; what it takes is a C
compiler for the target. `tygin` uses the first of:

1. `$CC`, if it is set; it may have arguments, as in
   `CC="zig cc -target aarch64-linux-gnu.2.28"`;
2. for Linux, the distributions' cross compiler: `aarch64-linux-gnu-gcc`
   (Debian and Ubuntu: `apt install gcc-aarch64-linux-gnu`) or
   `x86_64-linux-gnu-gcc`; for Windows, the `x86_64-w64-mingw32-clang` of
   [llvm-mingw](https://github.com/mstorsjo/llvm-mingw/releases);
3. [`zig`](https://ziglang.org/download/) on `PATH`: one download that has the
   C libraries of all the targets.

A compiler that builds for another platform than the one asked for is an
error, so a wrong `CC` does not give a binary that will not start.

- **The binary needs the target's glibc**, of the version of the compiler's
  or newer. `zig` takes an old one unless `CC` names a version, as above. musl
  (Alpine) does not work: it has no `makecontext`.
- **Libraries are yours to bring**: a program with TLS, `std/sqlite` or a
  `link "name"` line needs the target's headers and libraries. Name their
  directories with `--cflags "-O2 -I..."` and `--ldflags "-L..."`.
- Run a Linux binary here with qemu: `qemu-aarch64 -L /usr/aarch64-linux-gnu
  app-arm64`, where `-L` names the directory with the target's glibc.
- `run`, `test` and `bench` are for this machine only.

`tests/cross.sh` in the repository builds the examples and tests for
`linux/arm64` and runs them under qemu, and with `TARGET=windows/amd64` under
wine.

### Programs for Windows

```sh
tygin build app.tgn -target windows/amd64        # app.exe
```

On Windows itself, `tygin build`, `run`, `test` and `bench` work without
`-target`. The result is one file that needs nothing installed. The C compiler is a
clang with the mingw-w64 libraries: `zig` or llvm-mingw. `x86_64-w64-mingw32-gcc`
is used if it is the only one; it is not tested. Clang with Microsoft's
libraries does not work.

- **What is missing:** sockets, TLS, child processes, signals, and permission
  bits and owners of files. `tygin build` gives an error at the line that uses
  one of them, if `main` can reach it; on Windows `run`, `test` and `bench` do
  too, for the tests and benchmarks that they run. `tygin check` is the same for every
  platform. `std/sqlite` needs a SQLite for Windows and is not tested.
- **Texts are UTF-8** in file names, arguments, the environment and at a
  console, as on Linux. What is not valid Unicode there reads as U+FFFD.
- **Line ends are not translated.** Files and pipes get the bytes that the
  program writes. `read_line` leaves the `\r` of a file with `\r\n`; a line
  typed at a console has none. Ctrl-Z on a line of its own ends the input.
- **Paths** may use `/` or `\`, and be longer than 260 characters. `/tmp` is
  the directory `\tmp` of the current drive. There is no `/dev/null`: the file
  that swallows everything is `NUL`.
- **Files** can be removed while they are open. Error codes are those of Linux
  for the common cases (2 not found, 13 no access, 17 exists). A directory
  cannot be opened (21), where on Linux the first read fails.
- To compile the C of `tygin emit-c` yourself:
  `zig cc -target x86_64-windows-gnu -std=gnu11 -O2 -ffp-contract=off -pthread
  -static app.c -o app.exe`.

## Audit

`tygin check` says that a program verifies. `tygin audit FILE...` says
what that rests on besides proofs, one line for each thing, at the place
in the source where it is:

```text
$ tygin audit examples/checked.tgn
examples/checked.tgn:30:15: runtime: sum_first: bounds of a[i]
examples/checked.tgn:46:7: runtime: mean: divisor n
...
examples/checked.tgn:121:1: trusted: trusted fn at(a: &arr(int, n), i: int) -> int
examples/checked.tgn:122:3: trusted: at: assume 0 <= i && i < n
13 entries: 10 runtime, 3 trusted
```

| Kind | What is listed |
|---|---|
| `runtime` | each runtime check left in a `checked` or `trusted` fn, where its failure would be reported ([Gradual verification](language/gradual.md)); the `try_` built-ins are not listed: the program handles their answer |
| `abort` | each call of [`abort`](language/basics.md#ending-the-program-abort-todo-exit): the program stops if it gets there. `exit` is not listed: it is how a program ends on purpose |
| `trusted` | each `trusted fn` and each `assume` |
| `axiom` | each `axiom` that a function or lemma uses |
| `extern` | each `extern fn`, with the contract its C code is trusted to keep |
| `overflow` | each file with `overflow off` or `overflow warn`, or `--no-check-overflow` or `--warn-overflow` on the command line (which replace the files' lines, as `--check-overflow` does) |
| `partial` | each function with an `ensures` that is not proved to terminate: the contract holds only if it returns. The note says why: a `while` or recursion without `decreases`, a call through a function value or trait object, or a call of a function that may not return itself |
| `todo` | each call of [`todo`](language/basics.md#ending-the-program-abort-todo-exit): code that is not written yet |
| `dropped` | each `requires`, `ensures` or record invariant with a part that an instance of a generic dropped, because it speaks of contents not tracked there; the note names the instances |

What the standard library relies on, where the program reaches it, is
one line of counts (`std: 6 axiom, 31 dropped`), so it does not hide your
own entries. The instances of a generic, the copies of a trait's default
method and of a `defer`red call are one entry each. Files may be libraries
without `fn main`; a file that does not verify has no audit: its errors
are printed and the exit status is 1. Wrong usage is status 2.

- `-deny KINDS` (comma-separated) exits 1 if there is an entry of one of
  the kinds, for hooks and CI: `tygin audit -deny runtime,trusted f.tgn`.
  What std relies on is never denied. For a server, `-deny
  runtime,abort,todo` means that [no request stops it](language/http.md#errors)
  by a failed check.
- `-json` prints `{"version": 1, "entries": [...], "std": {...}}`. An
  entry has `kind`, `file`, `line`, `col`, `function`, `detail` and
  perhaps a `note`.
- `-baseline FILE` accepts what a program relies on today and fails on
  what is added. The baseline is the output of `-json`:

  ```sh
  tygin audit -json src/main.tgn > audit.json       # write it, commit it
  tygin audit -baseline audit.json src/main.tgn     # exit 1 if anything is new
  ```

  Only the new entries are printed. An entry is the same if its file,
  function, kind and detail are, so moving code does not matter, and
  they are counted: a second `a[i]` without a proof in a function that
  had one is new. With `-deny` too, only new entries of those kinds
  fail. With `-json`, all entries are printed, the new ones with `"new":
  true`, so that output is the next baseline (write it to another file
  first: the shell empties the one it redirects to). File names are
  relative to the working directory, so run it from the same one.

The audit cannot see everything. Waiting (`recv`, reading input) and C
code are not counted as a reason not to terminate, and neither is a
task started by the statement `spawn f(x);`. A generic function without
bounds that the program never uses is not checked, so nothing is said
of its body; one with bounds that is not used is audited as it was
checked, for any type that has them. That a contract says what you meant
is yours to judge, and so are the compiler and the solver (DESIGN.md,
"Principles").

## What contracts leave open

A proof says that a body meets its contract, not that the contract says
enough. This verifies, and the audit has no entries:

```tygin
pub fn withdraw(balance: int, amount: int) -> (r: int)
  requires 0 <= amount && amount <= balance
  ensures 0 <= r && r <= balance
{
  balance
}
```

`tygin mutate FILE...` (without a file: of the package) changes the functions
in small ways, one at a time, and lists the changes after which the program
still verifies and its tests still pass. Here is the same function with the
right body, `balance - amount`:

```text
$ tygin mutate src/account.tgn
src/account.tgn:1:5: withdraw: nothing notices '0', 'balance' or 'amount' as the whole body
3 of 4 changes to 1 function unnoticed
```

`ensures r == balance - amount` leaves none. For each line, make the contract
say it, write a `test fn` that fails with the change, or decide that it does not
matter: `lo + (hi - lo) / 3` is a slower binary search and a right one. So the
list is a question and not an error, and the exit status is 0 unless
you give `-deny`.

What it changes:

- the whole body, into `0`, `-1`, `false`, `true`, `None`, an empty text or a
  parameter of the result's type. Where one of these passes, nothing else is
  tried in that function: the contract hardly says a thing;
- `<` and `<=`, `>` and `>=`, `==` and `!=`, `+` and `-`, `&&` and `||`, and `<==>` into `==>`;
- an int literal, plus one; `true` and `false`;
- an assignment, or a call made for its effect, left out.

It leaves contracts, invariants, `assert`s and proofs alone, and tests, `main`,
functions that only tests call, and `trusted fn`s, whose contracts nobody
proves. In a `checked fn`, a change that needs one more test at run time is
noticed. A change is also noticed when only a loop invariant fails, or
the solver runs out of time. Generic functions are checked as the files given use them;
those that nothing uses are named at the end.

It also looks for a result that the contract allows although none of its cases
is about it. `room` below verifies, and its tests may well pass, but for a caller
`r` can be -2 where `n <= free`:

```tygin
pub fn room(n: int, free: int) -> (r: int)
  requires 0 <= n && 0 <= free && free <= 500
  ensures n > free <==> r == -1
  ensures r >= 0 ==> r == free - n
= if n > free { -1 } else { free - n }
```

```text
src/room.tgn:1:5: room: the 'ensures' allow 'r' to be -2, and none of their cases is about it: split the cases on the parameters, or bound 'r'
```

With `n > free ==> r == -1` and `n <= free ==> r == free - n` there is nothing to
list. Tests do not count here, since callers see only the contract. The search is
for int results that a contract compares with literals in at least two different conditions.
A result that means "cannot tell", as the 0 of a sign that is not certain, is right as it is.

A function without an `ensures` gets one line, since every change says the
same. A `pub` one is listed even if tests notice all changes: its callers
can rely on nothing. A result type with an index, as `int(n)`, counts as
an `ensures`.

| Flag | |
|---|---|
| `-run PATTERN` | only functions whose name (`point.show` for a method) matches |
| `-proofs` | contracts only: tests do not count, and are not run |
| `-deny` | exit 1 if there is anything in the list |
| `-json` | an object with `entries` (`kind`: `change`, `no-ensures` or `open-result`, `file`, `line`, `col`, `function`, for a change `what`: `line`, `statement` or `body`, `old`, `new`, and for an open result `result` and `value`) and the counts |
| `-j N` | N changes at once |

The tests are those of the files you name, so name the test file too: `tygin
mutate src/account.tgn src/account_test.tgn`. They run with the changed code, many
at once, each for at most ten times as long as it takes without a change (and at least two
seconds). A test that writes to a fixed path or port can disturb itself, and
then seems to notice everything: let it take a free port and a path of its own, or use `-proofs`.
For a module of the standard library, set `TYGIN_STD` to its directory: otherwise tests
that import `std/X` use the copy inside `tygin`, and notice nothing.

A change takes about 50 ms where proofs decide, and a C build more where only
tests can. `std/json` (437 changes) takes 15 seconds on 32 cores,
`apps/stockroom` with its tests 46.

## Hardened builds

The generated C has no test for what is proved. So a bug in the checker, or
an `extern fn` that breaks its contract, is not an error but memory
corruption. `--hardened` (for `build`, `run`, `test`, `bench` and `emit-c`)
tests at run time what keeps memory safe, although it is proved:

```sh
tygin build --hardened server.tgn -o server
```

| Tested | Not tested |
|---|---|
| indices, `replace`, [views](language/arrays.md#lending-a-part-aij) `a[i..j]`, `slice`, `byte_at`, `arg` | overflow, shift amounts, conversions such as `to_u8`: a wrong number, and an index made from it is tested |
| the length of `arr_new` and `random_bytes`, the byte of `append_byte` | `requires`, `ensures`, invariants, `assert`: they are about meaning, and many cannot be computed |
| divisors, a `match` without all arms | use after free: linearity is a rule of the checker that no cheap test stands for |

The proofs are required as ever, and a correct program behaves the same. A
test that fails stops the program with status 4, like that of a
[`checked fn`](language/gradual.md), and says that it was proved:

```text
tygin: runtime check failed at server.tgn:57:17: index 9 is out of bounds for length 8
tygin: the checker had proved this. Either a contract taken on trust is false ('tygin audit' lists them) or the checker has a bug: please report it
```

Use it for a program that takes input from strangers. A hardened build
narrows what a bug can do, it does not make bugs harmless. `tygin audit`
does not list these tests, because the program does not rely on them.

What it costs depends on the loops (gcc 16, x86-64):

| | plain | hardened | |
|---|---|---|---|
| hash map, `int` keys | 79 ms | 82 ms | +4% |
| hash map, text keys | 405 ms | 490 ms | +21% |
| `sort_100k_ints` (`examples/sort_search.tgn`) | 6.1 ms | 8.8 ms | +46% |
| `bench_dot`, `bench_blend`, `bench_normals` (`examples/kernels.tgn`) | | | 0 to 3% |
| `bench_dot_lanes` | 102 us | 163 us | +60% |
| `bench_transform` | 350 us | 750 us | 2.1 times |
| `bench_advance` | 147 us | 389 us | 2.7 times |
| `bench_axpy` | 46 us | 254 us | 5.5 times |

A test that the C compiler sees is true (`i` in `0..len(a)`) costs nothing.
The slow rows are loops that it vectorizes without the tests and not with
them, so measure a numeric program first: `tygin bench --hardened`.

## Proof stability

A proof that goes through only by the luck of the solver's search may
fail with the next solver version, or after an unrelated edit that
reorders the facts. `tygin check -stability N FILE.tgn` checks the file
N times without the disk cache: run 0 as usual, run k with the solver's
random seeds (`smt.random_seed`, `sat.random_seed`) set to k and the
facts of every query asserted in an order shuffled by k, which is what a
different version or a small edit does to a query. It then lists, by
position, the obligations whose answer changed (*brittle*: proved under
some seeds, timed out or gave up under others; the exit status is 1) and
those whose time did (*slow*: over 1 s in some run, or over 0.2 s and 5
times the fastest run):

```text
solver: Z3 version 4.16.0 - 64 bit; 5 runs (seed 0: plain; seed k: random seeds k, facts shuffled), no disk cache
seed 0: 172 obligations in 0.25s
...
shop.tgn:12:10: brittle: assertion may not hold: proved under seed 0,2,3; timed out under seed 1,4
    goal: forall k :: ...
167 obligations: 1 brittle, 0 slow (longest 5.002s)
```

The errors of run 0, the ones a plain `tygin check` gives, are printed
too, and they also make the exit status 1: a proof that fails under
every seed is not brittle, but the program is not verified.

A brittle proof is made stable with the [proof
hints](language/specs.md#proof-hints): a trigger on the quantifier
whose instances it needs, `opaque spec fn` + `reveal` to keep a
definition out of the queries that do not need it, `assert ... by` to
keep a lemma's facts out of the queries after the step that needs them,
or a smaller step (an `assert` in between, a lemma). Times vary with
the load (the runs check declarations in parallel, `-j 1` makes times
comparable), so judge the slow list by ratios.

### Stability policy

- `tygin version` (or `-v`, `--version`) prints tygin's version, the solver it found (`z3
  --version`) and the solver version the repository is tested with;
  `tygin check -v FILE` prints the same on stderr (and, per loop, the
  invariants it [inferred](language/loops.md#what-you-need-not-write)). With a different
  version, proofs may answer differently: check with `-stability`.
- The repository's programs (`examples/`, `apps/`, `std/`) are checked
  with `-stability 5` and `-stability 10` on the tested version, and none is brittle
  (DESIGN.md, "Proof stability", has the numbers).
- The text of every query depends on the program only (never on map
  order or scheduling: `TestQueriesDeterministic`), and the disk proof
  cache's key includes the solver's version, so a cached answer is
  never reused by another solver.

## Debugging

`tygin build -g FILE.tgn` and `tygin run -g FILE.tgn` compile with
`-g -O0` and make the C carry `#line` directives, one at each function,
statement, block result and `match` arm. A debugger then shows Tygin
source: breakpoints, stepping and backtraces use `.tgn` file names and
lines (imported files too, by absolute path).

```sh
tygin build -g examples/loops.tgn -o loops
gdb -batch -ex 'break examples/loops.tgn:16' -ex run -ex bt ./loops
```

`tygin emit-c -g` prints the C with the directives. Without `-g` the
output has none. After each function the directives map back to
`generated.c`, so compiler messages about the runtime or the support code
point into the generated C, not at a Tygin line. Passing `--cflags`
replaces the default `-g -O0`. Local names in the debugger are the
generated C names (`v_a_1`, `m_3`; a record field `x` is `f_x`), and a
statement is one C line, so `step` moves statement by statement.

## Traces

A program that stops on an error (a failed check, `abort`, `todo`, no memory, a
stack overflow, a `recv` that has no senders) says what happened and then who called:

```text
tygin: runtime check failed at server.tgn:8:53: index 9 is out of bounds for length 4
tygin: trace 4f1c2a9b 254b 2650 124f3 30e9 (tygin trace server)
```

The second line is for `tygin trace PROGRAM [LOG]`, which reads a log (or
standard input), finds such lines in it, also with something before them, as in a
journal, and names the functions and lines:

```text
$ journalctl -u server | tygin trace server
tygin: runtime check failed at server.tgn:8:53: index 9 is out of bounds for length 4
  pick              server.tgn:8
  handle            server.tgn:19
  connection        std/http_server.tgn:189
  start_connection  std/http_server.tgn:223
```

`tygin run` and `tygin test` show it like that at once.

- `4f1c2a9b` is the build: a program from other sources or flags is refused, since the
  addresses would mean something else there. So keep the program that
  you deployed.
- The line table is in the program, and the code is the same as without
  it. It is about 100 KB for a small server and 200 KB for `apps/stockroom`. `strip`
  takes it out: deploy the small one and keep the other for `tygin trace`. What walks
  the stack stays, some 40 KB. `--cflags
  "-O2 -g0"` leaves it out from the start, and then only the names of functions are known.
- The paths in it are as you gave them to `tygin build`, with nothing about your machine.
- A call that is the last thing a function does may have replaced it, so it
  is missing from the trace. Functions that were inlined are not missing. An instance of
  a generic has the name of the generic, and of a stack overflow you see the
  innermost calls.
- `TYGIN_TRACE=off` in the environment of the program leaves the line out, and
  `TYGIN_TRACE=FILE` appends it to a file.
- A deadlock and `exit` have no trace, and neither has a program for Windows
  or one built with `zig cc`. On macOS `tygin build` gives names without lines,
  as the table would be a directory beside the program; `--cflags "-O2 -g1"` makes it.

## Profiling

On Linux an ordinary binary has the line numbers that a profiler needs. With `perf`:

```sh
tygin build app.tgn -o app
perf record -g ./app
perf report --no-children
```

The functions have their C names: `tf_parse` is `fn parse`,
`ti_hashmap_find_4229c935` an instance of the generic `hashmap_find`,
`tm_hash_120d02c0` an impl of the trait method `hash`; names with `tl_` are
support code. `addr2line -f -i -e app ADDRESS` gives the Tygin line of an
address. Other tools that read DWARF (`valgrind --tool=callgrind`,
Instruments on macOS) should work in the same way, but are not tested.
Small functions are inlined into their callers and do not show up.
