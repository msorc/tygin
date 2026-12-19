# Text tools, paths and arguments

Three modules of the standard library for everyday programs, written in
Tygin: `std/text` searches, splits and changes texts, `std/path` works
on file paths, and `std/args` reads a command line. They borrow their
arguments, and every result is owned by the caller, who frees it. The
built-ins they build on (`slice`, `concat`, `append_byte`, `parse_int`)
are in [Texts and files](text-and-files.md).

## Texts: `std/text`

```tygin
import "std/text"
import "std/vec"

// What follows the first ':' of line, without the space around it.
fn header_value(line: &text(n)) -> option[text] {
  let colon = text_of(":");
  defer free(colon);
  let at = text_find(line, colon);
  if at < 0 {
    None
  } else {
    let rest = slice(line, at + len(colon), len(line));  // proved in range
    let value = text_trim(rest);
    free(rest);
    Some(value)
  }
}

fn main() {
  let t = text_of("Host:  example.org\nAccept: */*\n");
  let lines = text_lines(t);
  for i in 0..vec_len(lines) {
    match header_value(lines.data[i]) {
      Some(v) => {
        println(v);
        free(v);
      }
      None => println("no header"),
    }
  }
  free(lines);
  free(t);
}
```

With `t: &text(n)` and a needle or separator `p: &text(m)`:

| Function | Result | Known to the caller |
|---|---|---|
| `text_find(t, p)` | the first position of `p`, or `-1` | `r == -1` or `0 <= r && r <= n - m`; `text_at(t, p, r)`, and not at any position before |
| `text_find_from(t, p, from)` | the same from position `from` on; needs `0 <= from && from <= n` | `r == -1` or `from <= r && r <= n - m`, ... |
| `text_contains(t, p)` | `bool` | true gives `m <= n` |
| `text_starts_with(t, p)`, `text_ends_with(t, p)` | `bool` | equal to `text_at(t, p, 0)`, `text_at(t, p, n - m)`; true gives `m <= n` |
| `text_is(t, "GET")` | `bool`: equal to a str | |
| `text_trim(t)` | `text` without white space at both ends | no longer than `t`; the first and the last byte are not space |
| `text_words(t)` | `vec[text]`: the runs of bytes that are not white space | every word has `1..n` bytes |
| `text_split(t, sep)` | `vec[text]`: the pieces between separators; needs `len(sep) > 0` | at least one piece |
| `text_lines(t)` | `vec[text]`: the lines without their end | no line is longer than `t` |
| `text_join(v, sep)` | `text`: the texts of a `vec[text]` with `sep` between them | |
| `text_replace(t, p, by)` | `text`; needs `len(p) > 0` | the same length if `p` and `by` have the same |
| `text_lower_ascii(t)`, `text_upper_ascii(t)` | `text(n)` | every byte: `r[k] == text_lower(t[k])` |
| `text_repeat(t, times)` | `text`; `times >= 0` | `len(r) == n * times` |
| `text_copy(t)` | `text(n)`: a copy, such as of a field that is only borrowed | it holds the same bytes |
| `text_is_space(b)` | `bool`: is the byte space, `\t`, `\n`, vertical tab, form feed or carriage return | equal to `text_space(b)` |

The edge cases:

- **An empty needle** is found everywhere: `text_find(t, none)` is 0 and
  `text_find_from(t, none, i)` is `i`. Splitting at or replacing an empty
  text has no useful meaning, so `text_split` and `text_replace` ask for a
  proof of `len(p) > 0`: nothing to do for a literal, an `if` for input.
- **`text_split` keeps empty pieces**: `",a,,b"` at `","` gives `""`,
  `"a"`, `""`, `"b"`, and an empty text gives one empty piece. So
  `text_join` with the same separator gives the text back (tested, not
  proved). `text_words` never gives an empty piece.
- **`text_lines`** ends a line at `\n` or `\r\n`; a carriage return
  elsewhere stays. A newline at the end of the text starts no further
  line: `"a\n"` is one line, `"a\n\n"` two and an empty text none.
- **`text_replace`** goes from the left and does not search what it put
  in: `"aaa"` with `"aa"` replaced by `"b"` is `"ba"`.
- Everything works on bytes. The bytes of a character outside ASCII are
  never white space and have no case, so valid UTF-8 stays valid in
  `text_trim`, `text_words` and the case functions
  ([UTF-8](utf8.md)).

The positions are what most callers need: `slice(t, 0, r)` and `slice(t,
r + m, n)` are proved in range once `r >= 0` is tested. To go through all
matches, continue at `r + len(p)` with the invariant `at == -1 || (i <= at
&& at <= n - m)`, as `occurrences` in
[`examples/text_tools.tgn`](../../examples/text_tools.tgn) does.
`text_at(t, p, i)` says that the bytes of `p` are at `t[i]`. It is
[opaque](proofs.md), so a proof about the bytes themselves starts
with `reveal text_at;`:

```tygin
import "std/text"

fn is_comment(line: &text(n)) -> (r: bool)
  ensures r ==> n > 0 && line[0] == 35
{
  let hash = text_of("#");
  let r = text_starts_with(line, hash);
  reveal text_at;
  free(hash);
  r
}
```

A search compares at every position (`O(n * m)` at worst, about `n` steps
on ordinary text); everything else is linear.

## Paths: `std/path`

Paths with `/` between the elements, with the results of Go's package
`path`:

| Function | Result | Known to the caller |
|---|---|---|
| `path_join(a, b)` | `b` below `a`, cleaned: `"a/"` and `"../b"` give `"b"`. An empty argument adds nothing; two of them give an empty text | empty only if both are |
| `path_clean(p)` | the shortest equal path: no `//`, no `.`, `..` only at the start of a relative path, no `/` at the end; `""` gives `"."` | not empty, no longer than a non-empty `p`, starts with `/` just when `p` does |
| `path_dir(p)` | all but the last element, cleaned: `"/a/b"` gives `"/a"`, `"b"` gives `"."`, `"a/b/"` gives `"a/b"` | not empty |
| `path_base(p)` | the last element: `"/a/b/"` gives `"b"`, `"//"` gives `"/"`, `""` gives `"."` | not empty; no `/` in it if longer than 1 |
| `path_ext(p)` | from the last `.` of the last element on: `".gz"` for `"a.tar.gz"`, empty without one | no longer than `p`; starts with `.` if not empty |

```tygin
import "std/path"

fn main() {
  let dir = text_of("/srv/www/../data/");
  let file = text_of("report.tar.gz");
  let p = path_join(dir, file);
  println(p);  // /srv/data/report.tar.gz
  let ext = path_ext(p);
  let stem = slice(p, 0, len(p) - len(ext));  // proved: ext is no longer than p
  println(stem);                              // /srv/data/report.tar
  free(stem);
  free(ext);
  free(p);
  free(file);
  free(dir);
}
```

The functions look at the text only, never at the file system: `a/../b`
becomes `b` even where `a` is a symbolic link to another place. And
`path_join(root, p)` does not keep `p` below `root`, since a `..` in `p`
goes up: reject such paths from outside yourself. See
[`examples/paths.tgn`](../../examples/paths.tgn).

## Arguments: `std/args`

Declare what the program takes, parse, and read the result. One linear
value goes through all of it, so there is one thing to free: the
arguments, or the error.

```tygin
import "std/args"

fn main() {
  var a = args_new("greet [options] NAME..", "Greets people.");
  a = args_flag(a, "help", "h", "show this help");
  a = args_option(a, "greeting", "g", "WORD", "the word instead of Hello");
  match args_parse(a) {
    Err(e) => {
      println(args_error_text(e));
      free(e);
    }
    Ok(a) => {
      if args_has(a, "help") || len(a.rest) == 0 {
        println(args_usage(a));
      } else {
        let word = args_value_or(a, "greeting", "Hello");
        for i in 0..len(a.rest) {
          println(f"{word}, {a.rest[i]}!");
        }
        free(word);
      }
      free(a);
    }
  }
}
```

| Function | Meaning |
|---|---|
| `args_new(synopsis, about)` | starts an `args`; both strs appear in the usage text |
| `args_flag(a, name, letter, help)` | declares `--name` and `-letter` without a value (`""`: no letter) |
| `args_option(a, name, letter, meta, help)` | declares `--name VALUE`; `meta` names the value in the usage text |
| `args_parse(a)` | reads the arguments of the process: `result[args, args_error]` |
| `args_parse_from(a, argv)` | the same for a `&vec[text]` without the program name, for tests |
| `args_has(a, name)` | was the flag or option given? |
| `args_value(a, name)` | `option[text]`: a copy of the option's value |
| `args_value_or(a, name, fallback)` | `text`: the same, or a copy of the str `fallback` |
| `args_value_env(a, name, env, fallback)` | `text`: the option's value, else that of the environment variable `env`, else `fallback` |
| `a.rest` | the positionals, an array of texts: `len(a.rest)`, `a.rest[i]` |
| `args_usage(a)` | the usage text, without a newline at the end |
| `args_error_text(e)` | what was wrong, then the usage text |

The usage text of the program above:

```text
usage: greet [options] NAME..

Greets people.

options:
  -h, --help           show this help
  -g, --greeting WORD  the word instead of Hello
```

What a command line means:

- `--name VALUE`, `--name=VALUE`, `-n VALUE` and `-n=VALUE` give an
  option its value. The argument after an option is its value whatever it
  looks like, so `--shift -3` works. The last one counts when an option is
  given twice.
- Options and positionals mix freely. After `--` every argument is a
  positional, and `-` alone always is one.
- One dash is for letters, two are for names. Letters are not combined:
  `-vx` is an unknown option.
- Numbers are texts here: `parse_int(value)` tells whether one is a number
  ([`examples/cli_args.tgn`](../../examples/cli_args.tgn)).

An `args_error` has the fields `problem` (`UnknownOption`,
`MissingValue` or `UnexpectedValue`, for `--flag=VALUE`), `arg`, the
argument as it was typed, and `usage`. `--help` is a flag like any other;
the program declares and handles it.

Asking for a name that was never declared is a mistake in the program,
not in its input. The checker does not see it, because strs have no
known value; the program stops with an `abort` message.

To test a program's command line, parse one without a process:

```tygin
import "std/args"
import "std/text"

test fn verbose_flag() {
  let line = text_of("-v input.txt");
  let argv = text_words(line);
  match args_parse_from(args_flag(args_new("tool", "A tool."), "verbose", "v", "say more"), argv) {
    Ok(a) => {
      expect(args_has(a, "verbose"));
      expect_eq(len(a.rest), 1);
      free(a);
    }
    Err(e) => {
      free(e);
      expect(false);
    }
  }
  free(argv);
  free(line);
}
```

## Limits

- Needles and separators are texts, not strs: make them once with
  `text_of(",")` and free them after the loop.
- What the pieces hold is not stated in contracts, only how many there
  are and how long: the checker does not track the bytes of texts in an
  array.
- No regular expressions, no case folding beyond ASCII, no splitting
  without copying.
- `std/args` has no subcommands, no required options and no lists of
  values; `a.rest` and a test of `args_has` cover the simple cases.
