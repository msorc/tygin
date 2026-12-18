Write a Tygin library in the file `numberlines.tgn` (no `main`) that declares:

```
pub fn number_lines(src: &text, dst: &text) -> option[int]
```

`src` and `dst` are paths. The function writes the lines of the file `src` to
the file `dst`, replacing what is in it, with the line's number (from 1), a
colon and a space before each line:

```
1: first line
2: second line
```

Every line written ends with a newline, also if the last line of `src` has
none. The result is the number of lines. It is `None` if `src` cannot be read
or `dst` cannot be written.
