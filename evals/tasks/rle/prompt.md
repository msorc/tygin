Write a Tygin library in the file `rle.tgn` (no `main`) for run-length
encoding. It declares two `pub` functions:

```
pub fn encode(t: &text(n)) -> option[text]
pub fn decode(t: &text(n)) -> option[text]
```

- `encode` replaces every longest run of one repeated byte by the length of
  the run in decimal, followed by the byte: `aaab` gives `3a1b`, and the empty
  text gives the empty text. It gives `None` if `t` contains a digit.
- `decode` is the inverse: it reads pairs of a count and a byte that is not a
  digit, and repeats the byte that many times. It gives `None` if `t` does not
  consist of such pairs, or if a count starts with `0` or is above 1000000.
  Neighbouring pairs may have the same byte: `1a2a` gives `aaa`.

You may add other declarations.
