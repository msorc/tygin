Write a Tygin library in the file `twosum.tgn` (no `main`) that declares:

```
pub fn two_sum(a: &arr(int, n), t: int) -> (i: int, j: int)
```

It looks for two different places `i < j` with `a[i] + a[j] == t` and gives
any such pair, or `(-1, -1)` if there is none. Callers know that every element
is from -1000000000 to 1000000000; require no more than that.

Add a contract from which a caller can prove:

- if `i` is not -1, that both are valid places in `a`, that `i < j`, and that
  the two elements add up to `t`;
- if `i` is -1, that `j` is -1 too and that no two different places have
  elements that add up to `t`.
