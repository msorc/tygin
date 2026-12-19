The Tygin library `tools.tgn` in this directory is `checked`: whatever could go
wrong is tested while it runs, and its contracts say nothing. Make it a proved
library: no `checked` line or functions and no runtime checks left
(`tygin audit tools.tgn` shows them), and contracts from which a caller can prove
what is listed here.

Keep the names, parameters, result types and `requires` of the four `pub`
functions (require nothing more). They must give what they give now, about as
fast, except where this list says otherwise.

- `edit_distance(a, b)` with texts of `n` and `m` bytes: the result is at least
  `n - m` and at least `m - n`, it is not greater than the larger of `n` and `m`,
  and it is 0 exactly if the texts are equal: `n == m` and `a[i] == b[i]` for all
  `i` from `0` to `n - 1`.
- `lz_pack(t)` with a text of `n` bytes, and `r` for its result:
  `4 * len(r) <= 5 * n + 3`. It must still write the same bytes.
- `lz_unpack(t, max)` now stops the program if `t` is not a packed text, and does
  not look at `max`. It must give `None` if a piece of `t` is cut off, if a
  distance is 0 or goes back to before the start of the output, or if the output
  would have more than `max` bytes; otherwise `Some` of the output. A caller can
  prove that the text in `Some` has at most `max` bytes.
- `select_kth(a, k)`, with `r` for its result: `r == a[k]` after the call,
  `a[i] <= r` for `i` from `0` to `k - 1`, and `r <= a[i]` for `i` from `k + 1` to
  `n - 1`. As now, it only rearranges `a`; that need not be provable.
