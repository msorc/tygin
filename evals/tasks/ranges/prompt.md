Write a Tygin library in the file `ranges.tgn` (no `main`) for sets of ints that
are kept as a few sorted ranges, such as the free addresses of a network. It
declares:

```
pub spec fn covers(lo: arr(int), hi: arr(int), n: int, x: int) -> bool =
  exists k :: 0 <= k && k < n && lo[k] <= x && x < hi[k]

pub type ranges(n) {
  pub lo: arr(int, n),
  pub hi: arr(int, n),
}

pub fn ranges_new() -> ranges(0)

pub fn ranges_add(r: ranges(n), a: int, b: int) -> (q: ranges(m))
  requires a < b
  ensures forall x :: covers(q.lo, q.hi, m, x) == (covers(r.lo, r.hi, n, x) || a <= x && x < b)

pub fn ranges_remove(r: ranges(n), a: int, b: int) -> (q: ranges(m))
  requires a < b
  ensures forall x :: covers(q.lo, q.hi, m, x) == (covers(r.lo, r.hi, n, x) && !(a <= x && x < b))

pub fn ranges_has(r: &ranges(n), x: int) -> (y: bool)
  ensures y == covers(r.lo, r.hi, n, x)

pub fn ranges_free(r: &ranges(n), x: int) -> (y: int)
  ensures x <= y && !covers(r.lo, r.hi, n, y)
  ensures forall z :: x <= z && z < y ==> covers(r.lo, r.hi, n, z)
```

Write these contracts as they are (more `ensures` may be added); the type needs
conditions (`requires`) of its own.

The set has the ints `x` with `lo[k] <= x && x < hi[k]` for some `k` from `0` to
`n - 1`.

- `ranges_add` adds the ints from `a` to `b - 1`, and `ranges_remove` takes them
  out; they may be in the set or not. Both take O(n) time.
- `ranges_has` tells whether `x` is in the set. `ranges_free` gives the smallest
  int from `x` on that is not in the set. Both take O(log n) time.
- The set is always kept in as few ranges as possible: no range is empty, they
  are in increasing order, and between two of them at least one int is missing.
  So adding `0..5` and then `5..9` gives one range, `0..9`.
- For any `r` of type `ranges(n)` a caller can prove `0 <= n`,
  `r.lo[k] < r.hi[k]` for each range, and `r.hi[j] < r.lo[k]` for ranges `j < k`.
- Everything is proved: no runtime checks are left (no `checked` functions).
