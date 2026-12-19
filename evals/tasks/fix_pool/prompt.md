The Tygin program in this directory (`main.tgn`, `blocks.tgn`, `pool.tgn`) takes
and gives back named blocks of neighbouring cells. It verifies, but users report
that two names sometimes get the same cells:

```
$ printf '20\ntake a 10\ntake b 1\ntake c 3\ngive a\ngive c\ntake d 12\n' | tygin run main.tgn
a at 0
b at 10
c at 11
ok
ok
d at 0
```

The verifier did not see this because the contracts of `pool.tgn` say too little.
Correct the program, and make the contracts of `pool.tgn` strong enough that
nothing like it can be wrong again.

- Keep the three files, what the program prints otherwise, and the names,
  parameters and `requires` of the `pub` functions of `pool.tgn`. The type
  `pool(n)` keeps its field `pub used: arr(bool, n)`: `used[i]` is `true` while
  cell `i` belongs to a block.
- `pool_take` still passes over a group without used cells in one step.
- No runtime checks (no `checked` functions).

A stretch is a part of the pool, from cell `a` up to but without cell `b`
(`0 <= a < b <= n`), in which no cell is used, and that cannot be made longer:
`a` is 0 or cell `a - 1` is used, and `b` is `n` or cell `b` is used. `pool_take`
must choose the shortest stretch of at least `k` cells, the first one if several
are as short, and take its first `k` cells.

From the contracts of `pool.tgn`, a caller that has a `pool(n)` and nothing else
must be able to prove:

- After `pool_new(n)`, no cell is used.
- If `pool_take(p, k)` gives `s >= 0`: `s + k <= n`, the cells from `s` to
  `s + k - 1` were not used before and are used now, and each other cell is as it
  was. Before the call, a stretch began at `s`: if it ended at `e`, then for every
  stretch from `a` to `b` with `b - a >= k`, `e - s < b - a`, or `e - s == b - a` and
  `s <= a`.
- If it gives a negative number, that is `-1`, every cell is as it was, and for
  every stretch from `a` to `b`, `b - a < k`.
- After `pool_give(p, s, k)`, the cells from `s` to `s + k - 1` are not used, and
  each other cell is as it was.
