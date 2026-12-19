Write a Tygin library in the file `stable.tgn` (no `main`) that sorts without
moving the data. It declares:

```
pub fn stable_order(key: &arr(int, n)) -> (p: arr(int, n), r: arr(int, n))
```

(Add contracts as needed.)

`p` holds the positions `0..n` in the order of their keys: `p[0]` is the
position of a smallest key, `p[n - 1]` that of a largest. Equal keys stay in the
order of their positions. `r` is the way back: `r[x]` is the place of position
`x` in `p`.

- It takes O(n log n) time: a million equal, rising or falling keys take about a
  second.
- It may require that `n` is at most 1000000000, and no more. A caller knows
  nothing about the keys.
- It is proved: no runtime checks are left (no `checked` functions).

From the contract, a caller must be able to prove:

- every `p[i]` and every `r[x]` is from `0` to `n - 1`;
- `r[p[i]] == i` for every place `i`, and `p[r[x]] == x` for every position `x`,
  so no position is lost or repeated;
- for places `i < j`, `key[p[i]] < key[p[j]]`, or the keys are equal and
  `p[i] < p[j]`.
