Write a Tygin library in the file `stock.tgn` (no `main`) for a warehouse:
`shelf[k]` is the number of pieces on shelf `k`. It declares:

```
pub fn move_stock(shelf: &arr(int, n), from: int, to: int, qty: int) -> bool
pub fn low_shelves(shelf: &arr(int, n), limit: int) -> arr(int)
```

(Name the results and add contracts as needed.)

`move_stock` moves `qty` pieces from shelf `from` to shelf `to` and gives
`true`. If `from` has fewer than `qty` pieces it changes nothing and gives
`false`. Callers know that `from` and `to` are different shelf numbers (`0 <=`
and `< n`), that `qty` is from 0 to 1000000000, and that every shelf holds from
0 to 1000000000000 pieces; require no more than that. From the contract, a
caller must be able to prove:

- when the result is `true` and when it is `false`;
- the new number of pieces on both shelves;
- that all other shelves, and all shelves after `false`, are unchanged.

`low_shelves` gives the numbers of the shelves with fewer than `limit` pieces,
in increasing order. It has no preconditions. From the contract, a caller must
be able to prove that the result has at most `n` elements, and that each is a
shelf number whose shelf has fewer than `limit` pieces.
