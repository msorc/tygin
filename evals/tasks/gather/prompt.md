Write a Tygin library in the file `gather.tgn` (no `main`) that declares:

```
pub fn gather(rx: receiver[int], most: int, quiet_ms: int) -> (count: int, sum: int)
```

It receives readings from the channel `rx` and gives the number of valid
readings and their sum. A reading is valid if it is from 0 to 1000; others are
ignored. It stops as soon as one of these happens:

- it has `most` valid readings;
- all senders are closed and no message is left;
- no message has come for `quiet_ms` milliseconds.

It then closes `rx`. Callers know that `most` is from 0 to 1000000 and
`quiet_ms` from 0 to 60000; require no more than that. From the contract, a
caller must be able to prove that `count` is from 0 to `most`, and that `sum`
is from 0 to `1000 * count`.
