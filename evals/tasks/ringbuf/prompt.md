Write a Tygin library in the file `ringbuf.tgn` (no `main`) for a first-in
first-out queue of ints with a fixed capacity. It declares a record type
`ring(n, c)`, where `n` is the number of ints in the queue and `c` its
capacity, and these functions:

```
pub fn ring_new(c: int) -> ring(0, c)
pub fn ring_push(r: ring(n, c), x: int) -> ring(n + 1, c)
pub fn ring_pop(r: ring(n, c)) -> (int, ring(n - 1, c))
pub fn ring_len(r: &ring(n, c)) -> int(n)
```

- `ring_new` needs a capacity from 1 to 1000000, `ring_push` a queue that is
  not full, and `ring_pop` one that is not empty. These are preconditions;
  require nothing else.
- `ring_pop` gives the int that was pushed first. `ring_push` and `ring_pop`
  take constant time.
- For every `ring(n, c)` value a caller can prove `0 <= n` and `n <= c`.
