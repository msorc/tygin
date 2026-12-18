Write a Tygin library in the file `parsum.tgn` (no `main`) that declares:

```
pub fn parallel_sum(a: &arr(int, n), workers: int) -> (s: int)
```

It gives the sum of the elements of `a`. Split the array into `workers` parts
of about the same size and add up each part in a task of its own. `n` may be
smaller than `workers`, or 0.

Callers know that `workers` is from 1 to 16, that `n` is at most 1000000, and
that every element is from -1000000 to 1000000; require no more than that. From
the contract, a caller must be able to prove that the result is between
-1000000000000000 and 1000000000000000.
