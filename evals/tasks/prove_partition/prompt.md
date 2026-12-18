The functions of the Tygin library `partition.tgn` in this directory work, but
they are `checked`: their safety is tested at run time, and their contracts say
nothing. Turn them into plain `fn`s that are proved, with no runtime checks
left, and add contracts. Keep their names and parameters, and what they do.

From the contract of `partition(a, pivot)`, which has no preconditions, a
caller must be able to prove that the result `k` is from 0 to `n`, that the
first `k` elements of `a` are below `pivot`, and that all others are not.

`largest(a, k)` may require that `k` is from 1 to `n`, and no more. From its
contract, a caller must be able to prove that none of the first `k` elements is
larger than the result, and that one of them is equal to it.
