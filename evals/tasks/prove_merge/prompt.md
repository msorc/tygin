The function `merge` of the Tygin library `merge.tgn` in this directory works,
but it is `checked`: its safety is tested at run time, and its contract says
nothing. Turn it into a plain `fn` that is proved, with no runtime checks left,
and add a contract. Keep its name, its parameters, its result type and what it
does, and keep the `spec fn sorted` as it is.

`merge(a, b)` may require that `a` and `b` are sorted and that each has at most
1000000000 elements, and no more. From the contract, a caller must be able to
prove that the result is sorted.
