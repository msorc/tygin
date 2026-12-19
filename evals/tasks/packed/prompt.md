Write a Tygin library in the file `packed.tgn` (no `main`) that keeps a column
of ints in few bytes and still reads any of them at once. It declares:

```
pub type packed(n, m) {
  pub data: arr(u8, m),
  pub at: arr(int, n + 1),
}

pub fn pack(a: &arr(int, n)) -> (p: packed(n, m))
pub fn packed_get(p: &packed(n, m), i: int) -> (x: int)
```

(Add conditions and contracts as needed, but keep these names and fields.)

- The bytes of int `i` are `data[at[i]]` to `data[at[i + 1] - 1]`; the ints
  follow each other from `at[0] == 0` to `at[n] == m`. An int is written with 7
  bits in each byte, the lowest bits first; every byte except its last one has
  128 added to it. No int has more bytes than it needs: 127 is the byte 127, 128
  is the bytes 128 and 1, and 300 is the bytes 172 and 2.
- `pack` may require that `n` is at most 1000000000000 and that each int is from
  0 to 1000000000000000000, and no more. `packed_get` may require that `i` is
  from `0` to `n - 1`, and no more: it works for every value of type `packed`.
- `pack` takes time in proportion to the bytes it writes, and `packed_get` looks
  at the bytes of int `i` only.
- Everything is proved: no runtime checks are left (no `checked` functions).

From the contracts, a caller must be able to prove that nothing is lost or
changed. This function must verify in another file:

```
fn round_trip(a: &arr(int, n), i: int)
  requires 0 <= i && i < n && n <= 1_000_000_000_000
  requires forall k :: 0 <= k && k < n ==> 0 <= a[k] && a[k] <= 1_000_000_000_000_000_000
{
  let p = pack(a);
  let x = packed_get(p, i);
  assert x == a[i];
  free(p);
}
```

A caller must also be able to prove that `pack` gives `m == n` if every int is
less than 128.
