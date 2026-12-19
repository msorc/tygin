# Gradual verification

```tygin
enum Shape { Dot, Square, Circle }

// Unproved a[i] and '/ n' are tested at run time; proved ones are not.
checked fn mean_first(a: &arr(int, n), k: int) -> int {
  var s = 0;
  var i = 0;
  while i < k {  // no invariant needed
    s = s + a[i];
    i = i + 1;
  }
  s / n
}

// A missing arm stops the program if it is ever reached.
checked fn corners(s: Shape) -> int = match s {
  Dot => 0,
  Square => 4,
}

// The ensures is not proved (only it); callers trust it.
trusted fn isqrt(x: nat) -> (r: int) ensures r >= 0 && r * r <= x {
  var r = 0;
  while (r + 1) * (r + 1) <= x {
    r = r + 1;
  }
  r
}

trusted fn at(a: &arr(int, n), i: int) -> int {
  assume 0 <= i && i < n;  // only in trusted fns; removes the check
  a[i]
}

fn main() {
  let a = arr_new(4, 3);
  println(mean_first(a, 4));
  println(corners(Square));
  println(isqrt(20));
  println(at(a, 3));
  match try_get(a, 9) {
    Just(v) => println(v),
    Nothing => println("out of range"),
  }
  if !try_set(a, 9, 1) {
    println("not written");
  }
  match try_div(7, 0) {
    Just(q) => println(q),
    Nothing => println("no quotient"),
  }
  free(a);
}
```

- A failed runtime check prints `tygin: runtime check failed at
  file:line:col: index 4 is out of bounds for length 4` (or `division by
  zero`, `no arm of this 'match' covers 'Circle'`, `this '+' overflows
  int64`, `precondition of 'f' does not hold: i < n (i = 5, n = 3)`, `to_u8(...):
  300 does not fit in u8`, `value 256 does not fit in u8`, `the array
  length is negative`, ...) and exits with status 4.
- In a `checked fn` these become runtime checks where unproved: indices,
  divisors, `match` coverage, overflow of `+ - * << / %` and unary `-`
  (int, u64, i128; only where overflow is an error, not under `overflow
  warn`/`off`), shift amounts, `slice`/`byte_at`/`arg`/`append_byte`
  bounds, `arr_new` lengths, `to_u8`/`to_u64`/`to_int` conversions that
  must fit, values stored in `u8`/`i32`/... elements, fields and vars, and each `&&`-part of a callee's `requires`
  (and a `u8`/`nat` parameter's range) that is a plain condition over
  the arguments: ints, bools, u64/i128, `len`, int/bool fields, simple
  enum variants, `+ - *`, comparisons, `&& || ! ==>`, `if`.
- Still proved in a `checked fn`: its `ensures`, written invariants,
  `assert`s (and any index inside them), `requires` parts over array
  contents, quantifiers, spec fns or division ("this part cannot become
  a runtime check: ..."), conversions (`to_u8`, `to_u64`, `to_int`),
  counted channels, termination, linearity; preconditions of calls
  through function values, trait objects and `spawn`.
- A line `checked` alone at the top of a file (with the imports) makes
  every plain `fn` of that file checked (`trusted fn` stays trusted;
  lemmas, spec fns, extern and convert fns unaffected); per file, like
  `overflow`. Prototype that way, then add `requires`/invariants until
  `tygin audit FILE` lists no `runtime` entries, then delete the line.
- `checked`/`trusted` go before `fn` only (also in `impl`), not on
  lemmas, axioms, spec fns or extern fns, and not both.
- `try_set` needs an array variable or a `&` param (not a field);
  `try_get`/`try_set` reject arrays of linear enums.
- `maybe`, `Nothing` and `Just` are reserved in programs that use these
  built-ins.
