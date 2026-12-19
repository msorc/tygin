# Errors: result, option and ?

```tygin
// result[T, E] and option[T] are built in. 'e?' gives the Ok (Some)
// value; on Err (None) the whole function returns it at once.
enum bad { Empty, NotNumber, Negative(v: int) }

fn number(t: &text(n)) -> result[int, bad] {
  if n == 0 {
    Err(Empty)
  } else {
    match parse_int(t) {
      NotInt => Err(NotNumber),
      IsInt(v) => if v < 0 { Err(Negative(v)) } else { Ok(v) },
    }
  }
}

// Nothing to give on success: result[unit, E] and Ok(()).
fn check_sign(v: int) -> result[unit, bad] =
  if v >= 0 { Ok(()) } else { Err(Negative(v)) }

// Same error type E as the operands; Ok's type may differ. 'checked' (here
// and below): the arithmetic on parsed numbers is tested at run time.
checked fn sum(a: &text(i), b: &text(j)) -> result[int, bad] {
  let x = number(a)?;
  let y = number(b)?;
  Ok(x + y)
}

// '?' may nest inside an expression; operands run first, left to right.
fn digit(b: int) -> (r: option[int])
  ensures r == Some ==> 0 <= r.value && r.value <= 9
= if 48 <= b && b <= 57 { Some(b - 48) } else { None }

fn two_digits(t: &text(n)) -> option[int] {
  if n < 2 {
    None
  } else {
    Some(digit(byte_at(t, 0))? * 10 + digit(byte_at(t, 1))?)
  }
}

// Owned linear values must be used up before a '?' (else: "'buf' would
// leak if this '?' returns early"); borrowed ones are fine.
checked fn scaled(t: &text(n), k: int) -> result[int, bad] {
  let buf = arr_new(2, k);
  let f = buf[0];
  free(buf);
  let v = number(t)?;
  Ok(v * f)
}

// Or 'defer free(buf);' right after it: the checker puts the free at
// every exit of the block (its end, break/continue, each '?'). It must
// stay owned until then (borrow it, don't use it up). 'errdefer free(v);'
// frees only when a '?' returns early: for a value returned on success. A
// branch whose value is 'Err(x)' is no early return: write 'Err(x)?' there.
// The deferred expression must be unit: write 'defer if !close_file(f)
// { .. }', not 'defer close_file(f);' (a failed close would be lost).
checked fn scaled_defer(t: &text(n), k: int) -> result[int, bad] {
  let buf = arr_new(2, k);
  defer free(buf);
  let v = number(t)?;
  Ok(v * buf[0])
}

// In a loop a '?' returns from the whole function; nothing owned from
// before the loop may be alive there (borrow it, or 'defer' its free).
checked fn all_digits(t: &text(n)) -> option[int] {
  var v = 0;
  for b in t {
    v = v * 10 + digit(b)?;
  }
  Some(v)
}

fn main() {
  let a = "12";
  match sum(a, a) {
    Ok(v) => println(v),  // 24
    Err(_) => println("error"),
  }
  match sum(a, "-3") {
    Ok(v) => println(v),
    Err(e) => match e {
      Negative(v) => println(v),  // -3
      _ => println("other"),
    }
  }
  match two_digits(a) {
    Some(v) => println(v),  // 12
    None => println("none"),
  }
  match scaled(a, 2) {
    Ok(v) => println(v),  // 24
    Err(_) => println("error"),
  }
  match all_digits("-3") {
    Some(v) => println(v),
    None => println("none"),  // '-' is not a digit
  }
}
```

`r == Ok`, `r != Ok`, `o == Some` test the variant without moving the value;
a `match` in either branch needs only the arms that are left.

`?` also works where code may not run or runs often, with the facts of
the code written out: `let v = if i < n { f(i)? } else { 0 };`,
`while i < len(a) && check(a, i)? < 10 { .. }`. Not in a loop's
invariant or measure, or in `assert`/contracts/lemmas. `import
"std/errors"` adds context as a text:
`read_file(p, 1000).err_text("reading the config")?` (any copied error
to `text`), `.err_context("..")` and `.err_context_text(f"item {i}")` on
a `result[T, text]`; the caller frees the text. To change the error type, declare
`convert fn from_bad(e: bad) -> app_error = Parse(e)`: every `?` on a
`result[_, bad]` in a function returning `result[_, app_error]` then
returns `Err(from_bad(e))`. `maybe[T]`
from `try_get`/`try_div` is not an `option`: convert it with
`match try_get(a, i) { Just(v) => Ok(v), Nothing => Err(Missing) }`,
then use `?`. `?` works in `checked fn` and `trusted fn` too.
