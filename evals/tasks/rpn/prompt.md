Write a Tygin program in the file `rpn.tgn`: a calculator for expressions in
reverse Polish notation. It evaluates each line of standard input by itself.

- Tokens are separated by one or more spaces. A token is a whole number that
  fits in 64 bits (an optional `-`, then digits) or one of the operators
  `+ - * / %`, which replace the top two values `a b` of the stack (`b` on
  top) by the result.
- Arithmetic is on signed 64-bit integers. `/` rounds toward zero, and `%`
  has the sign of `a`, so that `a == (a / b) * b + a % b`.
- For each line print the one value left on the stack, or a message. The
  first problem in the line, from left to right, decides the message:
  - `error: bad token` for any other token
  - `error: stack underflow` if an operator finds fewer than two values
  - `error: division by zero` for `/` or `%` by 0
  - `error: overflow` if the result of an operator does not fit in 64 bits
  - `error: leftover values` if more than one value is left at the end
- Print nothing for a line without tokens.
