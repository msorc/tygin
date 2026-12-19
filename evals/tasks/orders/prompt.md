Write a Tygin program in the file `orders.tgn` that reads orders from standard
input, one record to a line, and prints them as one JSON document. An input
looks like this:

```
order 17 vip Ann Smith
line A-100 2 1500
line B-7 1 250 gift wrap
order 18 plain Bob
line C-1 10 99
```

and the output is one line (it is shown here on several lines to be readable):

```
{"orders":[
  {"orderId":17,"customer":{"name":"Ann Smith","tier":"vip"},
   "lines":[{"sku":"A-100","quantity":2,"unitCents":1500,"note":null},
            {"sku":"B-7","quantity":1,"unitCents":250,"note":"gift wrap"}],
   "totalCents":3250},
  {"orderId":18,"customer":{"name":"Bob","tier":"plain"},
   "lines":[{"sku":"C-1","quantity":10,"unitCents":99,"note":null}],
   "totalCents":990}],
 "orderCount":2,"lineCount":3}
```

## Input

The input is well formed, so there are no errors to report. The fields of a
line are separated by single spaces.

- `order ID TIER NAME`: starts an order. `ID` is a whole number from 0 to
  1000000000, `TIER` is `vip` or `plain`, and `NAME` is the rest of the line,
  never empty. It may hold spaces, quotes, braces, tabs and non-ASCII (UTF-8)
  bytes.
- `line SKU QUANTITY CENTS [NOTE]`: a line of the most recent `order`. `SKU` has
  no spaces (it is taken as it is: it may hold quotes and backslashes, and a
  backslash in it means nothing special), `QUANTITY` is from 0 to 1000 and
  `CENTS` from 0 to 1000000. If there
  is a note, it is everything after the one space that follows `CENTS`, exactly
  as it is (it may begin or end with spaces); a note is never empty. A `line`
  never comes before the first `order`.
- In `NAME` and in `NOTE`, a backslash is always followed by `n` or by another
  backslash: `\n` (two bytes) stands for a line break and `\\` for one
  backslash. So the text of a name or a note may hold line breaks, though the
  input line does not.
- Empty lines are ignored. There are at most 1000 orders and 10000 `line`s.

## Output

- It is a single line of JSON with no spaces or line breaks outside strings,
  ending with a newline, and the keys are in the order shown above. Without
  orders it is `{"orders":[],"orderCount":0,"lineCount":0}`.
- `orders` has the orders in the order of the input, each with its `lines` (an
  empty array if it has none) in the order of the input.
- `tier` is the string `"vip"` or `"plain"`.
- `note` is `null` when the line has no note, else a string.
- `totalCents` is the sum of `QUANTITY * CENTS` over the lines of the order.
  `orderCount` and `lineCount` are the numbers of orders and of lines of the
  whole input.
- Strings are written as JSON: `"` is written `\"`, `\` is `\\`, a tab `\t` and
  a line break `\n`. No other byte of a string is changed: UTF-8 stays as it
  is, and `/` is not escaped. Input never holds other control characters.
- The program prints nothing else and exits with status 0.
