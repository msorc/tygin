Write a Tygin program in the file `invoice.tgn` that reads one JSON document
from standard input and prints an invoice. A document looks like this:

```
{"items": [{"name": "pen", "qty": 3, "price": 120},
           {"name": "ink", "qty": 1, "price": 999}],
 "discount": 10}
```

and its output is:

```
pen: 3 x 120 = 360
ink: 1 x 999 = 999
total 1223
```

- `items` is an array with at most 1000 elements. Each has a string `name`, a
  whole number `qty` from 0 to 10000, and a whole number `price` (in cents)
  from 0 to 100000000. Print the items in order.
- `discount` is a whole number of percent from 0 to 100, and 0 if the key is
  absent. The total is the sum less the discount, rounded down.
- Other keys are ignored.
- If the input is not valid JSON, print `error: not JSON`. If there is no
  `items`, or it is not an array, print `error: no items`. Otherwise, if
  `discount` is not valid, print `error: bad discount`. In these cases print
  nothing else.
- At the first item that is not valid, print `error: bad item K`, where K
  counts from 0, and stop. The lines of the items before it are still printed.
