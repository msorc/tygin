Write a Tygin program in the file `restock.tgn` that reads a JSON document of
stock items from standard input, restocks the items that are low, and prints the
result as JSON. For this input (shown on several lines to be readable):

```
{"items": [{"sku": "A1", "qty": 5, "tags": ["new"]},
           {"sku": "B2", "qty": 10},
           {"sku": "C3", "qty": -2, "tags": null, "color": "red"}],
 "restock": 7,
 "owner": "ann"}
```

the output is this one line:

```
{"items":[{"sku":"A1","qty":12,"tags":["new","restocked"]},{"sku":"B2","qty":10,"tags":[]},{"sku":"C3","qty":5,"tags":["restocked"]}],"restock":7,"restocked":2}
```

## The document

The document is one JSON value, with white space allowed around it. It is
valid when:

- it is an object with the members `items` and `restock`;
- `items` is an array of objects, each with the members `sku`, a string,
  `qty`, a whole number from -2147483648 to 2147483647, and optionally `tags`,
  an array of strings (`null` is the same as no `tags`);
- `restock` is a whole number from 1 to 1000.

A number is a whole number if it is written with digits and an optional minus
sign only: `5.0` and `1e2` are not. Members with other names, in the document
or in an item, are ignored and not printed. No object has the same name twice.
Strings in the input use only the escapes `\"`, `\\`, `\n`, `\t` and `\uXXXX` (for
characters above U+007F, not in pairs), and no other control characters.

## What the program does

Every item with `qty` below 10 is restocked: `restock` is added to its `qty`,
and the tag `restocked` is added at the end of its `tags` unless the item has
it already. Other items stay as they are.

## Output

If the document is valid, the output is one line with no white space outside
strings, ending with a newline:

`{"items":[ITEM,...],"restock":R,"restocked":K}`

with an item as `{"sku":"..","qty":Q,"tags":[..]}`, the items in the order of
the input, `R` the value of `restock` and `K` the number of items that were
restocked. `tags` is always an array, empty if the item has none. In strings, `"`
is written `\"`, `\` is `\\`, a tab `\t` and a line break `\n`; every other
character is written as it is, so `\u00e9` of the input is printed as the UTF-8
bytes of `é`.

If the document is not valid, the output is a single line saying why, ending
with a newline, and nothing else is printed. The first of these that applies:

| The output | When |
|---|---|
| `error: invalid JSON` | the input is not exactly one JSON value (also when it is empty) |
| `error: not an object` | the value is not an object |
| `error: bad items` | `items` is missing or not an array |
| `error: bad restock` | `restock` is missing or not valid |
| `error: item I: not an object` | item number `I` is not an object |
| `error: item I: bad F` | item number `I` has a wrong `F`: the first of `sku`, `qty`, `tags`, in that order, that is missing (not for `tags`) or is not valid |

`I` counts from 0 and is the first item that is not valid. The exit status is
always 0.
