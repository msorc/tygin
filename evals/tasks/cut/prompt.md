Write a Tygin program in the file `cut.tgn` that prints chosen fields of each
line of its standard input: `cut -d , -f 1,3-5`.

- `-f LIST` is required. LIST is one or more items separated by commas; an
  item is a field number `N` or a range `N-M` with `1 <= N <= M`. Fields are
  counted from 1.
- `-d C` sets the delimiter, a single byte. The default is a tab. The two
  options may come in either order.
- For each line print the chosen fields that the line has, in the order of the
  line and each once, joined by the delimiter. Print an empty line if it has
  none of them. A line without the delimiter is a single field.
- If the arguments are wrong in any way, print `usage: cut [-d CHAR] -f LIST`
  and nothing else, and exit with status 0.
