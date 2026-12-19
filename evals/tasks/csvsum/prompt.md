Write a Tygin program in the file `csvsum.tgn` that sums one column of a CSV
table read from standard input. The column's name is its only argument:
`csvsum qty`.

- Each input line is one record; the first line holds the column names.
  Fields are separated by commas. In a field, a part between double quotes may
  contain commas, and inside quotes `""` stands for one quote character. The
  quotes themselves are not part of the field.
- Skip empty lines after the first. Add up the fields of the named column that
  are whole numbers (an optional `-`, then digits). Count every other non-empty
  line as skipped: the field is missing or not a whole number, or a quote in
  the line is never closed.
- If several columns have the name, use the first one.
- Print two lines, `sum S` and `skipped K`. All sums in the input are below
  10^15 in absolute value.
- If the first line has no such column, or the input is empty, print
  `no such column` and nothing else.
- Without exactly one argument, print `usage: csvsum COLUMN` and nothing
  else, and exit with status 0.
