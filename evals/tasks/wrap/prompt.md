Write a Tygin program in the file `wrap.tgn` that re-wraps the paragraphs of
its standard input. The line width is its only argument: `wrap 40`.

- Words are separated by spaces, tabs and line ends. Paragraphs are separated
  by one or more lines that contain no word.
- Fill the lines of each paragraph greedily: words are joined by one space,
  and a word goes on the current line if the line then has at most WIDTH
  bytes. Otherwise it starts a new line. A word longer than WIDTH gets a line
  of its own and is not split.
- Print exactly one empty line between two paragraphs, and none before the
  first or after the last one. Every printed line ends with a newline and has
  no spaces at its ends.
- If the argument is missing, is not a whole number above 0, or is not the
  only one, print `usage: wrap WIDTH` and nothing else, and exit with status 0.
