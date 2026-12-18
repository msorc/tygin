Write a Tygin program in the file `wordfreq.tgn` that finds the most frequent
words of its standard input.

- A word is a longest run of ASCII letters. Every other byte separates words.
- Upper and lower case count as the same word; print words in lower case.
- Print one line per word, `COUNT WORD`, the most frequent first. Words with
  the same count are printed in alphabetical order.
- Print at most 10 words. Print nothing if there are no words.

For the input `The cat, the dog. A cat's hat` the output is:

```
2 cat
2 the
1 a
1 dog
1 hat
1 s
```
