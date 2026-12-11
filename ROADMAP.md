# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in the "Known gaps" of [CLAUDE.md](CLAUDE.md).

## Next (agreed order)

The first two items decide whether Tygin stays a verified niche language
or becomes a general-purpose language that also verifies.

1. **The rest of the collections.** `Ord` without `Copy` in a
   generic's own check (today linearity at a text or record is checked
   per instance).
2. **Standard library.** kqueue on
   macOS, TLS on sockets.
3. **Tooling.** Windows and
   cross-compilation.
