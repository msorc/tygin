Tygin @VERSION@
================

Tygin is a language with Z3-checked dependent types, linear arrays and
compilation to C. This archive holds:

  tygin        the compiler
  z3           the Z3 solver @Z3@ (MIT licence: LICENSE-z3), which tygin
               finds by itself because it sits beside the tygin binary
  LICENSE      tygin's licence (MIT)

You also need a C compiler (gcc or clang):

  Debian/Ubuntu  apt install build-essential
  Fedora/RHEL    dnf install gcc
  Arch           pacman -S gcc
  macOS          xcode-select --install

Put this directory (or a symlink to tygin) on PATH, then:

  tygin version
  tygin init myapp        a project with a program, a test and the skill for
                          coding agents

Documentation and examples: the docs/ directory of the source repository.
TYGIN_SMT=/path/to/z3 overrides the solver; CC overrides the C compiler.
