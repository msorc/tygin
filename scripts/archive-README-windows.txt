Tygin @VERSION@
================

Tygin is a language with Z3-checked dependent types, linear arrays and
compilation to C. This archive holds:

  tygin.exe    the compiler
  z3.exe       the Z3 solver @Z3@ (MIT licence: LICENSE-z3), which tygin
               finds by itself because it sits beside tygin.exe
  *.dll        the runtime of Microsoft's C++ compiler, which z3.exe needs
  LICENSE      tygin's licence (MIT)

You also need a C compiler with the mingw-w64 libraries. One of:

  zig          winget install zig.zig, or https://ziglang.org/download
  llvm-mingw   https://github.com/mstorsjo/llvm-mingw/releases (its bin
               directory on PATH)

Put this directory on PATH, then:

  tygin version
  tygin init myapp        a project with a program, a test and the skill for
                          coding agents

What programs for Windows cannot do yet (sockets, TLS, child processes) is in
docs/tooling.md of the source repository, "Programs for Windows".
TYGIN_SMT=C:\path\to\z3.exe overrides the solver; CC overrides the C compiler.
