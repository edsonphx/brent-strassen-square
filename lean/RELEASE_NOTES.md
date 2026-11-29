# Strassen-square Lean formalization v1.2.1

Lean formalization of the exact local Krull dimension 197 at the ordered
recursive Strassen-square point in characteristics three and zero.
The Lean package includes the local Hilbert function, formal branches and
their intersection, smooth endpoints, and Li–Wang–Hu and AlphaTensor
comparisons.

All 635 proof modules built, the final dependency build completed 3,052
Lake jobs, and the standalone axiom audit passed with only `propext`,
`Classical.choice`, and `Quot.sound`. Independent kernel replay was not
performed.

The source archive includes the generated catalogue modules, dependency
pins, certificate generators, and Linux build tools. The optional Linux
checkpoint contains the compiled K00–K24 Li–Wang–Hu kernel certificate
blocks. `SHA256SUMS.txt` identifies both archives. The [Linux build guide](https://github.com/edsonphx/brent-strassen-square/blob/v1.2.1/lean/BUILD.md),
[cloud measurements](https://github.com/edsonphx/brent-strassen-square/blob/v1.2.1/lean/HARDWARE.md),
and [axiom audit](https://github.com/edsonphx/brent-strassen-square/blob/v1.2.1/lean/AXIOM_AUDIT.md)
are in the tagged source.

This revision refreshes the preprint verifier’s file checksums after the
Lean documentation update. The proof sources and compiled checkpoint are
identical to v1.2.0.
