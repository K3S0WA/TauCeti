# `pr/sub-morse-triad-r2` — coordinator acceptance

Exact head `0b0c7c29f51bc69991acbaace1d95499f88a4ea3`, one commit over the merge head
`7a47e5a960ea755156cd8f896b14822c7bf31d4c`, with upstream base
`c564c6809e20ce0e993ffd41f1f2b6197a11b1ac`. The original `pr/sub-morse-triad` and
`pr/sub-morse-triad-r1` refs are unchanged.

The second-review findings are implemented: the replacement criterion uses direct `MapsTo` data and
only boundary inclusion, with no compactness or auxiliary interior function; the interior Morse
characterization needs no separate smoothness premise; scalar/interpolation APIs are generalized
without forcing the Euclidean boundary-defining-function results into an arbitrary model; endpoint
fibres use pointwise bounds and endpoint values; the shared endpoint helper, line-map construction,
weak-Whitney `MapsTo` neighbourhood, direct extension composition and corrected names/docstrings are
in place. No collar, gluing or handle result was added.

Independent exact-head checks:

- Six-file `+620/-1` scope, source hashes, immutable predecessor refs, size and forbidden scans.
- Six-module ordinary build: **12,898 jobs, pass**.
- All six exact-source warning-fatal replays: **pass**.
- Ordinary-import consumer: **pass**, with 15 standard-only principal axiom reports.
- Native LocalAxioms: **230 declarations, zero violations**.
- Exact-base scoped lint: **225 declarations, 13 environment linters, no findings**.
- Actual `long_lines.py`; conservative declaration spans at most **50** lines.

`boundaryHeight` and `triadInterpolation` require `@[expose]` for their exported defining equations
at this toolchain; this was necessary for compilation and is documented in `QUALITY.md`. A separate
global `lake build --wfail` was not accepted as a verdict because it replays upstream Mathlib
bibliography warnings and exits 1. The successful ordinary build and the six direct warning-fatal
replays are reported separately; no successful global run is claimed.

Q1–Q5 evidence is in `QUALITY.md`. No full verifier, external CI, push, PR, issue or comment is
claimed. Claude can apply this branch to TauCeti#70404.
