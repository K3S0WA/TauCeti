# Integrated non-strict hom bound — coordinator review

Integrated the accepted non-strict hom estimate through `5f4cccf793fa5ecb244b6f00ec9d5c05271eab13`
on `programme`, four commits on `f85b639259d72b6022c16d8056c36e4cce53aa29`.
`HomBound.lean`, `HomBoundLifting.lean`, and `HomBoundChecks.lean` match the accepted head
`86a175ce625908e71d2fff884d3231d844af3ee5`.

The first integrated build exposed that the filtered-lifting prerequisites were not yet on
`programme`. The integration therefore also included only the required generic files from the
preserved Smith-route base: `FilteredLifting.lean`, `FilteredClosure.lean`,
`FilteredSubsetPresentation.lean`, and `NaturalPresentation.lean`. The conditional Smith model
and PG packaging were not included.

The complete seven-file/1,475-line integrated scope passed exact head/scope/hashes, actual
`long_lines.py`, the seven-module `--wfail` build, all seven warning-fatal source replays, native
LocalAxioms **226/0**, 14 ordinary-import standard-only axiom reports, focused isModule **7/7**,
declaration spans, and exact-base scoped lint (**224 declarations/13 environment linters/no
findings**). `programme` was fast-forwarded to the checked head.

The non-strict estimate and right-lifting presentation are now available for the Smith route.
Simpson's strict statement remains refuted by the accepted counterexample. Filtered small-subcomplex
presentation and the full PGM theorem remain open. No full verifier, external CI, push or PR is
claimed.
