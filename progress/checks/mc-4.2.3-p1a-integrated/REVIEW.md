# Integrated P1a — coordinator review

Integrated accepted P1a on `programme` through `cb37cf174c5ebe2e94647155fe291ba29f5b4150`,
three commits on `4d7aad7bbc960619235410de67171c294d80df3c`. The accepted source files match
`48d011f4c32854723dddfe3b00eebc538675e656`. The initial cherry-pick stopped because the original
P1 `CellSubcomplex.lean` had never been integrated. Resolution included only its required generic
P1 dependencies from the preserved base: `TransfiniteComposition.lean`, `Concatenation.lean`,
`Pruning.lean`, `CellPresentation.lean`, and `CellSubcomplex.lean`. The rejected conditional
PseudoGenerating model files were not included.

The integrated scope is eight files and 1,859 additions. Independent replay against the exact
integrated base passed exact head/scope/hashes, actual `long_lines.py`, the eight-module
`--wfail` build, all eight warning-fatal source replays, native LocalAxioms **301/0**, six
ordinary-import standard-only axiom reports, focused isModule **8/8**, declaration spans, and
exact-base scoped lint (**301 declarations/13 environment linters/no findings**). `programme` was
fast-forwarded to the checked head.

Generic flattening and selected-cell membership are now available for the next prerequisite. MC
§4.2.3 is not complete: filtered small-subcomplex exhaustion and the non-strict hom estimate are
still missing. No full verifier, external CI, push or PR is claimed.
