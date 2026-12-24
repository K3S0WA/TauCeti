# MC §3.3.5 Direction A — coordinator acceptance

Accepted `9b76bcb1883ca1d56637613f03b5a8aa8426161f` on exact base
`0e483a31747d20010df1cf6d47f5129e4a554b81`, with three linear commits and six modified files,
**+92/-40**. SHA-256: `fe2b63a4e30335c8c2c6b5b0f3626e4532fddf8595d5fe7d4f62e0a6cf9f4727`,
`d50200cb473489bff39b542677e18d13abb8889d4af0a412724cb944a10dcae2`,
`42d5d2a8d09943d0415896c1ddee5cf53a2814736f423fe89da669506f4e129c`,
`cc5b38e44d102e006e3595eb332e6949b4d41b685fba6c3f036d5d192de8d591`,
`b1b25b09140bfc0477b3901219b141762a4ea48528f80659f02c059db94fca29`, and
`85edc8ec8bccbb6b161e3c5109d315b35ed91b0a53a2874b0e8287bd4d04f3d9`.

The span theorem retains all six cofibrancy hypotheses, only `fst` cofibrations and all three
component weak equivalences, concluding actual `WeakEquivalence (colim.map φ)`. The dual retains
all six fibrancy hypotheses, only `inl` fibrations and all three components, concluding actual
`WeakEquivalence (lim.map φ)`. The older separate two-sided `weakEquivalence_colim_map` remains
and passed a coordinator consumer. Only updated downstream call sites exist.

The new `isIso_map_precompose` lemma follows from genuine precomposition invariance and
`comparisonIso`; `pushoutSquareNatMap_right_right` is definitionally `colim.map φ`, and
`cocone_precompose_spanMap` gives the exact orientation. Both actual pushout squares use §3.3.2,
not the two-sided Brown theorem. No B wrapper or #66083 is used.

Independent replay passed exact hashes/scope, actual long lines, the **4,586-job --wfail** build,
all six source replays, **13** ordinary-import allowlisted axiom reports, arbitrary one-sided
consumers and the retained two-sided API, native LocalAxioms (**260/zero violations**), focused
six-module `isModule`, exact-base lint (**257 declarations/13 linters/no findings**) and spans at
most **42**. No full verifier, external CI, push or PR is claimed. A is selected for integration
as the smaller canonical strengthening.
