# MC §3.3.5 Direction B — coordinator acceptance

Accepted `f8da6463706fcfd1505ce30600cad908cb5b5702` on exact base
`0e483a31747d20010df1cf6d47f5129e4a554b81`, with five linear commits and three new files,
**425 additions**. SHA-256: `7907834eb013b437f2a36a53a6dad26d17de28c4532d53f6ec7035329e534508`,
`4f6cde9e2267ba06f384f8b58f6b6c967478d78dab6d01d62bbff0b78d05fa84`, and
`99d58e794ea512de7ed244f3b5c341ac68a811ac2177e641bbed339e89cd98e5`.

The span theorem preserves all six cofibrancy hypotheses, only `fst` cofibrations and all three
component weak equivalences, concluding actual `WeakEquivalence (colim.map φ)`; the dual preserves
all six fibrancy hypotheses, only `inl` fibrations and all three components, concluding actual
`WeakEquivalence (lim.map φ)`. No second-leg, properness, Kan or simplicial-set premise occurs.

The proof applies two-sided gluing only to the projectively cofibrant lift, proves both actual
resolution-pushout comparisons via the one-sided §3.3.2 theorem and genuine `pushoutSquareMap`
characterization, then uses `resolutionMap_fac` and two-out-of-three. The opposite colimit map is
correctly identified with actual `lim.map`. No Direction A wrapper or #66083 is used.

Independent replay passed exact hashes/scope, actual long lines, the **4,588-job --wfail** build,
all three source replays, **22** ordinary-import allowlisted axiom reports, independent arbitrary
span/cospan consumers, native LocalAxioms (**36 declarations/zero violations**), focused
three-module `isModule`, exact-base lint (**36 declarations/13 linters/no findings**) and spans at
most **48**. No full verifier, external CI, push or PR is claimed. B remains an accepted
independent alternative, not integrated or stacked on A.
