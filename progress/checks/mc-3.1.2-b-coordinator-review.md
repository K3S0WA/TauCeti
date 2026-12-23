# MC §3.1.2 Direction B — coordinator acceptance

Accepted `49be752aae83a2f7b12a001496ba6c22d8bcd3b5` on
`al/homotopy-colimit-invariance`, based on `51a5676c9f529878d9a8dce22d9cd0f0d9d1b4df`.
The exact +339 two-file change has core SHA-256
`a5796add0c1fcf7ce0f1982c9ea8e17a73c9d3a8da7a8b547ab90cfff69b6214` and consumer SHA-256
`53465ee50a5c2b51e619770247c9e2004383ed56b959288c5cf127beb9294b19`.

The precompose and extend iff theorems first use canonical-localization Hom equivalences and then
the accepted arbitrary-localization transport. `homotopyColimitIso` has actual desc-based forward
and inverse maps and both inverse equations; its hom/inv cocone specs prove compatibility and
`homotopyColimitIso_hom_eq` proves uniqueness of a compatible forward map. The discrete-PUnit
consumer constructs source/target diagrams, a levelwise weak equivalence, two exhibited cocones,
and the comparison compatibility equation.

Independent replay passed actual `long_lines.py`, both warning-fatal replays, the **2,222-job**
build, all **28** principal axiom reports (only `propext`, `Classical.choice`, `Quot.sound`),
native LocalAxioms (**34 declarations/zero violations**), and exact-base scoped lint
(**34 declarations/13 environment linters/no findings**). Declaration spans are at most 21.
The exact two-file TauCeti-only diff and clean worktree pass.

This is a complete local alternative to A, not full verification or external CI. A remains
selected and integrated; B is preserved as the canonical-localization alternative, not stacked.
