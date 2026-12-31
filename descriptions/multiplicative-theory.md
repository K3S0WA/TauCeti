Title: feat: multiplicative reduced cohomology theories

**WAITING** for the branch `claude/smash-suspension`, whose commits come first in this one.

Roadmap: GeneralizedCohomology

This PR defines multiplicative structures on a reduced cohomology theory with values in abelian groups. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.4 External and internal products (G1.4)": "A multiplicative theory includes natural biadditive maps `Ẽᵖ(X) × Ẽᑫ(Y) → Ẽ^(p+q)(X∧Y)`, with associativity, unit, interchange, graded symmetry and suspension laws as actual axioms".

- `TauCeti.ReducedCohomologyTheory.MultiplicativeStructure`: external products, with naturality, associativity, the left unit law, graded symmetry with the sign `(-1)^{pq}`, and `σ(a) × b = σ(a × b)`. The degree of a product is any `n` with a proof of `p + q = n`, so that no statement needs a cast.
- `MultiplicativeStructure.cross_suspension`: `a × σ(b) = (-1)^p σ(a × b)`. `MultiplicativeStructure.cross_one`: the right unit law. `MultiplicativeStructure.interchange`: `(a × b) × (c × d) = (-1)^{qr} (a × c) × (b × d)`.
- `MultiplicativeStructure.pull_suspensionSwap_susp_susp_cross`: a consequence of the two suspension laws, that the exchange of the two suspension coordinates acts by `-1` on the double suspension of a product.

Difference from the text of the roadmap: the second suspension law, the right unit law and the interchange law are theorems here and not axioms, since they follow from the other laws. The structure is equivalent, and a construction of an example has less to prove.

Not here: relative products, examples, representability by ring spectra.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib has no products on homology or cohomology theories.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. Searched on main: `Multiplicative`, `cross`, `ReducedCohomologyTheory`; in open PRs: "smash", "multiplicative cohomology", "cup product", "cross product". The library `formal-math-library/quantum-topology` has a structure `MultiplicativeCohomologyTheory` (`library/Canon/AlgebraicTopology/GeneralizedCohomology/Multiplicative.lean`), with internal and relative cup products and their signs as axioms, for theories on pairs. The present one has only external products of reduced theories as data, and internal products are to be derived from them. No code of it was used.
- Q3 Hypotheses: checked — no change. The theorems hold for every multiplicative structure.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 25 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
