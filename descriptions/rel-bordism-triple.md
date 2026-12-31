Title: feat: the exact unoriented bordism sequence of a triple
WAITING on `claude/rel-bordism-exact`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

For subsets `B ⊆ A` of a space `X` this PR proves that the sequence

`⋯ → 𝔑ₙ₊₁(X, B) → 𝔑ₙ₊₁(X, A) → 𝔑ₙ(A, B) → 𝔑ₙ(X, B) → 𝔑ₙ(X, A) → ⋯ → 𝔑₀(X, A) → 0`

is exact. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "pair/triple long exact sequences" and "Boundary is natural for pair maps and is the connecting homomorphism in the pair and triple sequences."

- `RelBordismGroup.mapOfSubset`, `tripleBoundary`: the homomorphisms; the one from `(A, B)` to `(X, B)` is `mapSubtype`, defined with the groups. The connecting homomorphism is the boundary followed by the homomorphism from the group of `A` to that of `(A, B)`; `tripleBoundary_map`: it is natural.
- `exact_tripleBoundary_mapSubtype`, `exact_mapSubtype_mapOfSubset`, `exact_mapOfSubset_tripleBoundary`, `mapOfSubset_surjective`: exactness.

The proof uses only the exact sequences of the three pairs.

Not here: excision and Mayer–Vietoris.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds. The open proposal leanprover-community/mathlib4#31350 is about closed manifolds as well.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the absolute `BordismCycle`, `Bordism` and nothing relative: searched for `RelBordism`, `RelativeBordism`, `Relative` in `Geometry/Manifold/Bordism` and "relative cycle". Searched the open PRs for relative bordism, relative cobordism, relative cycle bordism, bordism pair and bordism excision: nothing. `AlgebraicTopology` on main has sequences of triples for singular homology and for homology theories on CW pairs, whose data are not available for bordism of arbitrary pairs.
- Q3 Hypotheses: checked — `B ⊆ A`: for `X` an interval and `A`, `B` two different points, `tripleBoundary` is zero in degree zero, but `mapSubtype` goes from a nonzero group to zero.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
