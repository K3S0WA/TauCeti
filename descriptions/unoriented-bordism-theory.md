Title: feat: unoriented bordism is a homology theory on CW pairs
WAITING on `claude/bordism-disjoint-union` and `claude/bordism-subcomplexes` and `claude/homology-theory-nonnegative`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

This PR proves that the unoriented bordism groups of pairs form an unreduced homology theory on CW pairs, with the boundary as connecting map. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "Construct boundary Ω_n(X,A)→Ω_(n−1)(A), pair/triple long exact sequences, excision and Mayer–Vietoris with their actual witness maps", and "Boundary is natural for pair maps and is the connecting homomorphism in the pair and triple sequences."

- `unorientedBordismTheory : UnreducedHomologyTheory.{u} AddCommGrpCat.{u + 1}`, with `unorientedBordismTheoryObjEquiv` (`_map`, `_δ`) for its values, maps and connecting maps in degrees `n ≥ 0`, `unorientedBordismTheoryAbsoluteEquiv` for the pairs `(X, ∅)`, and `isZero_unorientedBordismTheory_of_neg`.
- `RelBordismGroup.pairFunctor`, `RelBordismGroup.pairBoundary`: the functors and natural connecting maps, on all topological pairs, with homotopy invariance, exactness and additivity there. Only excision for two subcomplexes needs a CW structure.
- `AddCommGrpCat.exact_mk₂_iff`: exactness of two composable arrows of abelian groups is `Function.Exact`.

Not here: products; the representing spectrum; other tangential structures; a version with values in the universe of the spaces, by smallness.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds, and no bordism groups.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the cycles and bordisms but no bordism groups. Searched it for `BordismGroup` and `RelBordismGroup`, and the open PRs for bordism with the words of this title: nothing. For `exact_mk₂_iff` main and Mathlib have the version for short complexes, `ShortComplex.ab_exact_iff_function_exact`, which the proof uses. `AddCommGrpCat.directSumCofanIsColimit`, on main, is used for coproducts.
- Q3 Hypotheses: checked — the CW structure is used for excision only, and there the two subcomplexes have to cover the space, as in the axiom.
- Q4 Section variables: checked — no change; unused ones are not in the statements.
- Q5 Proofs of at most 50 lines: checked — all are shorter.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
