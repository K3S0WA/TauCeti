WAITING FOR: claude/unreduced-homology on main. Delete this line before opening.
Title: feat: the split augmentation in unreduced homology

Roadmap: GeneralizedCohomology

This PR splits the homology of a CW pair `(X, A)` as `Eₙ(X) ≅ Eₙ(A) ⊞ Eₙ(X, A)` if `X` retracts onto `A`, for every unreduced homology theory `E` with values in a balanced preadditive category. For a pointed CW complex this is the split augmentation `Eₙ(X) ≅ Eₙ(*) ⊞ Eₙ(X, *)`. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.2 Reduced/unreduced comparison (G1.2)": "For a nonempty pointed X prove the split augmentation sequence `Eⁿ(X) ≃ Eⁿ(*) ⊕ Ẽⁿ(X)`; prove the analogous homological statement." The cohomology form is in #68840; this is the homology form, with `Eₙ(X, *)` as the reduced group.

- `UnreducedHomologyTheory.isoBiprodOfRetraction`: the splitting given by a retraction `r : X ⟶ A`. Its projections are induced by `r` and by `(X, ∅) ⟶ (X, A)`, and the first inclusion is induced by `A ⟶ X`. It is natural in maps of pairs which commute with the retractions.
- `UnreducedHomologyTheory.augmentationIso`: the case of `(X, *)`, natural in based maps.
- `UnreducedHomologyTheory.isoBiprodOfHomologyRetraction`: the more general splitting given by a retraction of `Eₙ(A) ⟶ Eₙ(X)` in the target category, if `Eₙ(X) ⟶ Eₙ(X, A)` is an epimorphism. `epi_map_ambientπ_of_mono` gives a criterion for the latter.

Not here: the comparison of `Eₙ(X, *)` with a reduced homology theory.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. The splitting is `ShortComplex.Splitting.ofExactOfRetraction` and `ShortComplex.Splitting.isoBinaryBiproduct`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the cohomology statements of #68840 split by a section of `Eⁿ(X) ⟶ Eⁿ(A)`. The proofs here are direct: the splitting by a retraction is the one for which Mathlib has the isomorphism, so passing to the opposite category would be longer. `TopPair.HomologyPretheory.augmentationIso` on main is the splitting for homology pretheories on all pairs of spaces; it does not apply to functors on CW pairs. Searched `isoBiprodOfRetraction` and `augmentationIso` on main, and "augmentation homology splitting", "unreduced homology theory" and "reduced unreduced comparison" in the open PRs.
- Q3 Hypotheses: checked — for integral homology in degree 1 of the pair (disk, boundary circle), `Eₙ(A) ⟶ Eₙ(X)` has no retraction and `H₁(X) = 0` is not `H₁(A) ⊞ H₁(X, A)`. For the pair (circle, two points), in degree 1, `H₁(A) = 0`, so the zero map is a retraction of `H₁(A) ⟶ H₁(X)`, but `H₁(X) = ℤ ⟶ H₁(X, A) = ℤ²` is not an epimorphism and there is no splitting. Only the biproduct in the statement is assumed to exist. Declined: `[Balanced C]`, which `ofExactOfRetraction` uses; I have no counterexample.
- Q4 Section variables: checked — the lemmas on the retraction are stated before `[Balanced C]` and the biproduct are introduced.
- Q5 Proofs of at most 50 lines: checked — all are under 15 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
