Title: feat: excision for the quotient of a pair of spaces

Roadmap: GeneralizedCohomology

Let `f : (X, A) ⟶ (Y, B)` be a map of pairs of spaces such that `X ⟶ Y` is a closed embedding, `B` is closed, `f⁻¹(B) = A` and `Y` is the union of `B` and the image of `X`. This PR proves that `X/A ⟶ Y/B` is a homeomorphism; the subspaces may be empty. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.2 Reduced/unreduced comparison (G1.2)": "Construct `Eⁿ(X) ≃ Ẽⁿ(X₊)` and `Eⁿ(X,A) ≃ Ẽⁿ(X/A)` for CW cofibration pairs, taking X/∅=X₊." For subcomplexes with `X = A ∪ B` it gives `A/(A ∩ B) ≅ X/B`, from which the relative theory `Eⁿ(X, A) = Ẽⁿ(X/A)` satisfies excision.

- `TopPair.isHomeomorph_ordinaryPairQuotientMap`: the statement above, for the map induced on the quotients.

Not here: its use for CW pairs.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has quotients of spaces by relations, and no pair quotient `X/A` with basepoint.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the nearest result is `ordinaryPairQuotientHomeomorph` in the same file, for a compact ambient space and a target without a subspace. Excision for relative `K⁰` on main (`TauCeti.RelativeTopologicalKZero.pullback_bijective_of_bijOn`) is about compact Hausdorff pairs and does not state a homeomorphism of quotients. Searched `IsHomeomorph` with `ordinaryPairQuotient` on main, and "excision" and "mapping cone" in the titles of the open PRs.
- Q3 Hypotheses: checked — each is needed. Closed embedding: `([0,1), ∅) ⟶ (S¹, ∅)` is a continuous bijection satisfying the rest. `B` closed: for `Y = [0,1]`, `B = (0,1]`, `X = {0}`, `A = ∅` the quotient `X/A` is discrete with two points and `Y/B` is not. `f⁻¹(B) ⊆ A`: `(point, ∅) ⟶ (point, point)`. Covering: `(∅, ∅) ⟶ (point, ∅)`.
- Q4 Section variables: checked — the theorem uses none.
- Q5 Proofs of at most 50 lines: checked — all are below 50 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
