WAITING FOR: claude/reduced-to-unreduced, claude/cone-cw-pair, claude/unreduced-triple and claude/cw-pair-quotient-iso, all on main. Delete this line before opening.
Title: feat: the reduced cohomology theory of an unreduced one

Roadmap: GeneralizedCohomology

This PR constructs, for an unreduced cohomology theory `E` on CW pairs with values in an abelian category, the reduced theory `Rⁿ(X) = Eⁿ(X, *)` on pointed CW complexes, and proves that this is a functor. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.2 Reduced/unreduced comparison (G1.2)": "Construct inverse functors between the reduced and relative axiomatic theories and their natural isomorphisms." This is the second of the two functors.

- `UnreducedCohomologyTheory.toReduced`, `UnreducedCohomologyTheory.toReducedFunctor`: the theory and the functor.
- `UnreducedCohomologyTheory.pointedSuspensionIso`: the suspension isomorphism `Eⁿ(X, *) ≅ Eⁿ⁺¹(CX, X) ≅ Eⁿ⁺¹(ΣX, *)`. `pointedSuspensionIso_hom_app_comp_map_coneCollapse` determines it, with no sign for the collapse `(t, x) ↦ [x, 1 - t]`.
- `UnreducedCohomologyTheory.homotopyQuotientIso`: the natural isomorphism `Eⁿ(X/A, *) ≅ Eⁿ(X, A)`, through the pointed homotopy category.
- `isIso_map_of_isIso_quotient_map`: a map of CW pairs inducing an isomorphism of quotients induces isomorphisms of relative groups.
- `PointedCWHomotopyCat.descend`: a homotopy invariant functor on based maps as a functor on the pointed homotopy category; `PointedCWHomotopyCat.quotient` is full.

Not here: that the two functors are inverse to each other; homology; products.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no such theories. `descend` is like `CategoryTheory.Quotient.lift`, which does not apply directly because `PointedCWHomotopyCat` is a full subcategory of a quotient.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — exactness is the sequence of the triple `(X, A, *)` from `Unreduced/Triple.lean`, and the relative groups of a quotient are `quotientIso`. Searched "cohomology theory", "homology theory", "reduced unreduced", "Puppe", "excision" and "mapping cone" in the titles of the open PRs, and "toReduced", "coneδ" on main.
- Q3 Hypotheses: declined — the category is abelian for the exact sequence of a triple and the five lemma, on which the suspension isomorphism and exactness rest; I have no counterexample for a weaker assumption. The definitions which do not need it ask for zero morphisms.
- Q4 Section variables: checked — the hypotheses on the category are stated separately for the declarations before the suspension isomorphism.
- Q5 Proofs of at most 50 lines: checked — all are below 50 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
