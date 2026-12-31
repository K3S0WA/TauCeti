WAITING FOR: claude/unreduced-cohomology (#68840) and claude/pointed-quotient-adjunction, both on main. Delete this line before opening.
Title: feat: the pointed quotient of a CW pair

Roadmap: GeneralizedCohomology

This PR constructs the functor `(X, A) ↦ X/A` from CW pairs to pointed CW complexes, as a left adjoint of `Y ↦ (Y, *)`. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.2 Reduced/unreduced comparison (G1.2)": "Construct `Eⁿ(X) ≃ Ẽⁿ(X₊)` and `Eⁿ(X,A) ≃ Ẽⁿ(X/A)` for CW cofibration pairs, taking X/∅=X₊." The functor is what is needed to state the second isomorphism, and to turn a reduced theory into an unreduced one.

- `TopPair.isPointedCW_pointedQuotient`: the pointed quotient of a CW pair is a pointed CW complex.
- `CWPair.quotient`: the functor from CW pairs to pointed CW complexes and based maps.
- `CWPair.quotientAdjunction`: it is left adjoint to `CWPair.pointed`, and the unit is the collapse map `(X, A) ⟶ (X/A, *)`.
- `CWPair.homMk_quotient_map_eq_of_homotopic`: homotopic maps of CW pairs induce the same morphism of the pointed homotopy category. `CWPair.homotopic_pointed_map` is the statement for `CWPair.pointed`.

Not here: the isomorphism `Eⁿ(X, A) ≅ Eⁿ(X/A, *)`.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib has no quotients of CW pairs. The adjunction is restricted to full subcategories by `Adjunction.restrictFullyFaithful`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the CW structure is `Topology.RelCWComplex.Subcomplex.instCWComplexOrdinaryPairQuotient`, for a subcomplex of a given CW complex, and `BasedTopologicalSpace.isPointedCW_pairQuotient` is the case of a based complex. Here `(X, A)` is a pair for which a CW structure exists, and `X` has no basepoint. Searched `PairQuotient` on main, and "CW pair quotient" and "quotient of a pair based space" in the open PRs. #76512 has the connecting morphism `X/A ⟶ ΣA` for a based complex.
- Q3 Hypotheses: checked — in `isPointedCW_pointedQuotient` the pair must be a CW pair: for `A` the open interval in `X = [0, 1]`, the quotient is not Hausdorff.
- Q4 Section variables: checked — there are none.
- Q5 Proofs of at most 50 lines: checked — all are under 15 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
