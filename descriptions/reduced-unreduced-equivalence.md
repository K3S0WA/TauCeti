WAITING FOR: claude/unreduced-to-reduced on main. Delete this line before opening.
Title: feat: reduced and unreduced cohomology theories are equivalent

Roadmap: GeneralizedCohomology

This PR proves that the functors `R ↦ ((X, A) ↦ Rⁿ(X/A))` and `E ↦ (X ↦ Eⁿ(X, *))` are inverse equivalences between reduced cohomology theories on pointed CW complexes and unreduced cohomology theories on CW pairs, with values in an abelian category. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.2 Reduced/unreduced comparison (G1.2)": "Construct inverse functors between the reduced and relative axiomatic theories and their natural isomorphisms."

- `reducedEquivUnreduced : ReducedCohomologyTheory C ≌ UnreducedCohomologyTheory C`: the equivalence, with simp lemmas for its functors, unit and counit.
- `ReducedCohomologyTheory.comparison : E ⟶ E.toUnreduced.toReduced`: the unit `Rⁿ(X) ⟶ Rⁿ(X/*)`. It commutes with the suspension isomorphisms by `CWPair.boundary_cone`.
- `UnreducedCohomologyTheory.comparison : E.toReduced.toUnreduced ⟶ E`: the counit `Eⁿ(X/A, *) ⟶ Eⁿ(X, A)`. It commutes with the connecting maps: this is reduced to the pair `(C(A₊), A₊)`.
- `ReducedCohomologyTheory.eval` and `ReducedCohomologyTheory.isIso_iff_isIso_app`: a morphism of theories is invertible if it is so on every complex in every degree. The homology version, already on main, is now deduced from it.

Not here: multiplicative theories, which the roadmap asks for in the same place, and homology, which is the next PR.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no such theories. The equivalence is built from the unit, the counit and one triangle identity.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the comparison maps come from `CWPair.quotientAdjunction`. The proof of the homology version of `isIso_iff_isIso_app` on main is replaced, so that there is one proof. Searched "cohomology theory", "homology theory", "reduced unreduced", "Puppe", "excision" and "mapping cone" in the titles of the open PRs, and "reducedEquiv", "comparison" on main.
- Q3 Hypotheses: declined — the category is abelian because the functor `toReducedFunctor` needs it; I have no counterexample for a weaker assumption.
- Q4 Section variables: checked — `isIso_iff_isIso_app` and `eval` only ask for zero morphisms.
- Q5 Proofs of at most 50 lines: checked — all are below 50 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
