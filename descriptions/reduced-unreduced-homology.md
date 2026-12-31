WAITING FOR: claude/reduced-unreduced-equivalence and claude/unreduced-homology, both on main. Delete this line before opening.
Title: feat: reduced and unreduced homology theories are equivalent

Roadmap: GeneralizedCohomology

This PR proves the homological form of `reducedEquivUnreduced`: `Eₙ(X, A) = Rₙ(X/A)` and `Rₙ(X) = Eₙ(X, *)` are inverse equivalences between unreduced and reduced homology theories with values in an abelian category. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.2 Reduced/unreduced comparison (G1.2)": "Construct inverse functors between the reduced and relative axiomatic theories and their natural isomorphisms." The API of the same section ends "the same holds for homology."

- `unreducedHomologyEquivReduced : UnreducedHomologyTheory C ≌ ReducedHomologyTheory C`: the equivalence, with simp lemmas for its functors, unit and counit.
- `ReducedHomologyTheory.toUnreduced`, with its connecting map `Rₙ₊₁(X/A) ⟶ Rₙ₊₁(Σ(A₊)) ≅ Rₙ(A₊)` (`toUnreduced_δ_app`).
- `UnreducedHomologyTheory.toReduced`, with its suspension isomorphism determined by `map_coneCollapse_comp_toReduced_suspensionIso_inv`.
- The functors `toUnreducedFunctor` and `toReducedFunctor` and the two comparison morphisms, which are isomorphisms.

Not here: products and pairings.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no such theories.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — everything is deduced from the cohomological statements through `ReducedHomologyTheory.op` and `UnreducedHomologyTheory.op`; no construction is repeated. The equivalence is not obtained as a composite of equivalences, because its functors would then not be the two constructions by definition. Searched "cohomology theory", "homology theory", "reduced unreduced", "Puppe", "excision" and "mapping cone" in the titles of the open PRs, and "homologyEquiv", "toReduced" on main.
- Q3 Hypotheses: declined — as in cohomology, the category is abelian for the exact sequence of a triple; I have no counterexample for a weaker assumption.
- Q4 Section variables: checked — the two constructions from reduced theories only ask for zero morphisms.
- Q5 Proofs of at most 50 lines: checked — all are below 50 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
