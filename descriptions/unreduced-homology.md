WAITING FOR: claude/unreduced-cohomology (#68840) on main. Delete this line before opening.
Title: feat: unreduced homology theories on CW pairs

Roadmap: GeneralizedCohomology

This PR defines unreduced homology theories on CW pairs and their maps, and proves that they are dual to unreduced cohomology theories. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.1 Theory categories (G1.1)": "Shape unreduced homology after native `TopPair.HomologyPretheory` and its Eilenberg–Steenrod axiom interfaces, restricted to CW pairs and extended by the comparison. Define its homological degree −1 boundary and direct-sum wedge axiom; the cohomological version follows the corresponding opposite category with its integer grading. Define maps of theories to preserve the boundary and suspension identifications, not merely degreewise natural maps." It continues #68840.

- `TauCeti.UnreducedHomologyTheory`: functors `Eₙ` on CW pairs with natural connecting maps `Eₙ₊₁(X, A) ⟶ Eₙ(A)`, homotopy invariance, the exact sequence of a pair, excision for two subcomplexes which cover a CW complex, and disjoint unions sent to coproducts. There is no dimension axiom.
- `TauCeti.UnreducedHomologyTheory.Hom` and the category of theories: natural maps in every degree which commute with the connecting maps.
- `TauCeti.UnreducedHomologyTheory.op`, `TauCeti.UnreducedCohomologyTheory.unop` and `UnreducedHomologyTheory.opEquiv`: homology theories in `C` are contravariantly equivalent to cohomology theories in `Cᵒᵖ`. The degree does not change and there is no sign.
- `UnreducedCohomologyTheory.isIso_iff_isIso_app` and `UnreducedHomologyTheory.isIso_iff_isIso_app`: a map of theories is an isomorphism exactly when it is one on every CW pair in every degree. `eval` is evaluation in one degree.

Not here: the splitting of the homology of a pair, the sequence of a triple, and the comparison with reduced theories.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib's `TopPair.HomologyPretheory`, its category and its axioms (homotopy invariance, excision, exactness of pairs, `IsAdditive`) are for functors on all pairs of spaces. Excision there is for subsets of arbitrary spaces, and additivity is for spaces, not for pairs. There are no theories on CW pairs. The equivalence is built from Mathlib's `Functor.opUnopEquiv`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. `ReducedHomologyTheory` on main has the same shape for pointed CW complexes. Searched `HomologyTheory` and `HomologyPretheory` on main, and "unreduced homology theory", "UnreducedHomologyTheory" and "homology theory CW pairs" in the open PRs; only #68840 defines theories on CW pairs.
- Q3 Hypotheses: checked — no change. The target is any category with zero morphisms, which exactness needs. The excision axiom keeps `A ∪ B = X`: for `X = *` and `A = B = ∅`, the map `Eₙ(∅, ∅) → Eₙ(X, ∅)` is `0 → Eₙ(*)`.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 20 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
