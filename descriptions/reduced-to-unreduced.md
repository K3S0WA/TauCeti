WAITING FOR: claude/reduced-pair-sequence, claude/cw-pair-boundary, claude/quotient-excision and #68840, all on main. Delete this line before opening.
Title: feat: the unreduced cohomology theory of a reduced one

Roadmap: GeneralizedCohomology

This PR constructs, for a reduced cohomology theory `R` on pointed CW complexes, the unreduced theory `Eⁿ(X, A) = Rⁿ(X/A)` on CW pairs with `X/∅ = X₊`, and proves that this is a functor. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.2 Reduced/unreduced comparison (G1.2)": "Construct inverse functors between the reduced and relative axiomatic theories and their natural isomorphisms." This is one of the two functors.

- `ReducedCohomologyTheory.toUnreduced`: the unreduced theory, with all its axioms.
- `ReducedCohomologyTheory.unreducedδ`: its connecting map, the suspension isomorphism followed by the pullback along `CWPair.boundary`, with no sign.
- `ReducedCohomologyTheory.toUnreducedFunctor`: the functor.
- `CWPair.homotopyQuotientSigmaIsColimit`, `ReducedCohomologyTheory.isLimitOfIsColimit`: the quotient of a disjoint union of pairs is a coproduct in the pointed homotopy category, and a reduced theory sends every coproduct to a product.
- `CWPair.isIso_quotient_map_excision`: `A/(A ∩ B) ≅ X/B` for subcomplexes with `A ∪ B = X`.

Not here: the functor in the other direction, the equivalence, homology, and products. Only the first is needed next.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no reduced theories.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — exactness is `exact_pairSequence` for the based pair of `CWPair.exists_iso_pairConnecting`; additivity uses the adjunction `CWPair.quotientAdjunction` and the coproduct in the pointed homotopy category which are there already. Searched "cohomology theory", "homology theory", "reduced unreduced", "Puppe", "excision" and "mapping cone" in the titles of the open PRs, and "toUnreduced" on main.
- Q3 Hypotheses: checked — the category only has zero morphisms. In excision `A ∪ B = X` is needed: for `A = B = ∅` and `X` a point, `A/(A ∩ B)` is a point and `X/B` has two points.
- Q4 Section variables: checked — the theory and the degree, used by all.
- Q5 Proofs of at most 50 lines: checked — all are below 50 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
