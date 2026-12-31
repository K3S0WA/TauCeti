WAITING FOR: claude/unreduced-cohomology (#68840) and claude/exact-braid, both on main. Delete this line before opening.
Title: feat: the exact sequence of a triple in unreduced cohomology

Roadmap: GeneralizedCohomology

This PR proves the long exact sequence `⋯ → Eⁿ(X, A) → Eⁿ(X, B) → Eⁿ(A, B) → Eⁿ⁺¹(X, A) → ⋯` of a CW triple `B ⊆ A ⊆ X` for an unreduced cohomology theory `E` with values in an abelian category. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.1 Theory categories (G1.1)": "Give the relative triple sequence and its commutative morphism diagrams", and in its API: "a map of theories commutes with the suspension isomorphisms and the connecting maps of pairs and triples". It continues #68840.

- `TauCeti.CWTriple`: the category of triples of spaces for which `(A, B)`, `(X, B)` and `(X, A)` are CW pairs. The three CW structures need not be related. `CWTriple.ofSubcomplex` is the triple of two nested subcomplexes.
- `CWTriple.innerPair`, `totalPair` and `outerPair`: the three pairs as functors, with the maps `(A, B) ⟶ (X, B) ⟶ (X, A)` and `(A, ∅) ⟶ (A, B)` as natural transformations.
- `UnreducedCohomologyTheory.tripleδ`: the connecting map `Eⁿ(A, B) ⟶ Eⁿ⁺¹(X, A)`, natural in the triple. It is `Eⁿ(A, B) ⟶ Eⁿ(A)` followed by the connecting map of `(X, A)`, without a sign. `UnreducedCohomologyTheory.Hom.tripleδ_comm`: maps of theories commute with it.
- `UnreducedCohomologyTheory.exact_triple_total`, `exact_triple_inner` and `exact_triple_outer`: exactness at `Eⁿ(X, B)`, `Eⁿ(A, B)` and `Eⁿ⁺¹(X, A)`.
- `UnreducedCohomologyTheory.isZero_obj_of_isIso_map`: `Eⁿ(X, A) = 0` if the inclusion of `A` in `X` is an isomorphism. It is in `CohomologyTheory.lean`, and `TopPair.isCWPair_diag`, that `(X, X)` is a CW pair, is in `CWPair.lean`.

Not here: the sequence of a triple in homology.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib has topological pairs but no triples of spaces. Mathlib#41318 has the sequence of a triple for the homology of simplicial sets.
- Q2 Tau Ceti duplicates, on main and in open PRs: changed — exactness comes from the braid lemma, which also gives `TopPair.HomologyPretheory.exact_triple_total` and its companions on main. Those are for homology pretheories on all pairs of spaces and do not apply to functors on CW pairs. The triples are those of `TauCeti.TopTriple`. Searched `Triple` on main, and "CWTriple" and "triple exact sequence cohomology" in the open PRs. #67564 has the connecting maps of triples for singular cochains with local coefficients.
- Q3 Hypotheses: checked — `[Preadditive C]` in `isZero_obj_of_isIso_map` and in the vanishing of `Eⁿ(X, A) → Eⁿ(X, B) → Eⁿ(A, B)` is what Mathlib's `ShortComplex.Exact.isZero_X₂` uses. `isZero_obj_of_isIso_map` needs that the inclusion is an isomorphism: `Eⁿ(*, ∅)` need not vanish. That `(X, B)` is a CW pair is needed to state the sequence. Declined: `[Abelian C]` for exactness, as in the braid lemma.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 25 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
