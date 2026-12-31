WAITING FOR: claude/unreduced-homology and claude/unreduced-triple, both on main. Delete this line before opening.
Title: feat: the exact sequence of a triple in unreduced homology

Roadmap: GeneralizedCohomology

This PR proves the long exact sequence `⋯ → Eₙ₊₁(X, A) → Eₙ(A, B) → Eₙ(X, B) → Eₙ(X, A) → ⋯` of a CW triple `B ⊆ A ⊆ X` for an unreduced homology theory `E` with values in an abelian category. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.1 Theory categories (G1.1)": "Give the relative triple sequence and its commutative morphism diagrams", and in its API: "a map of theories commutes with the suspension isomorphisms and the connecting maps of pairs and triples". The cohomology form is on main in `Unreduced/Triple/Cohomology.lean`.

- `UnreducedHomologyTheory.tripleδ`: the connecting map `Eₙ₊₁(X, A) ⟶ Eₙ(A, B)`, natural in the triple. It is the connecting map of `(X, A)` followed by `Eₙ(A) ⟶ Eₙ(A, B)`, without a sign. `UnreducedHomologyTheory.Hom.tripleδ_comm`: maps of theories commute with it.
- `UnreducedHomologyTheory.exact_triple_total`, `exact_triple_inner` and `exact_triple_outer`: exactness at `Eₙ(X, B)`, `Eₙ(A, B)` and `Eₙ₊₁(X, A)`.
- `UnreducedHomologyTheory.isZero_obj_of_isIso_map`: `Eₙ(X, A) = 0` if the inclusion of `A` in `X` is an isomorphism. It is in `HomologyTheory.lean`, as its cohomology form is in `CohomologyTheory.lean`.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib has topological pairs but no triples of spaces. Mathlib#41318 has the sequence of a triple for the homology of simplicial sets.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the statements are deduced from the cohomology forms through `UnreducedHomologyTheory.op`, and `op_tripleδ_app` compares the connecting maps. `TopPair.HomologyPretheory.exact_triple_total` and its companions on main are for homology pretheories on all pairs of spaces and do not apply to functors on CW pairs. Searched `Triple` on main, and "CWTriple" and "unreduced homology theory" in the open PRs.
- Q3 Hypotheses: checked — `isZero_obj_of_isIso_map` needs that the inclusion is an isomorphism: `Eₙ(*, ∅)` need not vanish. Declined: `[Abelian C]` for exactness, as in the braid lemma; `[Preadditive C]` for the vanishing, as in cohomology.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 10 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
