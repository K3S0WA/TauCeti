WAITING FOR: #76494 (mayer-vietoris-ladder), #68840 and claude/unreduced-triple, all on main. Delete this line before opening.
Title: feat: the Mayer–Vietoris sequence in unreduced cohomology

Roadmap: GeneralizedCohomology

For a Hausdorff CW complex `X` which is the union of two subcomplexes `A` and `B`, this PR proves that `Eⁿ(X) → Eⁿ(A) ⊞ Eⁿ(B) → Eⁿ(A ∩ B) → Eⁿ⁺¹(X) → Eⁿ⁺¹(A) ⊞ Eⁿ⁺¹(B)` is exact for every unreduced cohomology theory with values in an abelian category. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.3 Cofibers and open covers (G1.3)": "derive Mayer–Vietoris with the ordered-cover map `(restriction,−restriction)`", "prove the ordered-cover swap rule". This is the version for two subcomplexes, from which the one for open covers of the extended theory can be obtained.

- `UnreducedCohomologyTheory.exact_mayerVietoris`: exactness at the three middle terms, with second map `(a, b) ↦ a| - b|`.
- `UnreducedCohomologyTheory.mayerVietorisδ`: the connecting map `Eⁿ(A ∩ B) ⟶ Eⁿ⁺¹(A, A ∩ B) ≅ Eⁿ⁺¹(X, B) ⟶ Eⁿ⁺¹(X)`, with no sign.
- `UnreducedCohomologyTheory.mayerVietorisδ_swap`: exchanging `A` and `B` changes its sign.
- `mayerVietorisδ_naturality`, `Hom.mayerVietorisδ_comm`: naturality in `(X; A, B)` and in the theory.
- `CategoryTheory.Abelian.exact_mk₄_of_ladder`: the Barratt–Whitehead sequence of a ladder of exact sequences. `CategoryTheory.Abelian.hexagon`: the hexagon lemma, used for the swap rule.

Not here: open covers, the comparison of the connecting map with a homotopy pushout, the product formulas for it, and homology, which is the next PR.

Quality pass:
- Q1 Mathlib duplicates: checked — searched Mathlib for "hexagon" and "Barratt" in homological and abelian category theory; there is no hexagon lemma of this kind. Mathlib has Mayer–Vietoris sequences for sheaf cohomology only.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the middle term of the ladder is `CommSq.exact_shortComplex'_of_epi_of_mono`; the other two are new. main has Mayer–Vietoris sequences for singular homology and cohomology (`TopCat.mayerVietorisδ`, for open covers, made from short exact sequences of chains), for sheaves and for K-theory; for a theory given by axioms on CW pairs there are no chains and no such sequence. `Algebra/Exact/Ladder.lean` has the middle term of a ladder of additive groups whose comparison isomorphisms are identities. Searched "Mayer–Vietoris" and "hexagon" in the titles of the open PRs, and `mayerVietoris` on main; the only related open PR is #76494, the prerequisite.
- Q3 Hypotheses: checked — `X = A ∪ B` is needed for excision, by which the connecting map is defined. In the ladder `x` only has to be an epimorphism; `x'` has to be an isomorphism for the connecting map to be defined. The category is abelian for the diagram chases; I have no counterexample for a weaker assumption.
- Q4 Section variables: checked — `A ∪ B = X` enters only after the two restriction maps, which do not need it.
- Q5 Proofs of at most 50 lines: checked — the longest, the swap rule, has under 50 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
