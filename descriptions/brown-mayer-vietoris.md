WAITING FOR: claude/pair-connecting (`pairConnecting`), claude/cw-mapping-cylinder (`exists_subcomplex_of_hom`), claude/brown-connected-cw (`PointedCWHomotopyCat.ofSubcomplexHomOfLE`) and claude/mayer-vietoris-ladder, all on main. If #75772 is on main by then, derive the private lemmas of `PairConnecting.lean` from its exactness of the Puppe sequence, and update Q2. Delete this line before opening.
Title: feat: the Mayer–Vietoris property of reduced cohomology theories

Roadmap: GeneralizedCohomology

Let a pointed CW complex `X` be the union of subcomplexes `A` and `B` which contain the basepoint. This PR proves that `Eⁿ(X) → Eⁿ(A) ⊞ Eⁿ(B) → Eⁿ(A ∩ B)` is exact for every reduced cohomology theory `E` with values in an abelian category. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "3.1 Brown on arbitrary CW (G3.1)", claim TauCetiRoadmap#10420. Brown's theorem needs that the theory takes homotopy pushouts to weak pullbacks; for unions of subcomplexes that is this statement.

- `ReducedCohomologyTheory.exact_shortComplex'_of_sup_eq_top`: the exact sequence above. `exists_map_eq_of_sup_eq_top` is its form for abelian groups: classes on `A` and `B` which agree on `A ∩ B` come from a class on `X`.
- `ReducedCohomologyTheory.exact_shortComplex'_of_bijOn`: the same for a closed map of CW pairs `(Y, K) → (X, B)` which is a bijection from `Y \ K` to `X \ B`.
- `ReducedCohomologyTheory.exact_map_pairConnecting` and `exact_suspensionIso_hom_app_comp_map_pairConnecting`: the exact sequence of a CW pair continues to the left, by the connecting morphism `X/A ⟶ ΣA`.
- `PointedCWHomotopyCat.homMk_comp_pairConnecting`: the connecting morphism is natural. Two further lemmas in the file say that `X/A ⟶ ΣA ⟶ ΣX` is constant and that a morphism on `ΣA` whose composite with `X/A ⟶ ΣA` is constant factors through `ΣX`.
- `TopPair.isHomeomorph_ordinaryPairQuotientMap`: a closed map of pairs which is bijective off the subspaces induces a homeomorphism of the quotients. `BasedTopologicalSpace.pairQuotientMap` is the based form of the induced map.
- `exists_subcomplex_univ_coe_eq_preimage_val`: a subcomplex of a CW complex `C` is a subcomplex of `C` as a space with its own CW structure.
- `BasedTopologicalSpace.isPointedCW_ofSubset`: its proof is now two lemmas, since the statement on the basepoint is needed separately.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib's Mayer–Vietoris sequences are for sheaf cohomology, and its excision axiom for homology theories of pairs is not about quotients. Searched `MayerVietoris` and `excision`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the Mayer–Vietoris statements on main are for concrete theories, such as de Rham cohomology. #75772 proves the Puppe sequence for a based map, with exactness at `ΣX`. The three private lemmas in `PairConnecting.lean` prove what is needed here for the cone of a map. Searched `ordinaryPairQuotientMap` and `MayerVietoris` on main; "Mayer-Vietoris", "reduced cohomology theory", "ordinaryPairQuotientMap" and "cofiber" in the open PRs.
- Q3 Hypotheses: checked — `A ∪ B = X`: for `X` a disk, `A` its boundary circle and `B` a vertex on it, `H̃¹(X) = 0` but `H̃¹(A) = ℤ`. In the version for maps of pairs, with `K` and `B` single vertices, ordinary cohomology gives a sequence which is not exact in these cases. Not surjective off `B`: the boundary circle in the disk, in degree 1. Not injective: `S¹ ∨ S¹ → S¹`, the identity on both circles, in degree 1. Not closed: `Y` is the point `K` and a disjoint line, which maps bijectively to `S¹ \ B`, in degree 0. For the homeomorphism of quotients also `B` closed: let `X` be the point `0` of `Y = [0, 1]`, with `A` empty and `B = (0, 1]`. Declined: `[Abelian C]` for the exactness of the pair at `Eⁿ(A)` and `Eⁿ(ΣA)`, where exactness is tested on elements up to refinement.
- Q4 Section variables: changed — the lemma which compares `A ∩ B` in `A` and in `X` is stated before the CW structure is introduced.
- Q5 Proofs of at most 50 lines: checked — the longest has 37 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
