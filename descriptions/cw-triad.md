WAITING FOR: claude/cw-mapping-cylinder on main (uses `exists_isClosedEmbedding_of_hom`, `isoOfSubcomplex`, `mem_skeletonLT_iff_of_map_eq`, `exists_subcomplex_coe_eq_range_of_map_eq`), and the PR that carries `PointedCWHomotopyCat.ofSubcomplexHomOfLE`. Delete this line before opening. If #76349 is on main by then, derive `exists_subcomplex_coe_eq_range_inr` from it or drop it, and update Q2.
Title: feat: homotopy pushouts of pointed CW complexes as unions of subcomplexes

Roadmap: GeneralizedCohomology

Let a pointed CW complex `X` be the union of two subcomplexes `A` and `B` which contain the basepoint. This PR proves that `X` is a weak pushout of `A ← A ∩ B → B` in the pointed homotopy category, and that every span `T ← S → U` of pointed CW complexes is isomorphic to one of this form. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "3.1 Brown on arbitrary CW (G3.1)", where a functor takes homotopy pushouts to weak pullbacks. With these two results this condition can be tested on unions of subcomplexes, where cohomology theories satisfy it by Mayer–Vietoris.

- `CategoryTheory.IsPushout.cwComplexOfSubcomplex`: a CW complex `M` glued to a CW complex `N` along a cellular map from a subcomplex `A` of `M` is a CW complex. Its cells are those of `N` and those of `M` not in `A`, with lemmas for their characteristic maps and open cells.
- `exists_subcomplex_coe_eq_range_inr`, `exists_subcomplex_coe_eq_range_inl`: `N` is a subcomplex of the result, and so is the image of `M` if the image of `A` in `N` is a subcomplex.
- `TauCeti.PointedCWHomotopyCat.exists_desc_of_sup_eq_top`: the weak pushout property, by the homotopy extension property of `A ∩ B` in `A`.
- `TauCeti.PointedCWHomotopyCat.exists_subcomplexes_of_span`: every span is of this form. Here `X` is the double mapping cylinder.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no pushouts of its classical CW complexes. Searched its folder `Topology/CWComplex`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the CW structure is an application of `IsPushout.cwComplexOfMapsToSkeletonLT`, for `M` relative to `A`; the maps are glued with `ContinuousMap.glueClosedEmbeddings`. Searched the titles of open PRs for "homotopy pushout", "CWComplex pushout" and "subcomplex"; #76349 (ours) proves for the general cellular pushout that its base is a subcomplex.
- Q3 Hypotheses: changed — that `A` is glued by a closed embedding is no longer assumed for the image of `M` to be a subcomplex. Kept: `A ∪ B = X` in the weak pushout property: for `X` a disk with a vertex on its boundary circle, `A` this circle and `B` the vertex, the identity of the circle does not extend. That the image of `A` is a subcomplex of `N`, for `M` to be one: let `N` be the interval `[0, 1]` with a disk attached along the path from `0` to `1/2` and back, `A = M` the resulting sphere with the vertex `0` and one 2-cell, and `g` the inclusion. The image of `M` contains only half of the edge.
- Q4 Section variables: checked — no unused ones.
- Q5 Proofs of at most 50 lines: checked — the longest has 44 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
