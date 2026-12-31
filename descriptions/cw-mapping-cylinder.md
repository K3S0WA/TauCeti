<!-- DO NOT OPEN THIS PULL REQUEST AS IT STANDS (review of 30 December 2026).
1. The CW structure on the mapping cylinder is already in the open #67561 (fNeugebauer, 23 December), in a file with the same path.
   After #67561 lands: drop our MappingCylinder.lean, and base PointedHomotopyCat/CWMappingCylinder.lean on that structure.
2. The branch contains the commits of cw-range-subcomplex and based-cellular-approximation. These must be on main first (no stacking).
Remove this comment before opening. -->
Title: feat: the mapping cylinder of a cellular map is a CW complex

Roadmap: GeneralizedCohomology

The mapping cylinder of a cellular map `f : X → Y` is a CW complex, with `X` and `Y` as subcomplexes. So in the pointed homotopy category every map of pointed CW complexes is, up to isomorphism, the inclusion of a subcomplex. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "3.1 Brown on arbitrary CW (G3.1)". There a functor is assumed to take homotopy pushouts to weak pullbacks; to compare this with excision for subcomplexes, a homotopy pushout is written as a union of two mapping cylinders along their common source.

- `TauCeti.MappingCylinder.cwComplex`: the CW structure, with its cells (`cellEquiv`), their characteristic maps and open cells. The cells are those of `Y`, those of `X`, and the products of the cells of `X` with the open interval.
- `exists_subcomplex_coe_eq_range_incl`, `exists_subcomplex_coe_eq_range_mkBase`, `incl_mem_skeletonLT_iff`, `mkBase_mem_skeletonLT_iff`: `X` and `Y` are subcomplexes, and their skeleta are the traces of those of the mapping cylinder.
- `TauCeti.relCWComplexCylinderOne`: for a relative CW complex `(C, D)`, the cylinder `C × I` as a CW complex relative to `C × {1} ∪ D × I`. The mapping cylinder is glued from it.
- `TauCeti.PointedCWHomotopyCat.exists_subcomplex_of_hom`: every morphism is isomorphic to the inclusion of a subcomplex. `exists_isClosedEmbedding_of_hom` is a version which keeps the given cells of the source.

The mapping cylinder of a map of Hausdorff spaces is shown to be Hausdorff.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no mapping cylinder of topological spaces, no cylinder for its classical CW complexes and no cellular approximation. Searched it for `MappingCylinder` and its folder `Topology/CWComplex` for lemmas on `skeletonLT` of images and of relative structures.
- Q2 Tau Ceti duplicates, on main and in open PRs: declined — #67561, open since 23 December, already contains the CW structure on the mapping cylinder of a cellular map, with the list of its cells and their characteristic maps, in a file with the same path as here, `Topology/CWComplex/Classical/MappingCylinder.lean`. Main has the CW structure on the cylinder relative to both ends only, which is used here. Searched the titles and descriptions of open PRs for "mapping cylinder", `MappingCylinder`, `relCWComplexCylinder`, "cellular approximation" and `PointedCWHomotopyCat`.
- Q3 Hypotheses: checked — `X` and `Y` are Hausdorff in the mapping cylinder because they embed in it; `f` cellular is needed to state the CW structure; in `isoOfSubcomplex` the map must be an embedding with range the subcomplex, since otherwise the constant map from a point to a circle would do.
- Q4 Section variables: checked — no unused ones.
- Q5 Proofs of at most 50 lines: checked — all are under 45 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
