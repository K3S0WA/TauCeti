WAITING FOR: claude/pair-mapping-cone, claude/cw-pair-quotient and #76512 (pair-connecting), all on main. Delete this line before opening.
Title: feat: the boundary map of a CW pair

Roadmap: GeneralizedCohomology

This PR shows that for a CW pair `(X, A)`, with `A` possibly empty, `X/A` is the mapping cone of `A₊ ⟶ X₊` in the pointed homotopy category, and defines the boundary map `X/A ⟶ Σ(A₊)`, natural in all maps of CW pairs. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.2 Reduced/unreduced comparison (G1.2)", API: "For a CW pair (X,A) there are natural isomorphisms `Eⁿ(X,A) ≅ Ẽⁿ(X/A)`, with X/∅ = X₊, and `Eⁿ(X) ≅ Ẽⁿ(X₊)`, compatible with the connecting maps; the same holds for homology." The boundary map gives the connecting maps on the reduced side.

- `CWPair.homotopyQuotient`: the functor `(X, A) ↦ X/A` to the pointed homotopy category of pointed CW complexes.
- `CWPair.isIso_quotient_map_coneToPointedQuotient`: the mapping cone of `A₊ ⟶ X₊` is `X/A`.
- `CWPair.boundary`: the boundary map as a natural transformation, characterized by `quotient_map_coneToPointedQuotient_comp_boundary_app_hom`.
- `CWPair.exists_iso_pairConnecting`: the sequence `A₊ ⟶ X₊ ⟶ X/A ⟶ Σ(A₊)` is isomorphic to that of a based CW pair, so results on subcomplexes containing the basepoint apply.
- `CWPair.exists_cwComplex_pointedQuotient`: `X₊` is a CW complex based at a `0`-cell, with the image of `A₊` a subcomplex.
- `PointedCWHomotopyCat.quotient`: the functor from based maps to pointed homotopy classes.

Not here: exact sequences of theories; these are in the next PRs.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no pointed homotopy category of CW complexes.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — for a subcomplex containing the basepoint the connecting morphism is `PointedCWHomotopyCat.pairConnecting`; the new map is compared with it, not a second construction of it: it covers the empty subcomplex and is natural in all maps of pairs, not only in cellular ones. Searched "cohomology theory", "homology theory", "reduced unreduced", "Puppe", "excision" and "mapping cone" in the titles of the open PRs, and "boundary", "homotopyQuotient" on main.
- Q3 Hypotheses: checked — the CW structure gives the homotopy extension property. For a pair without it the collapse is not a homotopy equivalence in general: for `X = [0,1]` and `A = {0} ∪ {1/n}` the space `X/A` is the Hawaiian earring, whose first singular homology group is uncountable, while that of the mapping cone is the reduced zeroth homology of `A`, which is countable.
- Q4 Section variables: checked — no unused variables.
- Q5 Proofs of at most 50 lines: checked — all are below 50 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
