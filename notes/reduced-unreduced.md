# Reduced and unreduced (co)homology theories: state on 31 December 2026

GeneralizedCohomology roadmap, 1.2 (G1.2), claim #8537, and part of 1.3 (G1.3). All branches are local and have one commit each. Their base is a local merge of unmerged branches (`pre-local-base`, for the last two `pre-local-base-mv`), which is not to be pushed; each branch is to be moved to main once what it needs is there. `quotient-excision` is based on main (454fb9bf9e) and waits for nothing.

| Branch (`claude/…`) | Commit | Needs | Proves |
|---|---|---|---|
| quotient-excision | 9b16cd8aba | – | X/A → Y/B is a homeomorphism for a closed embedding with X ∪ B = Y, X ∩ B = A |
| reduced-pair-sequence | 16a46835de | #76512, #76296, #76349, reduced-mapping-cone-cw, #68840 | long exact sequence of a based CW pair in a reduced theory, cohomology and homology |
| pair-mapping-cone | ec54a9f4f6 | #76680, #76512 | the mapping cone of A₊ → X₊ and its natural map to X/A, for all pairs |
| cw-pair-boundary | 1a9a99d651 | pair-mapping-cone, cw-pair-quotient | the natural boundary map X/A → Σ(A₊) of a CW pair |
| reduced-to-unreduced | a1a266eac5 | reduced-pair-sequence, cw-pair-boundary, quotient-excision | the functor R ↦ ((X, A) ↦ Rⁿ(X/A)) |
| cone-cw-pair | f8845a7538 | cw-pair-boundary | the pair (CX, X) and its boundary map; every CW pair maps to (C(A₊), A₊) |
| unreduced-to-reduced | c135e726cb | reduced-to-unreduced, cone-cw-pair, unreduced-triple, cw-pair-quotient-iso | the functor E ↦ (X ↦ Eⁿ(X, *)) |
| reduced-unreduced-equivalence | 7cf54dc01a | unreduced-to-reduced | the two functors are inverse equivalences, for theories with values in an abelian category |
| reduced-unreduced-homology | d5b0a08892 | reduced-unreduced-equivalence, unreduced-homology | the same for homology |
| unreduced-mayer-vietoris | 2bc4442be1 | #76494, #68840, unreduced-triple | Mayer–Vietoris for X = A ∪ B in cohomology; naturality; swap rule |
| unreduced-homology-mayer-vietoris | 7c61a15b70 | unreduced-mayer-vietoris, unreduced-homology | the same in homology |

## Conventions

- Suspension isomorphism of the reduced theory of E: Eⁿ(X, *) → Eⁿ⁺¹(CX, X) ≅ Eⁿ⁺¹(ΣX, *), with the collapse (t, x) ↦ [x, 1 − t] and no sign. The base of the cone is at 1 in the coordinate of ΣX. With (t, x) ↦ [x, t] the comparison would need a sign.
- Connecting map of the unreduced theory of R: Rⁿ(A₊) ≅ Rⁿ⁺¹(Σ(A₊)) → Rⁿ⁺¹(X/A), pulled back along the boundary map, no sign.
- Mayer–Vietoris in cohomology: (a, b) ↦ a| − b|, and Eⁿ(A ∩ B) → Eⁿ⁺¹(A, A ∩ B) ≅ Eⁿ⁺¹(X, B) → Eⁿ⁺¹(X). In homology: c ↦ (c, −c) and (a, b) ↦ a + b.

## Remarks

- When #76512 is moved to a main that contains #68840, the import `PointedHomotopyCat.CWComplex` in `PairConnecting.lean` becomes `PointedHomotopyCat.CW.Complex`.
- The reduced theory is called R in docstrings: the lint of the repository refuses the character Ẽ.

## Existing elsewhere

The library formal-math-library/quantum-topology has a Mayer–Vietoris boundary map for theories on all pairs of spaces and covers with closure U ⊆ interior B (`Canon/AlgebraicGeometry/Spectral/ZariskiSpectrum/Boundary.lean`, `Canon/Lemmas/ComplementaryLemmas/SphereClass/MayerVietoris.lean`), and structures of reduced and Eilenberg–Steenrod theories (`Canon/AlgebraicTopology/HomologyTheory/`). A search of its declarations by keyword found no comparison of reduced and unreduced theories and no sequence for two CW subcomplexes. No file of it was used.

## Open

- G1.2: the equivalence for multiplicative theories, through X₊ ∧ Y₊ ≅ (X × Y)₊.
- G1.3: open covers, for the extension of a theory by CW replacement; comparison of the Mayer–Vietoris connecting map with the homotopy pushout; the product formulas for it; the Puppe sequence of an arbitrary pointed map in a reduced theory.
- Values on spheres and on (Dʳ, Sʳ⁻¹) for unreduced theories: with the equivalence they follow from the suspension isomorphism.
