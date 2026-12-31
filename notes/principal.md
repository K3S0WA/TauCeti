# Numerable principal bundles and Milnor's classifying space: state, 30 December 2026

Roadmap targets: CharacteristicClasses §1.1b (C1.1b) and TopologicalKTheory T6.4.
Conventions: `G` is an arbitrary topological group unless said otherwise, `EG` is Milnor's join with the
coordinate topology (`MilnorTotalSpace G`), `BG = MilnorClassifyingSpace G`, principal bundles are the
`PrincipalBundle G P` of Tau Ceti, with right action of `Gᵐᵒᵖ`.

## Proved (no `sorry`, no axioms beyond the standard three)

| branch (`claude/…`) | needs | content |
|---|---|---|
| `principal-homotopy-invariance` | main | `IsNumerable`; numerable bundles pull back, are preserved by equivalence and fibre products, exist over normal paracompact bases; associated bundles of numerable principal bundles are Hurewicz fibrations; equivalences extend over `X × [0,1]`; pullbacks along homotopic maps are equivalent; over a contractible base every numerable bundle is trivial |
| `milnor-classifying-map` | main | every numerable principal bundle has an equivariant map to `EG`, and is the pullback of `EG` along the map it covers; Milnor's bundle is numerable |
| `contractible-fibre` | main | Dold: a map with a numerable trivializing cover and contractible fibre is a homotopy equivalence; lifts exist, extend from NDR subspaces, and are unique up to homotopy over the base |
| `equivariant-extension-cw` | main | lifting over relative CW complexes cell by cell; equivariant maps from a principal bundle over a relative CW complex to a right `G`-space all of whose maps from spheres are null-homotopic extend |
| `universal-cw-recognition` | `equivariant-extension-cw` | for a nonempty right `G`-space `Z`: path connected with trivial homotopy groups ⇔ the relative CW equivariant extension property |
| `numerable-principal-classes` | the first two | isomorphism classes of numerable principal bundles, pullback and extension of the structure group on classes, the map from `[X, BG]` to classes, its surjectivity and naturality |
| `principal-classification` | the previous one and #76292 | `[X, BG]` is in bijection with isomorphism classes, natural in `X` and in continuous homomorphisms of `G` |
| `milnor-classifying-prod` | `principal-classification` | `B(G × H) ≃ₕ BG × BH`, induced by the projections |
| `universal-principal-bundles` | `principal-classification`, `contractible-fibre`, `equivariant-extension-cw` | a numerable principal bundle with contractible total space is universal; its base is homotopy equivalent to `BG` by a map that pulls back `EG` to it |
| `principal-bundles-cw` | `principal-classification`, `equivariant-extension-cw` | every principal bundle over a CW complex is numerable, and is classified by exactly one homotopy class of maps to `BG` |

Heads:
- `principal-homotopy-invariance` f1e416be9e
- `milnor-classifying-map` 65e0182672
- `contractible-fibre` 8a802f19bc
- `equivariant-extension-cw` b5e424d144
- `universal-cw-recognition` 74073c97c9
- `numerable-principal-classes` 9c01849fe7
- `principal-classification` c6b939ef29
- `milnor-classifying-prod` 1732b82503
- `universal-principal-bundles` 6d25b7fa1a
- `principal-bundles-cw` 0353399fab

Order of merging: `principal-homotopy-invariance`, `milnor-classifying-map`, `contractible-fibre`,
`equivariant-extension-cw` in any order; then `universal-cw-recognition`, `numerable-principal-classes`;
after #76292 `principal-classification`; then the other three. A waiting branch contains the branches it
needs as merges and must be rebased to its own commit once they are on main.

## Open, with ideas

1. **`G/H → BH → BG`.** Let `H` be a subgroup of `G` such that `G → G/H` is a numerable principal
   `H`-bundle. Then `EG → EG/H` is a principal `H`-bundle: over a chart `U` of `EG → BG` the quotient is
   `U × G/H`, and the pullback of `G → G/H` trivializes it there. Numerability: over `EG/H → BG` multiply
   the pulled-back numeration of `EG → BG` with the numeration of `G → G/H` read in each chart. The
   products are locally finite because the first factor is. The total space `EG` is contractible, so
   `IsNumerable.exists_homotopyEquiv_milnorClassifyingSpace` for the group `H` gives `EG/H ≃ₕ BH`.
   `EG/H` is the associated bundle `EG ×_G (G/H)`, so `IsNumerable.isHurewiczFibration_associatedBundle`
   gives the fibration over `BG` with fibre `G/H`.
2. **Comparison with other models.** To identify the base of a principal bundle with `BG` it now
   suffices that the bundle is numerable (automatic over a normal paracompact base) and its total space
   contractible. Candidates: infinite Stiefel manifolds over infinite Grassmannians, and for discrete `G`
   the simplicial model. If only the vanishing of the homotopy groups is known and the base is a CW
   complex, use `principal-bundles-cw` and `universal-cw-recognition`: extend the equivariant maps over the
   relative CW complex `(X × [0,1], X × {0,1})` to obtain uniqueness of classifying maps. This needs the
   product CW structure on `X × [0,1]`.
3. **The converse for universal bundles.** If every numerable principal bundle has an equivariant map to
   `P`, unique up to equivariant homotopy, then the total space of `P` is contractible: `EG` and `P` have
   equivariant maps in both directions, the composites are equivariantly homotopic to the identities, so
   the total spaces are homotopy equivalent and `EG` is contractible. The proof of
   `IsNumerable.exists_homotopyEquiv_of_contractibleSpace` has all the parts.
4. **Dold's theorem for fibrewise maps.** A map over `B` between two maps with numerable trivializing
   covers which is a homotopy equivalence on fibres is a fibre homotopy equivalence. The case of a map to
   the identity of `B` is `exists_homotopyEquiv_of_contractible_fiber`. The general case follows by the
   same induction applied to the space of fibrewise homotopy inverses, or by applying the case of
   "shrinkable" maps to the mapping path fibration of the given map; the second route needs shrinkability
   in place of trivializations, that is `exists_lift_nat` for maps with fibrewise contractions over the
   sets of a numerable cover.
5. **Hypotheses.** `IsTopologicalGroup G` is used in the classification. The lemmas on equivariant maps
   need only that inversion is continuous. Whether the classification needs continuity of multiplication
   beyond what a principal bundle provides has not been examined.
