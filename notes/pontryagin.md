# Pontryagin classes and integral Stiefel–Whitney classes: state on 30 December 2026

Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, "3.3 Pontryagin classes and integral Bockstein classes", for real vector bundles with fibre inner products over a compact base, with Tau Ceti's own Chern and Stiefel–Whitney classes.
All branches are based on Tau Ceti commit 454fb9bf9e. "Proved" means that Lean accepts it, without `sorry` and with the three standard axioms.

## Proved

| Branch | Commit | Content |
|---|---|---|
| `claude/ring-bockstein` | e33914814a | the Bockstein homomorphism `β : Hⁿ(X; k) → Hⁿ⁺¹(X; R)`, natural, kernel, image |
| `claude/integral-stiefel-whitney` | 31f0902812 | `Wₖ₊₁ = β(wₖ)`: obstruction to integral lifts, `2W = 0`, `W₁ = 0`, vanishing above rank + 1, natural, stable, zero for complex bundles |
| `claude/ring-bockstein-cup` | 619572ff9e | the reduction of `β` is a graded derivation, and the cup square in degree one mod 2 |
| `claude/integral-stiefel-whitney-reduction` | 783a6ef343 | `Wⱼ₊₁ ≡ w₁ wⱼ + (j + 1) wⱼ₊₁` mod 2 |
| `claude/complexification-metric` | 5d7102531b | Hermitian metric on `ℂ ⊗ E`; real bundle `≅ E ⊕ E`; `ℂ ⊗ (E₁ ⊕ E₂) ≅ (ℂ ⊗ E₁) ⊕ (ℂ ⊗ E₂)` |
| `claude/pontryagin-classes` | 174c2f5054 | `pᵢ = (-1)ⁱ c₂ᵢ(ℂ ⊗ E)`: natural, vanishing, exact sum formula with correction term, stable |
| `claude/pontryagin-mod-two` | cbd03d3149 | `cⱼ(ℂ ⊗ E) ≡ wⱼ²`, `pᵢ ≡ w₂ᵢ²` mod 2 |
| `claude/complexification-euler-class` | 63dd44ed11 | `e(ℂ ⊗ E) = (-1)^(n choose 2) e(E)²` |
| `claude/pontryagin-euler-class` | 4f8fbe88d3 | `pᵣ = e²` for oriented `E` of rank `2r > 0` |

Arrows between the branches: `ring-bockstein` → `integral-stiefel-whitney`, `ring-bockstein-cup`; both → `integral-stiefel-whitney-reduction`. `complexification-metric` → `pontryagin-classes` → `pontryagin-mod-two`; `pontryagin-classes` and `complexification-euler-class` → `pontryagin-euler-class`.
`pontryagin-euler-class` and `integral-stiefel-whitney-reduction` carry a copy of the commit of their second prerequisite.

## Open, with the next step

1. `2 c₂ᵢ₊₁(ℂ ⊗ E) = 0`, and with it `2 (p(E₁ ⊕ E₂) - p(E₁) p(E₂)) = 0` and multiplicativity of `p` with coefficients in `ℤ[1/2]` and `ℚ`. The map `z ⊗ v ↦ z̄ ⊗ v` is an isomorphism from `ℂ ⊗ E` to its conjugate bundle; `cᵢ(Ē) = (-1)ⁱ cᵢ(E)` is `chernClass_conjugateBundle` in open PR #73883. So `c₂ᵢ₊₁(ℂ ⊗ E) = -c₂ᵢ₊₁(ℂ ⊗ E)`. The correction term of `TauCeti.of_pontryaginClass_hermitianSum` is a sum of products of such classes. To do once #73883 is on main.
2. `c₁(ℂ ⊗ E) = β(w₁(E)) = W₂(E)`. For real line bundles given by a sign character, open PR #73385 has a Bockstein formula for `c₁`. For general `E`: `c₁(ℂ ⊗ E)` is `c₁` of the complexified determinant line bundle and `w₁(E) = w₁(det E)`, so the case of line bundles suffices. The splitting principle does not reduce this to line bundles directly, since pullback to the flag bundle is injective only mod 2.
   For the universal real line bundle on `ℝPⁿ`, both classes are 2-torsion in `H²` and reduce to `w₁²` mod 2: for `c₁` by `TauCeti.of_singularCohomologyRingCoefficientMap_chernClass_complexification`, for `β(w₁)` by `TopCat.singularCohomologyRingCoefficientMap_singularCohomologyRingBockstein_one`. Reduction mod 2 is injective on `H²(ℝPⁿ; ℤ)` for `n ≥ 2`.
3. `p(E_ℝ) = ∏ (1 + xⱼ²)` for a complex bundle `E` with Chern roots `xⱼ`: `ℂ ⊗ E_ℝ ≅ E ⊕ Ē`. The total Chern class of `ℂ ⊗ E_ℝ` as a product, and `p₁ = c₁² - 2c₂`, are in open PR #73883; after it lands the general formula is the product of `c(E)` and `c(Ē)` with signs. Its `firstPontryaginClassRealification` should then become the case `i = 1` of `TauCeti.pontryaginClass`, which needs that Chern classes do not depend on the metric (on main).
4. The composite of `β` and reduction mod 2 as `Sq¹` on cohomology classes: Tau Ceti has no Steenrod squares here to compare with.
5. Bundles over bases that are not compact: the Chern and Stiefel–Whitney classes on main are defined for compact bases.

## Exists in formal-math-library/quantum-topology

- `Canon/AlgebraicTopology/CharacteristicClass/Pontryagin.lean`: the definition of Pontryagin classes from an abstract system of Chern classes; no theorems about them.
- `Canon/FurtherNotions/PontryaginClass.lean`, with files on existence, invariance and vanishing next to it: `p₁` only, its existence and uniqueness, homeomorphism invariance, and vanishing in rank 3.
- `Canon/Lemmas/AlgebraicTopology/SteenrodSquareBockstein.lean`: `Sq¹` as the Bockstein homomorphism of `ℤ/2 → ℤ/4 → ℤ/2`, and `Sq¹ Sq¹ = 0`.
- `Canon/Lemmas/AlgebraicTopology/BocksteinReduction.lean`: the Bockstein homomorphism on cochains.

Not found there: naturality, sum formula, reduction mod 2 or `pᵣ = e²` for Pontryagin classes in general, and integral Stiefel–Whitney classes.
