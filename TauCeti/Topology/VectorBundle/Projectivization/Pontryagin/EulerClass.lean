/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.Topology.VectorBundle.Projectivization.Pontryagin.Basic
import TauCeti.Topology.VectorBundle.Orientation.Complex.Complexification
import TauCeti.Topology.VectorBundle.Projectivization.Chern.EulerClass

/-!
# The top Pontryagin class is the square of the Euler class

Let `E → B` be an oriented real vector bundle of rank `2r > 0` with fibre inner products over a
compact base. Then

`pᵣ(E) = e(E)² ∈ H⁴ʳ(B; ℤ)`

(`TauCeti.pontryaginClass_eq_singularCup_eulerClass`). The top Chern class `c₂ᵣ(ℂ ⊗ E)` is the Euler
class of `ℂ ⊗ E` with its canonical orientation, and this is `(-1) ^ (2r choose 2) e(E)²`
(`TauCeti.complexEulerClass_complexification_eq_neg_one_pow_smul_singularCup`). The sign is `(-1)ʳ`,
the sign in the definition `pᵣ(E) = (-1)ʳ c₂ᵣ(ℂ ⊗ E)`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §15 (Pontryagin classes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module
open scoped TensorProduct

namespace TauCeti

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

attribute [local instance] TensorProduct.complexInnerProductSpace

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]

/-- **The top Pontryagin class is the square of the Euler class.** For a real vector bundle `E` of
rank `m + 1 = 2r` with orientation `o` and fibre inner products over a compact base,
`pᵣ(E) = e(E) ⌣ e(E)`. -/
theorem pontryaginClass_eq_singularCup_eulerClass {m r : ℕ}
    (o : VectorBundleOrientation F E (Fin (m + 1))) (hm : finrank ℝ F = m + 1)
    (hr : m + 1 = 2 * r) :
    pontryaginClass F E r =
      (TopCat.of B).singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom
        (m + 1) (m + 1) (2 * (2 * r)) (by omega)
        ((TopCat.of B).uliftIntegralCohomologyEquiv (m + 1) (o.eulerClass hm))
        ((TopCat.of B).uliftIntegralCohomologyEquiv (m + 1) (o.eulerClass hm)) := by
  have hF : finrank ℂ (Complexification F) = m + 1 := by rw [Complexification.finrank_complex, hm]
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))) = finrank ℂ (Complexification F)) :=
    ⟨by rw [finrank_euclideanSpace_fin, hF]⟩
  -- The two signs are equal.
  have hs : (-1 : ℤ) ^ r * (-1) ^ (m + 1).choose 2 = 1 := by
    have hc : (m + 1).choose 2 = r * (2 * r - 1) := by
      rw [hr, Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    rw [hc, ← pow_add, show r + r * (2 * r - 1) = 2 * (r * r) by
      rcases r with _ | r
      · rfl
      · rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]; ring, pow_mul, neg_one_sq, one_pow]
  have h (k : ℕ) (hk : m + 1 = k) : chernClass (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x)
      (EuclideanSpace ℂ (Fin (m + 1))) k = (-1 : ℤ) ^ (m + 1).choose 2 •
        (TopCat.of B).singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom (m + 1) (m + 1) (2 * k) (by omega)
          ((TopCat.of B).uliftIntegralCohomologyEquiv (m + 1) (o.eulerClass hm))
          ((TopCat.of B).uliftIntegralCohomologyEquiv (m + 1) (o.eulerClass hm)) := by
    subst hk
    rw [chernClass_eq_uliftIntegralCohomologyEquiv_complexEulerClass hF]
    refine (congrArg _ (complexEulerClass_complexification_eq_neg_one_pow_smul_singularCup
      o hm hF)).trans ((map_zsmul _ _ _).trans (congrArg _ ?_))
    exact TopCat.uliftIntegralCohomologyEquiv_singularCup _ _ _ _ _ _ _
  rw [pontryaginClass_eq_neg_one_pow_smul_chernClass (EuclideanSpace ℂ (Fin (m + 1))), h _ hr,
    smul_smul, hs, one_smul]

end TauCeti
