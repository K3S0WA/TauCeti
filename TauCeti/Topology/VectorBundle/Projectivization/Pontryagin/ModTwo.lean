/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange.Cup
public import TauCeti.Topology.VectorBundle.Projectivization.Pontryagin.Basic
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney.Total
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.CharP.Two
import TauCeti.Topology.VectorBundle.Projectivization.Realification.StiefelWhitney

/-!
# Pontryagin classes mod 2

Let `E → B` be a real vector bundle with fibre inner products over a compact Hausdorff base. The
reductions mod `2` of the Chern classes of its complexification, and of its Pontryagin classes, are
squares of Stiefel–Whitney classes:

`cⱼ(ℂ ⊗ E) ≡ wⱼ(E)²` and `pᵢ(E) ≡ w₂ᵢ(E)²` mod `2`.

The reduction of the total Chern class of `ℂ ⊗ E` is the total Stiefel–Whitney class of the
underlying real bundle (`TauCeti.stiefelWhitneyClass_two_mul`), which is `E ⊕ E`. By the Whitney sum
formula this class is `w(E)²`, and squaring is additive in the mod `2` cohomology ring.

## Main results

* `TauCeti.of_singularCohomologyRingCoefficientMap_chernClass_complexification`:
  `cⱼ(ℂ ⊗ E) ≡ wⱼ(E)²` mod `2`.
* `TauCeti.of_singularCohomologyRingCoefficientMap_pontryaginClass`: `pᵢ(E) ≡ w₂ᵢ(E)²` mod `2`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §15 (Pontryagin classes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module DirectSum
open scoped TensorProduct

namespace TauCeti

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [FiniteDimensional ℝ W] [Fact (finrank ℝ W = finrank ℝ F)]

/-- The square of the total Stiefel–Whitney class is the sum of the squares of the classes. -/
private theorem totalStiefelWhitneyClass_mul_self :
    totalStiefelWhitneyClass F E W * totalStiefelWhitneyClass F E W =
      ∑ j ∈ Finset.range (finrank ℝ F + 1), DirectSum.of (ModTwoCohomology (TopCat.of B)) j
        (stiefelWhitneyClass F E W j) ^ 2 := by
  let := (TopCat.of B).singularCohomologyCommRingOfTwoEqZero (k := ZMod 2) (by decide)
  have h2 : (2 : ⨁ n, ModTwoCohomology (TopCat.of B) n) = 0 := by
    linear_combination -(neg_eq_self_of_charTwo (ZMod 2)
      (1 : ⨁ n, ModTwoCohomology (TopCat.of B) n))
  rw [totalStiefelWhitneyClass_def]
  generalize Finset.range (finrank ℝ F + 1) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    linear_combination (DirectSum.of (ModTwoCohomology (TopCat.of B)) j
      (stiefelWhitneyClass F E W j) * ∑ i ∈ s, DirectSum.of _ i (stiefelWhitneyClass F E W i)) * h2

/-- The component of `w(E)²` of degree `2 j` is `wⱼ(E)²`. -/
private theorem of_totalStiefelWhitneyClass_mul_self (j : ℕ) :
    DirectSum.of (ModTwoCohomology (TopCat.of B)) (2 * j)
        ((totalStiefelWhitneyClass F E W * totalStiefelWhitneyClass F E W) (2 * j)) =
      DirectSum.of (ModTwoCohomology (TopCat.of B)) j (stiefelWhitneyClass F E W j) ^ 2 := by
  have hd (l : ℕ) : ∃ d : ModTwoCohomology (TopCat.of B) (2 * l),
      DirectSum.of (ModTwoCohomology (TopCat.of B)) l (stiefelWhitneyClass F E W l) ^ 2 =
        DirectSum.of (ModTwoCohomology (TopCat.of B)) (2 * l) d :=
    ⟨_, DirectSum.ofPow _ _ 2⟩
  choose d hd using hd
  rw [totalStiefelWhitneyClass_mul_self, Finset.sum_congr rfl fun l _ ↦ hd l, DirectSum.sum_apply,
    hd, Finset.sum_eq_single j (fun l _ hl ↦ DirectSum.of_eq_of_ne _ _ _ (by omega)),
    DirectSum.of_eq_same]
  intro hj
  have hw : stiefelWhitneyClass F E W j = 0 :=
    stiefelWhitneyClass_eq_zero_of_finrank_lt (by simpa using hj)
  have h := hd j
  rw [hw, map_zero, zero_pow two_ne_zero] at h
  rw [← h, DirectSum.zero_apply]

attribute [local instance] TensorProduct.complexInnerProductSpace

/-- The Stiefel–Whitney classes of the real bundle underlying `ℂ ⊗ E ≅ E ⊕ E`. -/
private theorem totalStiefelWhitneyClass_complexification {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [FiniteDimensional ℝ U]
    [Fact (finrank ℝ U = finrank ℝ (Complexification F))] :
    totalStiefelWhitneyClass (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) U =
      totalStiefelWhitneyClass F E W * totalStiefelWhitneyClass F E W := by
  have : Fact (finrank ℝ U = finrank ℝ (F × F)) :=
    ⟨(Fact.out : finrank ℝ U = finrank ℝ (Complexification F)).trans
      (Complexification.equivProd F).toLinearEquiv.finrank_eq⟩
  rw [← totalStiefelWhitneyClass_hermitianSum (V' := U)]
  exact totalStiefelWhitneyClass_eq_of_continuousLinearEquiv
    (Φ := fun x ↦ (complexificationIsometryHermitianSum E x).toContinuousLinearEquiv)
    continuous_totalSpaceMk_complexificationIsometryHermitianSum

/-- **The Chern classes of a complexification mod `2`**: `cⱼ(ℂ ⊗ E) ≡ wⱼ(E)²` mod `2`, in the mod
`2` cohomology ring of a compact Hausdorff base. -/
theorem of_singularCohomologyRingCoefficientMap_chernClass_complexification [T2Space B]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ (Complexification F))] (j : ℕ) :
    DirectSum.of (ModTwoCohomology (TopCat.of B)) (2 * j)
        ((TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) (2 * j)
          (chernClass (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) V j)) =
      DirectSum.of (ModTwoCohomology (TopCat.of B)) j (stiefelWhitneyClass F E W j) ^ 2 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ (Complexification F)))) =
    finrank ℝ (Complexification F)) := ⟨by simp⟩
  rw [← stiefelWhitneyClass_two_mul
      (W := EuclideanSpace ℝ (Fin (finrank ℝ (Complexification F)))) j,
    ← totalStiefelWhitneyClass_apply, totalStiefelWhitneyClass_complexification (W := W),
    of_totalStiefelWhitneyClass_mul_self]

/-- **The Pontryagin classes mod `2`**: `pᵢ(E) ≡ w₂ᵢ(E)²` mod `2`, in the mod `2` cohomology ring of
a compact Hausdorff base. -/
theorem of_singularCohomologyRingCoefficientMap_pontryaginClass [T2Space B] (i : ℕ) :
    DirectSum.of (ModTwoCohomology (TopCat.of B)) (2 * (2 * i))
        ((TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) (2 * (2 * i))
          (pontryaginClass F E i)) =
      DirectSum.of (ModTwoCohomology (TopCat.of B)) (2 * i)
        (stiefelWhitneyClass F E W (2 * i)) ^ 2 := by
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℂ (Complexification F)))) =
    finrank ℂ (Complexification F)) := ⟨by simp⟩
  rw [pontryaginClass_eq_neg_one_pow_smul_chernClass
      (EuclideanSpace ℂ (Fin (finrank ℂ (Complexification F)))), map_zsmul, map_zsmul,
    of_singularCohomologyRingCoefficientMap_chernClass_complexification (W := W)]
  rcases neg_one_pow_eq_or ℤ i with h | h
  · rw [h, one_zsmul]
  · rw [h, neg_one_zsmul]
    exact neg_eq_self_of_charTwo (ZMod 2) _

end TauCeti
