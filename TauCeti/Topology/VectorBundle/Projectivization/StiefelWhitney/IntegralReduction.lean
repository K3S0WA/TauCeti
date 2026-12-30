/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney.Integral
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.CharP.Two
import TauCeti.AlgebraicTopology.Cohomology.BaseChange.BocksteinCup
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.Topology.VectorBundle.Projectivization.Splitting.StiefelWhitney

/-!
# Integral Stiefel–Whitney classes mod 2

Let `E → B` be a real vector bundle with fibre inner products over a compact base. The reduction mod
`2` of the integral Stiefel–Whitney class `Wⱼ₊₁(E)` (`TauCeti.integralStiefelWhitneyClass`) is

`w₁(E) ⌣ wⱼ(E) + (j + 1) wⱼ₊₁(E) ∈ Hʲ⁺¹(B; 𝔽₂)`

(`TauCeti.singularCohomologyRingCoefficientMap_integralStiefelWhitneyClass_add_one`). As `Wⱼ₊₁(E)`
is the Bockstein homomorphism `β` on `wⱼ(E)`, and reduction mod `2` after `β` is the first Steenrod
square, this is the formula of Wu for `Sq¹ wⱼ`. The proof does not use Steenrod squares, only that
the composite `D` of `β` with the reduction is a derivation of the mod `2` cohomology ring with
`D x = x²` in degree one. By the splitting principle one may assume that
`w(E) = ∏ᵢ (1 + xᵢ)` for classes `xᵢ` of degree one. If `N` multiplies classes of degree `n` by `n`,
which also is a derivation, then `D (1 + x) = x² = x (1 + x) + N (1 + x)`, and hence
`D w(E) = (∑ᵢ xᵢ) w(E) + N w(E)`, where `∑ᵢ xᵢ = w₁(E)`.

## Main result

* `TauCeti.singularCohomologyRingCoefficientMap_integralStiefelWhitneyClass_add_one`: the reduction
  mod `2` of `Wⱼ₊₁(E)` is `w₁(E) ⌣ wⱼ(E) + (j + 1) wⱼ₊₁(E)`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §8 (the formula of Wu for the Steenrod squares of Stiefel–Whitney classes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module DirectSum

namespace TauCeti

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

/-! ### Two derivations of the mod `2` cohomology ring -/

section Ring

variable (X : TopCat.{0})

/-- The Bockstein homomorphism of `0 → ℤ → ℤ → 𝔽₂ → 0` followed by reduction mod `2`. -/
private def reducedBockstein (n : ℕ) : ModTwoCohomology X n →+ ModTwoCohomology X (n + 1) :=
  (X.singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) (n + 1)).toAddMonoidHom.comp
    (X.singularCohomologyRingBockstein (Int.castRingHom (ZMod 2)) ZMod.intCast_surjective
      (mem_nonZeroDivisors_of_ne_zero (two_ne_zero (α := ℤ))) (ZMod.ker_intCastRingHom 2) n)

/-- The homomorphisms `TauCeti.reducedBockstein` in all degrees, on the cohomology ring. -/
private def ringBockstein : (⨁ n, ModTwoCohomology X n) →+ ⨁ n, ModTwoCohomology X n :=
  DirectSum.toAddMonoid fun n ↦ (DirectSum.of (ModTwoCohomology X) (n + 1)).comp
    (reducedBockstein X n)

/-- The homomorphism that multiplies classes of degree `n` by `n`. -/
private def degreeOperator : (⨁ n, ModTwoCohomology X n) →+ ⨁ n, ModTwoCohomology X n :=
  DirectSum.toAddMonoid fun n ↦ n • DirectSum.of (ModTwoCohomology X) n

variable {X}

/-- `TauCeti.ringBockstein` on a homogeneous class. -/
private theorem ringBockstein_of {n : ℕ} (a : ModTwoCohomology X n) :
    ringBockstein X (DirectSum.of _ n a) = DirectSum.of _ (n + 1) (reducedBockstein X n a) :=
  DirectSum.toAddMonoid_of _ _ _

/-- `TauCeti.degreeOperator` on a homogeneous class. -/
private theorem degreeOperator_of {n : ℕ} (a : ModTwoCohomology X n) :
    degreeOperator X (DirectSum.of _ n a) = n • DirectSum.of _ n a :=
  DirectSum.toAddMonoid_of _ _ _

/-- `TauCeti.ringBockstein` is a derivation. The signs do not matter mod `2`. -/
private theorem ringBockstein_mul (x y : ⨁ n, ModTwoCohomology X n) :
    ringBockstein X (x * y) = ringBockstein X x * y + x * ringBockstein X y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx']; noncomm_ring
  | of p a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy']; noncomm_ring
    | of q b =>
      rw [← X.of_singularCup rfl a b, ringBockstein_of, ringBockstein_of, ringBockstein_of]
      have h :=
        X.singularCohomologyRingCoefficientMap_singularCohomologyRingBockstein_singularCup
          (Int.castRingHom (ZMod 2)) ZMod.intCast_surjective
          (mem_nonZeroDivisors_of_ne_zero (two_ne_zero (α := ℤ))) (ZMod.ker_intCastRingHom 2)
          rfl a b
      refine (congrArg _ h).trans ?_
      rw [map_add, map_zsmul, X.of_singularCup, X.of_singularCup]
      refine congrArg _ ?_
      rcases neg_one_pow_eq_or ℤ p with h | h
      · rw [h, one_zsmul]; rfl
      · rw [h, neg_one_zsmul]; exact neg_eq_self_of_charTwo (ZMod 2) _

/-- `TauCeti.degreeOperator` is a derivation. -/
private theorem degreeOperator_mul (x y : ⨁ n, ModTwoCohomology X n) :
    degreeOperator X (x * y) = degreeOperator X x * y + x * degreeOperator X y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx']; noncomm_ring
  | of p a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy']; noncomm_ring
    | of q b =>
      rw [← X.of_singularCup rfl a b, degreeOperator_of, degreeOperator_of, degreeOperator_of,
        X.of_singularCup, add_smul, smul_mul_assoc, mul_smul_comm]

/-- On a class of degree one `TauCeti.ringBockstein` is the square. -/
private theorem ringBockstein_of_one (a : ModTwoCohomology X 1) :
    ringBockstein X (DirectSum.of _ 1 a) = DirectSum.of _ 1 a * DirectSum.of _ 1 a := by
  rw [ringBockstein_of, ← X.of_singularCup rfl a a]
  exact congrArg _ (X.singularCohomologyRingCoefficientMap_singularCohomologyRingBockstein_one
    a)

/-- For a product `P = ∏ᵢ (1 + xᵢ)` with `xᵢ` of degree one, `D P = t P + N P` for a class `t` of
degree one, where `D` is `TauCeti.ringBockstein` and `N` is `TauCeti.degreeOperator`. -/
private theorem exists_ringBockstein_prod (l : List (ModTwoCohomology X 1)) :
    ∃ t : ModTwoCohomology X 1,
      ringBockstein X (l.map fun a ↦ 1 + DirectSum.of _ 1 a).prod =
        DirectSum.of _ 1 t * (l.map fun a ↦ 1 + DirectSum.of _ 1 a).prod +
          degreeOperator X (l.map fun a ↦ 1 + DirectSum.of _ 1 a).prod := by
  let := X.singularCohomologyCommRingOfTwoEqZero (k := ZMod 2) (by decide)
  have h2 : (2 : ⨁ n, ModTwoCohomology X n) = 0 := by
    linear_combination -(neg_eq_self_of_charTwo (ZMod 2) (1 : ⨁ n, ModTwoCohomology X n))
  have hD : ringBockstein X 1 = 0 := by
    have h := ringBockstein_mul (X := X) 1 1
    rw [mul_one, mul_one, one_mul] at h
    exact left_eq_add.1 h
  have hN : degreeOperator X 1 = 0 := by
    have h := degreeOperator_mul (X := X) 1 1
    rw [mul_one, mul_one, one_mul] at h
    exact left_eq_add.1 h
  induction l with
  | nil => exact ⟨0, by simp [hD, hN]⟩
  | cons a l ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + a, ?_⟩
    rw [List.map_cons, List.prod_cons, ringBockstein_mul, degreeOperator_mul, ht, map_add, map_add,
      map_add, hD, hN, ringBockstein_of_one, degreeOperator_of, one_smul]
    linear_combination (-(DirectSum.of _ 1 a * (l.map fun a ↦ 1 + DirectSum.of _ 1 a).prod)) * h2

/-- The component of degree `n + 1` of `TauCeti.ringBockstein`. -/
private theorem ringBockstein_apply (x : ⨁ n, ModTwoCohomology X n) (n : ℕ) :
    ringBockstein X x (n + 1) = reducedBockstein X n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => exact (map_zero (reducedBockstein X n)).symm
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]
  | of p a =>
    rw [ringBockstein_of]
    obtain rfl | hp := eq_or_ne n p
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ hp, map_zero]

/-- The component of degree `n` of `TauCeti.degreeOperator`. -/
private theorem degreeOperator_apply (x : ⨁ n, ModTwoCohomology X n) (n : ℕ) :
    degreeOperator X x n = n • x n := by
  induction x using DirectSum.induction_on with
  | zero => exact (nsmul_zero n).symm
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, nsmul_add]
  | of p a =>
    rw [degreeOperator_of, ← map_nsmul]
    obtain rfl | hp := eq_or_ne n p
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hp, DirectSum.of_eq_of_ne _ _ _ hp]
      exact (nsmul_zero n).symm

/-- The component of degree `n + 1` of the product with a class of degree one. -/
private theorem of_one_mul_apply (t : ModTwoCohomology X 1) (x : ⨁ n, ModTwoCohomology X n)
    (n : ℕ) : (DirectSum.of _ 1 t * x) (n + 1) =
      X.singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom 1 n (n + 1) (add_comm 1 n) t (x n) := by
  induction x using DirectSum.induction_on with
  | zero => rw [mul_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add x y hx hy => rw [mul_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]
  | of p a =>
    rw [← X.of_singularCup (add_comm 1 p)]
    obtain rfl | hp := eq_or_ne n p
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ hp, map_zero]

end Ring

/-! ### Stiefel–Whitney classes -/

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)]

/-- The formula for a bundle that is an orthogonal sum of line bundles. -/
private theorem reducedBockstein_stiefelWhitneyClass_of_isOrthogonalLineSplitting {n : ℕ}
    {L : Fin n → Π x, Submodule ℝ (E x)} (hL : IsOrthogonalLineSplitting F L) (j : ℕ) :
    reducedBockstein (TopCat.of B) j (stiefelWhitneyClass F E V j) =
      (TopCat.of B).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom 1 j (j + 1) (add_comm 1 j)
          (stiefelWhitneyClass F E V 1) (stiefelWhitneyClass F E V j) +
        (j + 1) • stiefelWhitneyClass F E V (j + 1) := by
  obtain ⟨t, ht⟩ := exists_ringBockstein_prod (X := TopCat.of B)
    (List.ofFn fun i ↦ (hL.hasLocalSubbundleFrames i).totalStiefelWhitneyClass 1)
  rw [List.map_ofFn] at ht
  have hw : totalStiefelWhitneyClass F E V = _ := hL.totalStiefelWhitneyClass_eq_prod
  have key : ringBockstein (TopCat.of B) (totalStiefelWhitneyClass F E V) =
      DirectSum.of _ 1 t * totalStiefelWhitneyClass F E V +
        degreeOperator (TopCat.of B) (totalStiefelWhitneyClass F E V) := by
    rw [hw]; exact ht
  have h (i : ℕ) := congrArg (fun a : ⨁ n, ModTwoCohomology (TopCat.of B) n ↦ a (i + 1)) key
  simp only [DirectSum.add_apply, ringBockstein_apply, degreeOperator_apply, of_one_mul_apply,
    totalStiefelWhitneyClass_apply] at h
  have ht₁ : t = stiefelWhitneyClass F E V 1 := by
    have h₀ : reducedBockstein (TopCat.of B) 0 (stiefelWhitneyClass F E V 0) = 0 :=
      (congrArg ((TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 1)
        ((integralStiefelWhitneyClass_add_one 0).symm.trans integralStiefelWhitneyClass_one)).trans
          (map_zero _)
    have h₁ : (TopCat.of B).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom 1 0 1 rfl t
        (stiefelWhitneyClass F E V 0) = t := by
      rw [stiefelWhitneyClass_zero, TopCat.singularCup_singularCohomologyZeroOne_right]
    have h₂ : t + stiefelWhitneyClass F E V 1 = 0 :=
      (congrArg₂ (· + ·) h₁.symm (one_nsmul _).symm).trans ((h 0).symm.trans h₀)
    exact (eq_neg_of_add_eq_zero_left h₂).trans (neg_eq_self_of_charTwo (ZMod 2) _)
  rw [h, ht₁]

/-- **The integral Stiefel–Whitney classes mod `2`**: the reduction of `Wⱼ₊₁(E)` is
`w₁(E) ⌣ wⱼ(E) + (j + 1) wⱼ₊₁(E)`. In particular `W₃(E)` reduces to `w₃(E) + w₁(E) ⌣ w₂(E)`. -/
theorem singularCohomologyRingCoefficientMap_integralStiefelWhitneyClass_add_one (j : ℕ) :
    (TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) (j + 1)
        (integralStiefelWhitneyClass F E V (j + 1)) =
      (TopCat.of B).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom 1 j (j + 1) (add_comm 1 j)
          (stiefelWhitneyClass F E V 1) (stiefelWhitneyClass F E V j) +
        (j + 1) • stiefelWhitneyClass F E V (j + 1) := by
  obtain ⟨X, _, _, f, -, hf, L, hL⟩ := exists_isOrthogonalLineSplitting_modTwo (F := F) E rfl
  let : FiberBundle F ((f : X → B) *ᵖ E) := FiberBundle.pullback (F := F) (E := E) f
  have h := reducedBockstein_stiefelWhitneyClass_of_isOrthogonalLineSplitting (V := V) hL j
  apply (TopCat.singularCohomologyInjective_iff _).1 hf (j + 1)
  rw [stiefelWhitneyClass_pullback, stiefelWhitneyClass_pullback, stiefelWhitneyClass_pullback,
    TopCat.singularCup_naturality, ← map_nsmul, ← map_add] at h
  refine Eq.trans ?_ h
  rw [← TopCat.singularCohomologyRingCoefficientMap_naturality, integralStiefelWhitneyClass_add_one,
    ← TopCat.singularCohomologyRingBockstein_naturality]
  rfl

end TauCeti
