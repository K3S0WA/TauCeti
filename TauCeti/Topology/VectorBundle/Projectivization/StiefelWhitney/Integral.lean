/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange.Bockstein
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney.Total
import Mathlib.RingTheory.ZMod
import TauCeti.AlgebraicTopology.Cohomology.BaseChange.Cup
import TauCeti.Topology.VectorBundle.Projectivization.Isomorphism
import TauCeti.Topology.VectorBundle.Projectivization.ModelChange
import TauCeti.Topology.VectorBundle.Projectivization.Realification.StiefelWhitney

/-!
# Integral Stiefel–Whitney classes

Let `E → B` be a real vector bundle with fibre inner products over a compact base, and let
`β : Hᵏ(B; 𝔽₂) → Hᵏ⁺¹(B; ℤ)` be the Bockstein homomorphism of `0 → ℤ → ℤ → 𝔽₂ → 0`, whose first map
is multiplication by `2` (`TopCat.singularCohomologyRingBockstein`). The **integral Stiefel–Whitney
classes** of `E` are

`Wₖ(E) = β(wₖ₋₁(E)) ∈ Hᵏ(B; ℤ)` for `k ≥ 1`

(`TauCeti.integralStiefelWhitneyClass`). The class `Wₖ₊₁(E)` is the obstruction to lifting `wₖ(E)`
to an integral class (`TauCeti.integralStiefelWhitneyClass_add_one_eq_zero_iff`). For an oriented
bundle `W₃(E)` is the obstruction to a `Spinᶜ` structure; this is not proved here.

The classes are killed by `2`, and `W₁(E) = 0`, since `w₀(E) = 1` lifts. They are natural, depend
only on the isomorphism class of `E`, and do not change when a trivial bundle is added. They vanish
for the real bundle underlying a complex vector bundle, whose even Stiefel–Whitney classes are the
reductions of its Chern classes.

## Main definition

* `TauCeti.integralStiefelWhitneyClass F E V k`: the class `Wₖ(E) ∈ Hᵏ(B; ℤ)`, with `W₀(E) = 0`.

## Main results

* `TauCeti.integralStiefelWhitneyClass_add_one_eq_zero_iff`: `Wₖ₊₁(E) = 0` exactly when `wₖ(E)` is
  the reduction of an integral class.
* `TauCeti.two_smul_integralStiefelWhitneyClass`: `2 Wₖ(E) = 0`.
* `TauCeti.integralStiefelWhitneyClass_one`: `W₁(E) = 0`.
* `TauCeti.integralStiefelWhitneyClass_eq_zero_of_finrank_add_one_lt`: `Wₖ(E) = 0` for
  `k > rank E + 1`.
* `TauCeti.singularCohomologyMap_integralStiefelWhitneyClass`,
  `TauCeti.integralStiefelWhitneyClass_pullback`,
  `TauCeti.integralStiefelWhitneyClass_eq_of_continuousLinearEquiv`: naturality and invariance
  under isomorphisms.
* `TauCeti.integralStiefelWhitneyClass_hermitianSum_trivial`: stability.
* `TauCeti.integralStiefelWhitneyClass_eq_zero_of_complex`: the classes of the real bundle
  underlying a complex vector bundle vanish.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §4 (Stiefel–Whitney classes).
* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton (1989), Appendix D (`W₃` and `Spinᶜ`
  structures).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module

namespace TauCeti

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)]

private theorem two_mem_nonZeroDivisors_int : (2 : ℤ) ∈ nonZeroDivisors ℤ :=
  mem_nonZeroDivisors_of_ne_zero two_ne_zero

variable (F E V) in
/-- The `k`-th **integral Stiefel–Whitney class** `Wₖ(E) = β(wₖ₋₁(E)) ∈ Hᵏ(B; ℤ)` of a real vector
bundle `E` with fibre inner products over a compact base, for `k ≥ 1`, where `β` is the Bockstein
homomorphism of `0 → ℤ → ℤ → 𝔽₂ → 0`. By convention `W₀(E) = 0`. -/
def integralStiefelWhitneyClass : (k : ℕ) →
    (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) k
  | 0 => 0
  | k + 1 => (TopCat.of B).singularCohomologyRingBockstein (Int.castRingHom (ZMod 2))
      ZMod.intCast_surjective two_mem_nonZeroDivisors_int (ZMod.ker_intCastRingHom 2) k
      (stiefelWhitneyClass F E V k)

/-- By convention `W₀(E) = 0`. -/
@[simp]
theorem integralStiefelWhitneyClass_zero : integralStiefelWhitneyClass F E V 0 = 0 := (rfl)

/-- `Wₖ₊₁(E) = β(wₖ(E))` for the Bockstein homomorphism `β` of `0 → ℤ → ℤ → 𝔽₂ → 0`. -/
theorem integralStiefelWhitneyClass_add_one (k : ℕ) :
    integralStiefelWhitneyClass F E V (k + 1) =
      (TopCat.of B).singularCohomologyRingBockstein (Int.castRingHom (ZMod 2))
        ZMod.intCast_surjective (mem_nonZeroDivisors_of_ne_zero (two_ne_zero (α := ℤ)))
        (ZMod.ker_intCastRingHom 2) k (stiefelWhitneyClass F E V k) :=
  (rfl)

/-- **The integral Stiefel–Whitney class `Wₖ₊₁(E)` is the obstruction to an integral lift of
`wₖ(E)`**: it vanishes exactly when `wₖ(E)` is the reduction mod `2` of an integral class. -/
theorem integralStiefelWhitneyClass_add_one_eq_zero_iff {k : ℕ} :
    integralStiefelWhitneyClass F E V (k + 1) = 0 ↔
      ∃ c, (TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) k c =
        stiefelWhitneyClass F E V k :=
  (TopCat.of B).singularCohomologyRingBockstein_eq_zero_iff _ _ _ _

/-- **The integral Stiefel–Whitney classes are killed by `2`.** -/
@[simp]
theorem two_smul_integralStiefelWhitneyClass (k : ℕ) :
    (2 : ℤ) • integralStiefelWhitneyClass F E V k = 0 := by
  cases k with
  | zero => exact zsmul_zero _
  | succ k =>
    exact (Int.cast_smul_eq_zsmul ℤ 2 _).symm.trans
      ((TopCat.of B).smul_singularCohomologyRingBockstein _ _ _ _ _)

/-- **The class `W₁(E)` vanishes**, since `w₀(E) = 1` is the reduction of the integral class `1`. -/
@[simp]
theorem integralStiefelWhitneyClass_one : integralStiefelWhitneyClass F E V 1 = 0 :=
  integralStiefelWhitneyClass_add_one_eq_zero_iff.2
    ⟨_, ((TopCat.of B).singularCohomologyRingCoefficientMap_singularCohomologyZeroOne _).trans
      stiefelWhitneyClass_zero.symm⟩

/-- `Wₖ₊₁(E) = 0` when `wₖ(E) = 0`. -/
theorem integralStiefelWhitneyClass_add_one_eq_zero_of_stiefelWhitneyClass_eq_zero {k : ℕ}
    (h : stiefelWhitneyClass F E V k = 0) : integralStiefelWhitneyClass F E V (k + 1) = 0 :=
  integralStiefelWhitneyClass_add_one_eq_zero_iff.2 ⟨0, (map_zero _).trans h.symm⟩

/-- The integral Stiefel–Whitney classes vanish in degrees greater than the rank plus one. -/
theorem integralStiefelWhitneyClass_eq_zero_of_finrank_add_one_lt {k : ℕ}
    (h : finrank ℝ F + 1 < k) : integralStiefelWhitneyClass F E V k = 0 := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  exact integralStiefelWhitneyClass_add_one_eq_zero_of_stiefelWhitneyClass_eq_zero
    (stiefelWhitneyClass_eq_zero_of_finrank_lt (by omega))

/-- **The integral Stiefel–Whitney classes do not depend on the model space** used to form the
projectivization. -/
theorem integralStiefelWhitneyClass_modelSpace_eq {V' : Type} [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] [CompleteSpace V'] [FiniteDimensional ℝ V']
    [Fact (finrank ℝ V' = finrank ℝ F)] (k : ℕ) :
    integralStiefelWhitneyClass F E V k = integralStiefelWhitneyClass F E V' k := by
  cases k with
  | zero => rfl
  | succ k => exact congrArg _ (stiefelWhitneyClass_modelSpace_eq k)

/-! ### Naturality -/

section Naturality

variable {B' : Type} [TopologicalSpace B'] [CompactSpace B']

/-- **Integral Stiefel–Whitney classes of a pullback.** For a continuous map `g : B' → B` of compact
spaces, `Wₖ(g^* E) = g^* Wₖ(E)` for every `k`. -/
@[simp]
theorem integralStiefelWhitneyClass_pullback (g : C(B', B)) (k : ℕ) :
    integralStiefelWhitneyClass F ((g : B' → B) *ᵖ E) V k =
      TopCat.singularCohomologyMap (TopCat.ofHom g) k (integralStiefelWhitneyClass F E V k) := by
  cases k with
  | zero => rw [integralStiefelWhitneyClass_zero, integralStiefelWhitneyClass_zero, map_zero]
  | succ k =>
    rw [integralStiefelWhitneyClass_add_one, integralStiefelWhitneyClass_add_one,
      stiefelWhitneyClass_pullback]
    exact TopCat.singularCohomologyRingBockstein_naturality _ _ _ _ _ _

variable {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [Fact (finrank ℝ V = finrank ℝ F')]

/-- **Naturality of the integral Stiefel–Whitney classes.** Let `g : B' → B` be a continuous map of
compact spaces and `Φ b : E' b ≃L E (g b)` continuous linear equivalences of the fibres, continuous
as a map of total spaces. Then `g^* Wₖ(E) = Wₖ(E')` for every `k`. -/
theorem singularCohomologyMap_integralStiefelWhitneyClass {E' : B' → Type}
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    [ContinuousFiberNorm F' E'] {g : C(B', B)} {Φ : ∀ b, E' b ≃L[ℝ] E (g b)}
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (Φ v.proj v.snd))
    (k : ℕ) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) k (integralStiefelWhitneyClass F E V k) =
      integralStiefelWhitneyClass F' E' V k := by
  cases k with
  | zero => rw [integralStiefelWhitneyClass_zero, integralStiefelWhitneyClass_zero, map_zero]
  | succ k =>
    rw [integralStiefelWhitneyClass_add_one, integralStiefelWhitneyClass_add_one,
      ← singularCohomologyMap_stiefelWhitneyClass_of_continuousLinearEquiv hΦ]
    exact (TopCat.singularCohomologyRingBockstein_naturality _ _ _ _ _ _).symm

/-- **Isomorphic bundles have the same integral Stiefel–Whitney classes.** The isomorphisms of the
fibres need not be isometric. -/
theorem integralStiefelWhitneyClass_eq_of_continuousLinearEquiv {E' : B → Type}
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    [ContinuousFiberNorm F' E'] {Φ : ∀ b, E' b ≃L[ℝ] E b}
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (Φ v.proj v.snd))
    (k : ℕ) : integralStiefelWhitneyClass F' E' V k = integralStiefelWhitneyClass F E V k := by
  cases k with
  | zero => rfl
  | succ k => exact congrArg _ (stiefelWhitneyClass_eq_of_continuousLinearEquiv hΦ k)

end Naturality

/-! ### Trivial bundles and stability -/

/-- **The integral Stiefel–Whitney classes of a trivial bundle vanish.** -/
@[simp]
theorem integralStiefelWhitneyClass_trivial_eq_zero (B : Type) [TopologicalSpace B]
    [CompactSpace B] (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)] (k : ℕ) :
    integralStiefelWhitneyClass F (Trivial B F) V k = 0 := by
  rcases k with _ | _ | k
  · exact integralStiefelWhitneyClass_zero
  · exact integralStiefelWhitneyClass_one
  · exact integralStiefelWhitneyClass_add_one_eq_zero_of_stiefelWhitneyClass_eq_zero
      (stiefelWhitneyClass_trivial_eq_zero B F k.succ_ne_zero)

/-- **Stability of the integral Stiefel–Whitney classes**: adding a trivial bundle does not change
them, `Wₖ(E ⊕ ε) = Wₖ(E)`. -/
theorem integralStiefelWhitneyClass_hermitianSum_trivial
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
    [FiniteDimensional ℝ V'] [Fact (finrank ℝ V' = finrank ℝ (F × G))] (k : ℕ) :
    integralStiefelWhitneyClass (F × G) (HermitianSum ℝ E (Trivial B G)) V' k =
      integralStiefelWhitneyClass F E V k := by
  cases k with
  | zero => rfl
  | succ k => exact congrArg _ (stiefelWhitneyClass_hermitianSum_trivial k)

/-! ### Complex vector bundles -/

/-- **The integral Stiefel–Whitney classes of a complex vector bundle vanish**, over a compact
Hausdorff base: `w₂ᵢ(E_ℝ)` is the reduction of the Chern class `cᵢ(E)`, and the odd classes are
zero. In particular `W₃(E_ℝ) = 0`. -/
theorem integralStiefelWhitneyClass_eq_zero_of_complex {B : Type} [TopologicalSpace B]
    [CompactSpace B] [T2Space B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] {E : B → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℂ (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [∀ x, IsScalarTower ℝ ℂ (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℂ F E] [VectorBundle ℝ F E] [ContinuousFiberNorm F E] [FiniteDimensional ℂ F]
    [FiniteDimensional ℝ F] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [FiniteDimensional ℝ W] [Fact (finrank ℝ W = finrank ℝ F)] (k : ℕ) :
    integralStiefelWhitneyClass F E W k = 0 := by
  rcases k with _ | k
  · exact integralStiefelWhitneyClass_zero
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
  · have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℂ F))) = finrank ℂ F) := ⟨by simp⟩
    exact integralStiefelWhitneyClass_add_one_eq_zero_iff.2
      ⟨chernClass F E (EuclideanSpace ℂ (Fin (finrank ℂ F))) i,
        (stiefelWhitneyClass_two_mul i).symm⟩
  · exact integralStiefelWhitneyClass_add_one_eq_zero_of_stiefelWhitneyClass_eq_zero
      (stiefelWhitneyClass_two_mul_add_one_eq_zero i)

end TauCeti
