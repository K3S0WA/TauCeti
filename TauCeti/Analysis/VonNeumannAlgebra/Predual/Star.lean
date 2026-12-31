/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Topology.Algebra.Star.LinearMap
public import TauCeti.Analysis.VonNeumannAlgebra.Predual
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.VonNeumannAlgebra.Predual.Order

/-!
# The star and the positive functionals in a predual of a C⋆-algebra

Let `A` be a unital C⋆-algebra with a predual `P`, as a subspace of its dual. No representation of
`A` on a Hilbert space is used.

* The star is weak-⋆ continuous: `P` is stable under `φ ↦ star ∘ φ ∘ star`
  (`Submodule.IsPredual.ofConv_star_mem`), so the star preserves weak-⋆ limits
  (`Submodule.IsPredual.tendsto_star`).
* An element is nonnegative when all positive functionals in `P` are nonnegative at it
  (`Submodule.IsPredual.nonneg_iff_forall_positive`). Hence the positive functionals in `P` separate
  the points of `A` (`Submodule.IsPredual.eq_of_forall_positive_apply_eq`).

Both follow from the fact that the positive cone is weak-⋆ closed: the first since a contraction `a`
is self-adjoint when `0 ≤ a + 1`, the second by the Hahn–Banach theorem.

## References

* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971, §1.7, for the weak-⋆ continuity of the
  star.

The weak-⋆ continuity of the star was formalized before in Jireh Loreaux's Lean project LeanOA
(https://github.com/j-loreaux/LeanOA), in `LeanOA/Ultraweak/ContinuousStar.lean`.
-/

public section

open Filter Topology WeakDual
open scoped ComplexOrder ComplexStarModule

namespace Submodule.IsPredual

variable {A : Type*} [CStarAlgebra A] {P : Submodule ℂ (StrongDual ℂ A)}

section Star

variable {α : Type*} {l : Filter α}

/-- A weak-⋆ limit of self-adjoint contractions is self-adjoint. -/
private theorem isSelfAdjoint_of_tendsto (hP : P.IsPredual) [l.NeBot] {v : α → A} {w : A}
    (hv : ∀ᶠ i in l, IsSelfAdjoint (v i) ∧ ‖v i‖ ≤ 1)
    (h : ∀ φ ∈ P, Tendsto (fun i ↦ φ (v i)) l (𝓝 (φ w))) : IsSelfAdjoint w := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have h1 : -1 ≤ w := hP.le_of_tendsto_of_tendsto (fun φ _ ↦ tendsto_const_nhds) h <|
    hv.mono fun i hi ↦ by
      have h2 : algebraMap ℝ A ‖v i‖ ≤ 1 := by simpa using algebraMap_mono A hi.2
      exact (neg_le_neg_iff.2 h2).trans hi.1.neg_algebraMap_norm_le_self
  simpa using (sub_nonneg.2 h1).isSelfAdjoint.sub (.one A)

/-- Along a net of contractions that tends to zero weak-⋆, the adjoints tend to zero weak-⋆. -/
private theorem tendsto_star_zero (hP : P.IsPredual) {v : α → A} (hv : ∀ᶠ i in l, ‖v i‖ ≤ 1)
    (h : ∀ φ ∈ P, Tendsto (fun i ↦ φ (v i)) l (𝓝 0)) {φ : StrongDual ℂ A} (hφ : φ ∈ P) :
    Tendsto (fun i ↦ φ (star (v i))) l (𝓝 0) := by
  rw [← map_zero φ]
  refine hP.tendsto_nhds_of_unique_mapClusterPt (r := 1) (by simpa using hv) (fun w hw ↦ ?_) hφ
  obtain ⟨U, hU, hUw⟩ := mapClusterPt_iff_ultrafilter.1 hw
  have hUw (φ) (hφ : φ ∈ P) : Tendsto (fun i ↦ φ (star (v i))) U (𝓝 (φ w)) :=
    tendsto_pi_nhds.1 hUw ⟨φ, hφ⟩
  -- `w` is the limit of `2 ℜ v` and `w * I` is the limit of `2 ℑ v`, so both are self-adjoint.
  have key (c : ℂ) (hc : ‖c‖ = 1) : IsSelfAdjoint ((2⁻¹ * star c) • w) := by
    refine hP.isSelfAdjoint_of_tendsto (l := U)
      (v := fun i ↦ (2⁻¹ : ℂ) • (c • v i + star (c • v i))) ?_ fun φ hφ ↦ ?_
    · filter_upwards [hU hv] with i hi
      refine ⟨IsSelfAdjoint.smul (r := (2⁻¹ : ℂ)) (by simp [IsSelfAdjoint]) (.add_star_self _), ?_⟩
      rw [norm_smul]
      have h1 : ‖c • v i + star (c • v i)‖ ≤ 1 + 1 := norm_add_le_of_le
        (by simpa [norm_smul, hc] using hi) (by simpa [norm_smul, hc] using hi)
      calc ‖(2⁻¹ : ℂ)‖ * ‖c • v i + star (c • v i)‖ ≤ ‖(2⁻¹ : ℂ)‖ * (1 + 1) := by gcongr
        _ = 1 := by norm_num
    · have h1 := (((h φ hφ).mono_left hU).const_mul (2⁻¹ * c)).add
        ((hUw φ hφ).const_mul (2⁻¹ * star c))
      simpa [mul_add, mul_assoc] using h1
  have h1 : star w = w := by simpa [star_smul] using (key 1 (by simp)).star_eq
  have h2 : Complex.I • w = -(Complex.I • w) := by
    have := (key Complex.I (by simp)).star_eq
    simp only [star_smul, mul_smul, h1] at this
    simpa using congrArg ((2 : ℂ) • ·) this
  have h3 : (2 * Complex.I) • w = 0 := by
    rw [mul_smul, two_smul, add_eq_zero_iff_eq_neg]; exact h2
  exact (smul_eq_zero.1 h3).resolve_left (by simp)

/-- **The star is weak-⋆ continuous.** A predual of a C⋆-algebra is stable under the intrinsic star
`φ ↦ star ∘ φ ∘ star` on functionals. -/
theorem ofConv_star_mem (hP : P.IsPredual) {φ : StrongDual ℂ A} (hφ : φ ∈ P) :
    (star (WithConv.toConv φ)).ofConv ∈ P :=
  (mem_iff_forall_tendsto_zero hP.isClosed).2 fun _ hl h ↦
    star_zero ℂ ▸ (hP.tendsto_star_zero hl h hφ).star

/-- The star preserves weak-⋆ limits. No bound on the net is needed. -/
theorem tendsto_star (hP : P.IsPredual) {v : α → A} {w : A}
    (h : ∀ φ ∈ P, Tendsto (fun i ↦ φ (v i)) l (𝓝 (φ w))) {φ : StrongDual ℂ A} (hφ : φ ∈ P) :
    Tendsto (fun i ↦ φ (star (v i))) l (𝓝 (φ (star w))) := by
  simpa using (h _ (hP.ofConv_star_mem hφ)).star

end Star

section Positive

variable [PartialOrder A] [StarOrderedRing A]

/-- The Hahn–Banach theorem for the positive cone: an element that is not nonnegative is separated
from the cone by a vector of the predual. -/
private theorem _root_.LinearIsometryEquiv.exists_re_neg_forall_re_nonneg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (e : StrongDual ℂ E ≃ₗᵢ[ℂ] A) {a : A}
    (h0 : ¬0 ≤ a) : ∃ x : E, (e.symm a x).re < 0 ∧ ∀ b, 0 ≤ b → 0 ≤ (e.symm b x).re := by
  let C : Set (WeakDual ℂ E) := {Φ | 0 ≤ e (toStrongDual Φ)}
  have hC : Convex ℝ C := fun Φ hΦ Ψ hΨ s t hs ht _ ↦ by
    have h : toStrongDual (s • Φ + t • Ψ) =
        (s : ℂ) • toStrongDual Φ + (t : ℂ) • toStrongDual Ψ := by ext; simp
    rw [Set.mem_ofPred_eq, h, map_add, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
    exact add_nonneg (smul_nonneg hs hΦ) (smul_nonneg ht hΨ)
  obtain ⟨f, u, hfa, hfC⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ)
    (E := WeakDual ℂ E) (by exact hC)
    e.isClosed_setOf_nonneg (x := (e.symm a).toWeakDual) (by simpa [C] using h0)
  obtain ⟨x, hx⟩ := WeakDual.exists_forall_apply_eq_apply f
  have hu : u < 0 := by simpa using hfC 0 (by simp)
  refine ⟨x, by simpa [hx] using hfa.trans hu, fun b hb ↦ ?_⟩
  -- The real part is bounded below on the cone, so by homogeneity it is nonnegative there.
  by_contra! hneg
  have h1 := hfC (e.symm ((u / (e.symm b x).re) • b)).toWeakDual
    (by simpa [C] using smul_nonneg (div_nonneg_of_nonpos hu.le hneg.le) hb)
  rw [hx, ← Complex.coe_smul, map_smul, StrongDual.toWeakDual_apply, smul_apply, smul_eq_mul,
    RCLike.re_eq_complex_re, Complex.re_ofReal_mul, div_mul_cancel₀ _ hneg.ne] at h1
  exact lt_irrefl _ h1

/-- A self-adjoint element that is not nonnegative is separated from the positive cone by a positive
functional in the predual. -/
private theorem exists_positive_not_nonneg (hP : P.IsPredual) {a : A} (ha : IsSelfAdjoint a)
    (h0 : ¬0 ≤ a) : ∃ ω : A →P[ℂ] ℂ, (ω : StrongDual ℂ A) ∈ P ∧ ¬0 ≤ ω a := by
  have : CompleteSpace P := hP.isClosed.completeSpace_coe
  obtain ⟨φ, hφa, hφ⟩ := hP.linearIsometryEquiv.symm.exists_re_neg_forall_re_nonneg h0
  simp only [LinearIsometryEquiv.symm_symm, linearIsometryEquiv_apply] at hφa hφ
  let ψ : StrongDual ℂ A := (2⁻¹ : ℂ) • ((φ : StrongDual ℂ A) +
    (star (WithConv.toConv (φ : StrongDual ℂ A))).ofConv)
  have hψ (b : A) (hb : IsSelfAdjoint b) : ψ b = (((φ : StrongDual ℂ A) b).re : ℂ) := by
    have := Complex.add_conj ((φ : StrongDual ℂ A) b)
    simp [ψ, hb.star_eq, ← mul_add, this]
  let ω : A →P[ℂ] ℂ := .mk₀ ψ fun b hb ↦ by
    rw [hψ b hb.isSelfAdjoint]; exact Complex.zero_le_real.2 (hφ b hb)
  refine ⟨ω, P.smul_mem _ (P.add_mem φ.property (hP.ofConv_star_mem φ.property)), fun h ↦ ?_⟩
  have h1 : 0 ≤ ψ a := h
  rw [hψ a ha, Complex.zero_le_real] at h1
  exact absurd hφa (not_lt.2 h1)

/-- **The positive functionals in a predual detect positivity.** -/
theorem nonneg_iff_forall_positive (hP : P.IsPredual) {a : A} :
    0 ≤ a ↔ ∀ ω : A →P[ℂ] ℂ, (ω : StrongDual ℂ A) ∈ P → 0 ≤ ω a := by
  refine ⟨fun h ω _ ↦ ω.map_nonneg h, fun h ↦ ?_⟩
  have key {b : A} (hb : IsSelfAdjoint b)
      (h : ∀ ω : A →P[ℂ] ℂ, (ω : StrongDual ℂ A) ∈ P → 0 ≤ ω b) : 0 ≤ b := by
    by_contra h0
    obtain ⟨ω, hω, h1⟩ := hP.exists_positive_not_nonneg hb h0
    exact h1 (h ω hω)
  -- The imaginary part of `a` is killed by all these functionals, hence zero.
  have him (ω : A →P[ℂ] ℂ) (hω : (ω : StrongDual ℂ A) ∈ P) : ω (ℑ a) = 0 := by
    have h1 : star (ω a) = ω a := (IsSelfAdjoint.of_nonneg (h ω hω)).star_eq
    rw [imaginaryPart_apply_coe]
    simp [← Complex.coe_smul, map_star, h1]
  have h1 : (ℑ a : A) = 0 := le_antisymm
    (neg_nonneg.1 (key (ℑ a).property.neg fun ω hω ↦ by simp [him ω hω]))
    (key (ℑ a).property fun ω hω ↦ (him ω hω).ge)
  have h2 : (ℜ a : A) = a := by
    simpa [h1] using realPart_add_I_smul_imaginaryPart a
  exact h2 ▸ key (ℜ a).property fun ω hω ↦ by simpa [h2] using h ω hω

/-- **The positive functionals in a predual separate points.** -/
theorem eq_of_forall_positive_apply_eq (hP : P.IsPredual) {a b : A}
    (h : ∀ ω : A →P[ℂ] ℂ, (ω : StrongDual ℂ A) ∈ P → ω a = ω b) : a = b :=
  le_antisymm (sub_nonneg.1 (hP.nonneg_iff_forall_positive.2 fun ω hω ↦ by simp [h ω hω]))
    (sub_nonneg.1 (hP.nonneg_iff_forall_positive.2 fun ω hω ↦ by simp [h ω hω]))

end Positive

end Submodule.IsPredual
