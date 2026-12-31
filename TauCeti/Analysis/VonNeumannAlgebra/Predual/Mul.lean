/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import TauCeti.Analysis.CStarAlgebra.Representation.VectorFunctional
public import TauCeti.Analysis.VonNeumannAlgebra.Predual
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.CStarAlgebra.Projection.Span
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.VonNeumannAlgebra.Predual.Order
import TauCeti.Analysis.VonNeumannAlgebra.Predual.Star

/-!
# Multiplication in a C⋆-algebra with a predual is separately weak-⋆ continuous

Let `A` be a unital C⋆-algebra with a predual `P`, as a subspace of its dual. For `a : A` and
`φ ∈ P`, the functionals `x ↦ φ (a * x)` and `x ↦ φ (x * a)` belong to `P`
(`Submodule.IsPredual.comp_mul_mem`, `Submodule.IsPredual.comp_mul_flip_mem`). In other words,
multiplication by `a` on either side preserves weak-⋆ limits
(`Submodule.IsPredual.tendsto_const_mul`, `Submodule.IsPredual.tendsto_mul_const`). This is proved
without representing `A` on a Hilbert space.

The projections span a norm dense subspace of `A`, so it suffices to multiply by a projection `e`
from the left; the star exchanges left and right. The point is that a weak-⋆ limit `w` of elements
`v` with `e * v = v` and `‖v‖ ≤ r` satisfies `e * w = w`. Let `c = (1 - e) * w`. Then
`‖v + t • c‖ ^ 2 ≤ r ^ 2 + t ^ 2 * ‖c‖ ^ 2` for all real `t`, as `v` and `c` have orthogonal ranges.
This bound passes to the limit, so
`(1 + t) ^ 2 * ‖c‖ ^ 2 = ‖(1 - e) * (w + t • c)‖ ^ 2 ≤ r ^ 2 + t ^ 2 * ‖c‖ ^ 2`
for all `t ≥ 0`, and `c = 0`.

As a consequence, the GNS representation of a positive functional in `P` is normal: its matrix
coefficients belong to `P` (`Submodule.IsPredual.isNormalRepresentation_gns`).

## References

* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971, §1.7. The reduction to projections and
  the comparison of norms along a real parameter `t` are Sakai's.

The separate weak-⋆ continuity of the multiplication was formalized before in Jireh Loreaux's Lean
project LeanOA (https://github.com/j-loreaux/LeanOA), in `LeanOA/Ultraweak/Multiplication.lean`.
-/

public section

open Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace Submodule.IsPredual

variable {A : Type*} [CStarAlgebra A] {P : Submodule ℂ (StrongDual ℂ A)} {α : Type*} {l : Filter α}

/-- A real number `c` with `(1 + t) ^ 2 * c ≤ s + t ^ 2 * c` for all `t ≥ 0` is not positive. -/
private theorem nonpos_of_forall_sq_mul_le {c s : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ 2 * c ≤ s + t ^ 2 * c) : c ≤ 0 := by
  by_contra! hc
  have h1 := h (|s| / c) (by positivity)
  have h2 : (1 + |s| / c) ^ 2 * c = c + 2 * |s| + (|s| / c) ^ 2 * c := by field_simp; ring
  linarith [le_abs_self s, abs_nonneg s]

/-- The equation `e * v = v`, for a projection `e`, is preserved by weak-⋆ limits of bounded
nets. -/
private theorem mul_eq_of_tendsto (hP : P.IsPredual) [l.NeBot] {e : A} (he : IsStarProjection e)
    {v : α → A} {w : A} {r : ℝ} (hv : ∀ᶠ i in l, ‖v i‖ ≤ r ∧ e * v i = v i)
    (h : ∀ φ ∈ P, Tendsto (fun i ↦ φ (v i)) l (𝓝 (φ w))) : e * w = w := by
  set c := (1 - e) * w with hc
  have hec : e * c = 0 := by rw [hc, ← mul_assoc, he.isIdempotentElem.mul_one_sub_self, zero_mul]
  -- `v i` and `c` have orthogonal ranges.
  have h1 (t : ℝ) : ∀ᶠ i in l, ‖v i + (t : ℂ) • c‖ ≤ √(r ^ 2 + t ^ 2 * ‖c‖ ^ 2) := by
    filter_upwards [hv] with i ⟨hi, hei⟩
    have hvc : star (v i) * c = 0 := by
      rw [← hei, star_mul, he.isSelfAdjoint.star_eq, mul_assoc, hec, mul_zero]
    have hcv : star c * v i = 0 := by simpa using congrArg star hvc
    refine Real.le_sqrt_of_sq_le ?_
    have h2 : star (v i + (t : ℂ) • c) * (v i + (t : ℂ) • c) =
        star (v i) * v i + ((t ^ 2 : ℝ) : ℂ) • (star c * c) := by
      rw [Complex.ofReal_pow, sq, mul_smul]
      simp [add_mul, mul_add, hvc, hcv]
    rw [sq, ← CStarRing.norm_star_mul_self, h2]
    refine norm_add_le_of_le ?_ ?_
    · rw [CStarRing.norm_star_mul_self, ← sq]; gcongr
    · rw [norm_smul, CStarRing.norm_star_mul_self, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg t), ← sq]
  have h2 : ‖c‖ ^ 2 ≤ 0 := nonpos_of_forall_sq_mul_le (s := r ^ 2) fun t ht ↦ by
    have h3 : ‖w + (t : ℂ) • c‖ ≤ √(r ^ 2 + t ^ 2 * ‖c‖ ^ 2) :=
      hP.norm_le_of_tendsto (h1 t).frequently fun φ hφ ↦ by
        simpa using (h φ hφ).add_const (φ ((t : ℂ) • c))
    have h4 : (1 - e) * (w + (t : ℂ) • c) = ((1 + t : ℝ) : ℂ) • c := by
      rw [mul_add, mul_smul_comm, sub_mul 1 e c, hec, one_mul, sub_zero, ← hc]
      push_cast
      rw [add_smul, one_smul]
    have h5 : (1 + t) * ‖c‖ ≤ ‖w + (t : ℂ) • c‖ := by
      calc (1 + t) * ‖c‖ = ‖(1 - e) * (w + (t : ℂ) • c)‖ := by
            rw [h4, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ ‖w + (t : ℂ) • c‖ := (norm_mul_le _ _).trans <|
            mul_le_of_le_one_left (norm_nonneg _) he.one_sub.norm_le
    rw [← mul_pow, ← Real.sq_sqrt (show 0 ≤ r ^ 2 + t ^ 2 * ‖c‖ ^ 2 by positivity)]
    exact pow_le_pow_left₀ (by positivity) (h5.trans h3) 2
  have h3 : c = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h2.antisymm (sq_nonneg _)))
  rw [hc, sub_mul, one_mul, sub_eq_zero] at h3
  exact h3.symm

/-- Left multiplication by a projection preserves a predual. -/
private theorem comp_mul_mem_of_isStarProjection (hP : P.IsPredual) {e : A}
    (he : IsStarProjection e) {φ : StrongDual ℂ A} (hφ : φ ∈ P) :
    φ ∘L ContinuousLinearMap.mul ℂ A e ∈ P := by
  refine (mem_iff_forall_tendsto_zero hP.isClosed).2 fun l hl h ↦ ?_
  have hbd {p : A} (hp : IsStarProjection p) : ∀ᶠ x in l, ‖p * x‖ ≤ 1 ∧ p * (p * x) = p * x :=
    hl.mono fun x hx ↦ ⟨(norm_mul_le_of_le hp.norm_le hx).trans_eq (one_mul 1),
      by rw [← mul_assoc, hp.isIdempotentElem.eq]⟩
  suffices Tendsto (fun x ↦ φ (e * x)) l (𝓝 (φ 0)) from map_zero φ ▸ this
  refine hP.tendsto_nhds_of_unique_mapClusterPt ((hbd he).mono fun x hx ↦ hx.1) (fun w hw ↦ ?_) hφ
  obtain ⟨U, hU, hUw⟩ := mapClusterPt_iff_ultrafilter.1 hw
  have hUw (φ) (hφ : φ ∈ P) : Tendsto (fun x ↦ φ (e * x)) U (𝓝 (φ w)) :=
    tendsto_pi_nhds.1 hUw ⟨φ, hφ⟩
  -- `w` lies in the range of `e`, and `-w`, the limit of `(1 - e) * x`, in that of `1 - e`.
  have h1 : e * w = w := hP.mul_eq_of_tendsto he (hU (hbd he)) hUw
  have h2 : (1 - e) * -w = -w := hP.mul_eq_of_tendsto he.one_sub (hU (hbd he.one_sub))
    fun ψ hψ ↦ by simpa [sub_mul] using ((h ψ hψ).mono_left hU).sub (hUw ψ hψ)
  simpa [sub_mul, h1] using h2.symm

/-- **Left multiplication is weak-⋆ continuous**: a predual contains `x ↦ φ (a * x)` with `φ`. -/
theorem comp_mul_mem (hP : P.IsPredual) (a : A) {φ : StrongDual ℂ A} (hφ : φ ∈ P) :
    φ ∘L ContinuousLinearMap.mul ℂ A a ∈ P := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have := hP.wStarAlgebra
  -- The elements `a` for which this holds form a norm closed subspace that contains projections.
  let L : A →L[ℂ] StrongDual ℂ A := (ContinuousLinearMap.compL ℂ A A ℂ φ) ∘L
    ContinuousLinearMap.mul ℂ A
  have h : (span ℂ {p : A | IsStarProjection p}).topologicalClosure ≤ P.comap L.toLinearMap :=
    topologicalClosure_minimal _
      (span_le.2 fun p hp ↦ hP.comp_mul_mem_of_isStarProjection hp hφ)
      (hP.isClosed.preimage L.continuous)
  rw [CStarAlgebra.topologicalClosure_span_isStarProjection_eq_top fun e he hb ↦
    WStarAlgebra.exists_isLUB_of_directedOn (Set.range_nonempty e) he.directed_le.directedOn_range
      hb] at h
  exact h mem_top

/-- **Right multiplication is weak-⋆ continuous**: a predual contains `x ↦ φ (x * a)` with `φ`. -/
theorem comp_mul_flip_mem (hP : P.IsPredual) (a : A) {φ : StrongDual ℂ A} (hφ : φ ∈ P) :
    φ ∘L (ContinuousLinearMap.mul ℂ A).flip a ∈ P := by
  have h := hP.ofConv_star_mem (hP.comp_mul_mem (star a) (hP.ofConv_star_mem hφ))
  refine cast (congrArg (· ∈ P) (ContinuousLinearMap.ext fun x ↦ ?_)) h
  -- The value of the intrinsic star, by definition.
  change star (star (φ (star (star a * star x)))) = φ (x * a)
  rw [star_star, star_mul, star_star, star_star]

/-- Multiplication by a constant from the left preserves weak-⋆ limits. No bound on the net is
needed. -/
theorem tendsto_const_mul (hP : P.IsPredual) {v : α → A} {w : A}
    (h : ∀ φ ∈ P, Tendsto (fun i ↦ φ (v i)) l (𝓝 (φ w))) (a : A) {φ : StrongDual ℂ A} (hφ : φ ∈ P) :
    Tendsto (fun i ↦ φ (a * v i)) l (𝓝 (φ (a * w))) :=
  h _ (hP.comp_mul_mem a hφ)

/-- Multiplication by a constant from the right preserves weak-⋆ limits. No bound on the net is
needed. -/
theorem tendsto_mul_const (hP : P.IsPredual) {v : α → A} {w : A}
    (h : ∀ φ ∈ P, Tendsto (fun i ↦ φ (v i)) l (𝓝 (φ w))) (a : A) {φ : StrongDual ℂ A} (hφ : φ ∈ P) :
    Tendsto (fun i ↦ φ (v i * a)) l (𝓝 (φ (w * a))) :=
  h _ (hP.comp_mul_flip_mem a hφ)

/-- **The GNS representation of a functional in a predual is normal**: if `ω` is a positive
functional in `P`, then all matrix coefficients of its GNS representation belong to `P`. -/
theorem isNormalRepresentation_gns [PartialOrder A] [StarOrderedRing A]
    (hP : P.IsPredual) {ω : A →P[ℂ] ℂ} (hω : (ω : StrongDual ℂ A) ∈ P) :
    P.IsNormalRepresentation ω.toPositiveLinearMap.gnsNonUnitalStarAlgHom := by
  refine NonUnitalStarAlgHom.isNormalRepresentation_of_dense_span _ hP.isClosed
    (D := Set.range ω.toPositiveLinearMap.toGNS)
    (ω.toPositiveLinearMap.denseRange_toGNS.mono Submodule.subset_span) ?_
  rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
  refine ⟨_, hP.comp_mul_flip_mem c (hP.comp_mul_mem (star b) hω), fun a ↦ ?_⟩
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_toGNS, PositiveLinearMap.inner_toGNS]
  -- The values of the composites, by definition.
  rfl

end Submodule.IsPredual
