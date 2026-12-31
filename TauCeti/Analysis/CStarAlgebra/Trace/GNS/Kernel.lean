/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.GNS.Basic
public import TauCeti.Analysis.CStarAlgebra.Trace.LowerSemicontinuous
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Analysis.CStarAlgebra.Trace.GNS.LowerSemicontinuous

/-!
# The kernel of the GNS representation of a trace

Let `τ` be a trace on a C⋆-algebra `B` (`TauCeti.IsTrace`), possibly unbounded, with class map
`Λ_τ : 𝔫_τ → H_τ` and GNS representation `π_τ`. If `τ(a⋆a) = 0`, then `π_τ(a) = 0`
(`TauCeti.IsTrace.gnsNonUnitalStarAlgHom_apply_eq_zero`). This file proves converses.

* If `τ` is lower semicontinuous, then `π_τ(x) = 0` iff `Λ_τ(x) = 0`, for `x ∈ 𝔫_τ`.
* If `τ` is lower semicontinuous and semifinite, the kernel of `π_τ` is `{a : τ(a⋆a) = 0}`.
* If `τ` is semifinite, `π_τ` is injective iff `τ` is faithful.

Semifiniteness is needed in the last two: on a nonzero C⋆-algebra, the trace that is `∞` at every
nonzero positive element is faithful and lower semicontinuous, and its GNS space is zero. Lower
semicontinuity is needed in the first two: for the trace `τ(f) = lim f(t) / t` on `C₀((0, 1])`, the
limit taken along an ultrafilter at `0`, the representation `π_τ` is zero, while `Λ_τ(t ↦ √t)` is
not.

## Main results

* `TauCeti.IsTrace.gnsNonUnitalStarAlgHom_apply_eq_zero_iff_toGNS_eq_zero`: on `𝔫_τ`.
* `TauCeti.IsTrace.gnsNonUnitalStarAlgHom_apply_eq_zero_iff`: the kernel of `π_τ`.
* `TauCeti.IsTrace.injective_gnsNonUnitalStarAlgHom_iff`: faithfulness.

## References

* Jacques Dixmier, *Traces sur les C*-algèbres*, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262. Chapitre I, pp. 229–233.
-/

public section

open scoped CStarAlgebra ENNReal InnerProductSpace

namespace TauCeti.IsTrace

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞}

/-- An element `a` with `τ(a⋆a) = 0` acts as zero on the GNS space. -/
theorem gnsNonUnitalStarAlgHom_apply_eq_zero (hτ : IsTrace τ) {a : B} (ha : τ (star a * a) = 0) :
    hτ.gnsNonUnitalStarAlgHom a = 0 := by
  have ham : a ∈ sqIntegrable τ := by simp [mem_sqIntegrable, ha]
  let a' : hτ.sqIntegrableSubmodule := ⟨a, hτ.mem_sqIntegrableSubmodule.2 ham⟩
  refine hτ.gns_continuousLinearMap_ext fun y ↦ ?_
  -- `π_τ(a) Λ_τ(y) = Λ_τ(a y)` is the image of `Λ_τ(a) = 0` under the right action of `y`.
  have h := hτ.gnsRightNonUnitalStarAlgHom_apply_toGNS (MulOpposite.op (y : B)) a'
  have h0 : hτ.toGNS a' = 0 := (hτ.toGNS_eq_zero_iff a').2 ha
  rw [h0, (hτ.gnsRightNonUnitalStarAlgHom _).map_zero] at h
  rw [gnsNonUnitalStarAlgHom_apply_toGNS, zero_apply]
  exact h.symm

/-- For a lower semicontinuous trace, an element of `𝔫_τ` acts as zero on the GNS space iff its
class is zero. -/
theorem gnsNonUnitalStarAlgHom_apply_eq_zero_iff_toGNS_eq_zero (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) (x : hτ.sqIntegrableSubmodule) :
    hτ.gnsNonUnitalStarAlgHom x = 0 ↔ hτ.toGNS x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦
    hτ.gnsNonUnitalStarAlgHom_apply_eq_zero ((hτ.toGNS_eq_zero_iff x).1 h)⟩
  -- The vectors `π_τ(y) Λ_τ(z)` are dense, and `Λ_τ(x)` is orthogonal to them.
  have hd := hτ.denseRange_gnsNonUnitalStarAlgHom_apply_toGNS hlsc
  refine hd.eq_zero_of_inner_left ℂ fun ⟨y, z⟩ ↦ ?_
  have hx : hτ.gnsNonUnitalStarAlgHom (star (x : B)) = 0 := by rw [map_star, h, star_zero]
  have hy : hτ.gnsNonUnitalStarAlgHom (star (y : B)) (hτ.toGNS x) = 0 := by
    have hJ := hτ.gnsConj_apply_toGNS ⟨star (x : B) * y, hτ.mem_sqIntegrableSubmodule.2
      (hτ.mul_mem_sqIntegrable_left _ (hτ.coe_mem_sqIntegrable y))⟩
    rw [← gnsNonUnitalStarAlgHom_apply_toGNS, hx, zero_apply, hτ.gnsConj.map_zero] at hJ
    rw [gnsNonUnitalStarAlgHom_apply_toGNS]
    simpa using hJ.symm
  rw [map_star, ContinuousLinearMap.star_eq_adjoint] at hy
  rw [← ContinuousLinearMap.adjoint_inner_left, hy, inner_zero_left]

/-- If `π_τ(a) = 0`, then `π_τ(b) = 0` for every `b` with `b⋆b ≤ a⋆a`. -/
private theorem gnsNonUnitalStarAlgHom_apply_eq_zero_of_le (hτ : IsTrace τ) {a b : B}
    (ha : hτ.gnsNonUnitalStarAlgHom a = 0) (hba : star b * b ≤ star a * a) :
    hτ.gnsNonUnitalStarAlgHom b = 0 := by
  have h : star (hτ.gnsNonUnitalStarAlgHom b) * hτ.gnsNonUnitalStarAlgHom b ≤ 0 := by
    simpa only [map_mul, map_star, ha, mul_zero] using
      OrderHomClass.mono hτ.gnsNonUnitalStarAlgHom hba
  exact star_mul_self_eq_zero.1 (h.antisymm (star_mul_self_nonneg _))

/-- For a semifinite trace, `τ(a⋆a) = 0` for all `a` with `π_τ(a) = 0`, if this holds for those
in `𝔫_τ`. -/
private theorem map_star_mul_self_eq_zero_of_forall_mem (hτ : IsTrace τ) (hs : IsSemifinite τ)
    (h : ∀ b ∈ sqIntegrable τ, hτ.gnsNonUnitalStarAlgHom b = 0 → τ (star b * b) = 0) {a : B}
    (ha : hτ.gnsNonUnitalStarAlgHom a = 0) : τ (star a * a) = 0 := by
  rw [isSemifinite_iff.1 hs (star_mul_self_nonneg a)]
  refine le_antisymm (iSup₂_le fun y hy ↦ ?_) zero_le
  obtain ⟨b, hb, rfl⟩ := exists_eq_star_mul_self_of_mem_finitePart
    (mem_finitePart.2 ⟨hy.1, hy.2.2⟩)
  exact (h b hb (hτ.gnsNonUnitalStarAlgHom_apply_eq_zero_of_le ha hy.2.1)).le

/-- **The kernel of the GNS representation** of a semifinite lower semicontinuous trace:
`π_τ(a) = 0` iff `τ(a⋆a) = 0`. -/
theorem gnsNonUnitalStarAlgHom_apply_eq_zero_iff (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) (hs : IsSemifinite τ) {a : B} :
    hτ.gnsNonUnitalStarAlgHom a = 0 ↔ τ (star a * a) = 0 := by
  refine ⟨hτ.map_star_mul_self_eq_zero_of_forall_mem hs fun b hb h ↦ ?_,
    hτ.gnsNonUnitalStarAlgHom_apply_eq_zero⟩
  let b' : hτ.sqIntegrableSubmodule := ⟨b, hτ.mem_sqIntegrableSubmodule.2 hb⟩
  exact (hτ.toGNS_eq_zero_iff b').1
    ((hτ.gnsNonUnitalStarAlgHom_apply_eq_zero_iff_toGNS_eq_zero hlsc b').1 h)

/-- The GNS representation of a semifinite trace is injective iff the trace is faithful. -/
theorem injective_gnsNonUnitalStarAlgHom_iff (hτ : IsTrace τ) (hs : IsSemifinite τ) :
    Function.Injective hτ.gnsNonUnitalStarAlgHom ↔ IsFaithful τ := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h ↦ isFaithful_iff.2 fun x hx h0 ↦ ?_, fun h a ha ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
    rw [h b (hτ.gnsNonUnitalStarAlgHom_apply_eq_zero h0), mul_zero]
  · refine star_mul_self_eq_zero.1 (h.eq_zero (star_mul_self_nonneg a) <|
      hτ.map_star_mul_self_eq_zero_of_forall_mem hs (fun b hb hb₀ ↦ ?_) ha)
    -- `π_τ(b) Λ_τ(b⋆) = Λ_τ(b b⋆)` is zero, so `b b⋆ = 0` as `τ` is faithful.
    let c : hτ.sqIntegrableSubmodule :=
      ⟨star b, hτ.mem_sqIntegrableSubmodule.2 (hτ.star_mem_sqIntegrable hb)⟩
    have hc := hτ.gnsNonUnitalStarAlgHom_apply_toGNS b c
    rw [hb₀, zero_apply, eq_comm, toGNS_eq_zero_iff] at hc
    have hbb := star_mul_self_eq_zero.1 (h.eq_zero (star_mul_self_nonneg _) hc)
    rw [mul_star_self_eq_zero.1 hbb]
    simp [hτ.map_zero]

end TauCeti.IsTrace
