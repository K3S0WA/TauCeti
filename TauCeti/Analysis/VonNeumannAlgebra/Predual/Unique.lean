/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import TauCeti.Analysis.VonNeumannAlgebra.Predual
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.VonNeumannAlgebra.Predual.Mul
import TauCeti.Analysis.VonNeumannAlgebra.Predual.Order
import TauCeti.Analysis.VonNeumannAlgebra.Predual.Star
import TauCeti.Topology.MapClusterPt

/-!
# The predual of a W⋆-algebra is unique

Let `A` be a unital C⋆-algebra.

* A positive functional on `A` belongs to a given predual of `A` exactly when it is normal, that is,
  preserves least upper bounds of directed sets
  (`Submodule.IsPredual.mem_iff_upperScottContinuous`). Normality only refers to the order of `A`.
* Hence any two preduals of `A` are equal, as subspaces of the dual (`Submodule.IsPredual.unique`).
  The predual of a W⋆-algebra `A` is `WStarAlgebra.predual A`.
* Isometric isomorphisms preserve the predual
  (`Submodule.IsPredual.comp_linearIsometryEquiv_mem_iff`). In particular star isomorphisms are
  homeomorphisms for the weak-⋆ topologies (`Submodule.IsPredual.tendsto_starAlgEquiv_iff`).

The functionals in a predual are normal by `Submodule.IsPredual.tendsto_atTop_isLUB`. Conversely,
let `ω` be normal and `P` a predual, and call `t : A` *good* if `x ↦ ω (x * t)` lies in `P`. The aim
is that `1` is good.

* Below every positive `k ≠ 0` there is a good `t ≠ 0`
  (`exists_comp_mul_flip_mem_of_ne_zero`). For this choose a positive functional `ψ` in `P` with
  `ω k < c * ψ k`. By Zorn's lemma `ω ≤ c * ψ` holds below some nonzero `t ≤ k`. Let `q` be the
  square root of `t`. Then `|ω (x * q)| ^ 2 ≤ ‖ω‖ * ω (q * star x * x * q)`, which is at most
  `‖ω‖ * c * ψ (q * star x * x * q)`. So `x ↦ ω (x * q)` is a matrix coefficient of the GNS
  representation of `y ↦ ψ (q * y * q)`, and `q` is good, and so is `t = q * q`.
* As `ω` is normal, least upper bounds of chains of good positive contractions are good. By Zorn's
  lemma there is a maximal good positive contraction, and by the first step it is `1`.

Finally, by the Hahn–Banach theorem the positive functionals of a predual separate points. Since any
two preduals contain the same positive functionals, they define the same topology on the unit ball,
which is compact for both.

## References

* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971, §1.13, for the uniqueness of the predual.
  The two steps above, a comparison below a small element and then a maximal good element, are
  Sakai's. He uses projections and maximal abelian subalgebras; here positive elements and their
  square roots replace them.

Uniqueness of the predual and Sakai's characterization of the normal positive functionals were
formalized before in Jireh Loreaux's Lean project LeanOA (https://github.com/j-loreaux/LeanOA), in
`LeanOA/Ultraweak/UniquePredual.lean`.
-/

public section

open Filter Set Topology
open scoped ComplexOrder InnerProductSpace

namespace Submodule.IsPredual

variable {A : Type*} [CStarAlgebra A] {P Q : Submodule ℂ (StrongDual ℂ A)}

section Order

variable [PartialOrder A] [StarOrderedRing A] {ω ψ : A →P[ℂ] ℂ}

omit [StarOrderedRing A] in
private theorem re_nonneg (ω : A →P[ℂ] ℂ) {a : A} (ha : 0 ≤ a) : 0 ≤ (ω a).re :=
  (Complex.nonneg_iff.1 (ω.map_nonneg ha)).1

private theorem re_mono (ω : A →P[ℂ] ℂ) {a b : A} (h : a ≤ b) : (ω a).re ≤ (ω b).re := by
  simpa using re_nonneg ω (sub_nonneg.2 h)

omit [StarOrderedRing A] in
private theorem norm_eq_re (ω : A →P[ℂ] ℂ) {a : A} (ha : 0 ≤ a) : ‖ω a‖ = (ω a).re := by
  simpa using (congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (ω.map_nonneg ha))).symm

/-- The positive functionals in a predual are normal. -/
theorem upperScottContinuous (hP : P.IsPredual) (hω : (ω : StrongDual ℂ A) ∈ P) :
    UpperScottContinuous ω := by
  intro d hd hdir a ha
  have := hd.to_subtype
  have : IsDirectedOrder d := ⟨hdir.directed_val⟩
  have hv : Monotone (Subtype.val : d → A) := Subtype.val_monotone (· ∈ d)
  have h := _root_.isLUB_of_tendsto_atTop (ω.monotone'.comp hv)
    (hP.tendsto_atTop_isLUB hv (by simpa using ha) hω)
  rwa [range_comp, Subtype.range_coe] at h

/-- A normal functional takes values arbitrarily close to that at the least upper bound. -/
private theorem exists_re_sub_lt (hω : UpperScottContinuous ω) {s : Set A} (hs : s.Nonempty)
    (hd : DirectedOn (· ≤ ·) s) {a : A} (ha : IsLUB s a) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ s, (ω (a - x)).re < ε := by
  by_contra! h
  have h1 : ω a ≤ ω a - ε := (hω hs hd ha).2 <| forall_mem_image.2 fun x hx ↦ by
    have h2 := Complex.nonneg_iff.1 (ω.map_nonneg (sub_nonneg.2 (ha.1 hx)))
    have h3 := h x hx
    rw [map_sub, Complex.sub_re, Complex.sub_im] at h2
    rw [map_sub, Complex.sub_re] at h3
    rw [Complex.le_def]
    constructor
    · simp; linarith
    · simp; linarith
  have := (Complex.le_def.1 h1).1
  simp at this
  linarith

/-- **Local comparison of positive functionals.** If `ω k < c * ψ k` and `ψ` is normal, then
`ω ≤ c * ψ` below some nonzero `t ≤ k`. -/
private theorem exists_forall_re_le [WStarAlgebra A] (hψ : UpperScottContinuous ψ) {c : ℝ}
    {k : A} (h0 : 0 ≤ k) (hk : (ω k).re < c * (ψ k).re) :
    ∃ t, 0 ≤ t ∧ t ≤ k ∧ t ≠ 0 ∧ ∀ y, 0 ≤ y → y ≤ t → (ω y).re ≤ c * (ψ y).re := by
  have hc : 0 ≤ c := by
    by_contra! hc
    nlinarith [re_nonneg ω h0, re_nonneg ψ h0]
  -- Take a maximal `m ≤ k` with `c * ψ m ≤ ω m`, and `t = k - m`.
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ {h | 0 ≤ h ∧ h ≤ k ∧ c * (ψ h).re ≤ (ω h).re}
    (fun s hsS hs y hy ↦ by
      obtain ⟨h, hh⟩ := WStarAlgebra.exists_isLUB_of_directedOn ⟨y, hy⟩ hs.directedOn
        ⟨k, fun x hx ↦ (hsS hx).2.1⟩
      refine ⟨h, ⟨(hsS hy).1.trans (hh.1 hy), hh.2 fun x hx ↦ (hsS hx).2.1, ?_⟩,
        fun z hz ↦ hh.1 hz⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨x, hx, h2⟩ := exists_re_sub_lt hψ ⟨y, hy⟩ hs.directedOn hh
        (show 0 < ε / (c + 1) by positivity)
      have h3 := (hsS hx).2.2
      have h4 := re_mono ω (hh.1 hx)
      rw [map_sub, Complex.sub_re, lt_div_iff₀ (by positivity)] at h2
      have h5 := re_mono ψ (hh.1 hx)
      nlinarith) 0 ⟨le_rfl, h0, by simp⟩
  obtain ⟨⟨hm0, hmk, hmS⟩, hmax⟩ := hm
  refine ⟨k - m, sub_nonneg.2 hmk, sub_le_self _ hm0, fun h ↦ ?_, fun t ht0 ht ↦ ?_⟩
  · rw [sub_eq_zero.1 h] at hk
    exact absurd hk (not_lt.2 hmS)
  · by_contra! hcon
    have h2 := hmax ⟨add_nonneg hm0 ht0, by simpa [add_comm] using le_sub_iff_add_le.1 ht, by
      simp only [map_add, Complex.add_re, mul_add]
      linarith⟩ (le_add_of_nonneg_right ht0)
    have h3 : t = 0 := le_antisymm (by simpa using h2) ht0
    simp [h3] at hcon

/-- A functional that is bounded for the GNS seminorm of a positive functional in a predual belongs
to the predual. -/
private theorem mem_of_norm_le_norm_toGNS (hP : P.IsPredual) (hψ : (ψ : StrongDual ℂ A) ∈ P)
    {φ : StrongDual ℂ A} {K : ℝ} (h : ∀ x, ‖φ x‖ ≤ K * ‖ψ.toPositiveLinearMap.toGNS x‖) :
    φ ∈ P := by
  set f := ψ.toPositiveLinearMap
  let ℓ := φ.toLinearMap.extendOfNorm f.toGNS.toLinearMap
  obtain ⟨χ, hχ, hχf⟩ := isNormalRepresentation_iff.1 (hP.isNormalRepresentation_gns hψ)
    ((InnerProductSpace.toDual ℂ f.GNS).symm ℓ) f.gnsVector
  convert hχ
  ext x
  rw [hχf, InnerProductSpace.toDual_symm_apply, f.gnsVector_eq_toGNS_one,
    f.gnsNonUnitalStarAlgHom_apply_toGNS, mul_one]
  exact (φ.toLinearMap.extendOfNorm_eq f.denseRange_toGNS ⟨K, h⟩ x).symm

/-- If `ω ≤ c * ψ` below `t = q * q`, then `ω ≤ c * ψ` at the elements `|x * q| ^ 2`. -/
private theorem re_star_mul_self_le {c : ℝ} {t q x : A} (hq : IsSelfAdjoint q) (hqq : q * q = t)
    (hle : ∀ y, 0 ≤ y → y ≤ t → (ω y).re ≤ c * (ψ y).re) :
    (ω (star (x * q) * (x * q))).re ≤ c * (ψ (star (x * q) * (x * q))).re := by
  set y := star (x * q) * (x * q)
  have hn : 0 < ‖x‖ ^ 2 + 1 := by positivity
  -- A multiple of `y = q * (star x * x) * q` lies below `t`.
  have hyt : (‖x‖ ^ 2 + 1)⁻¹ • y ≤ t := by
    rw [inv_smul_le_iff_of_pos hn]
    calc y = star q * (star x * x) * q := by simp only [y, star_mul, mul_assoc]
      _ ≤ star q * algebraMap ℝ A (‖x‖ ^ 2 + 1) * q := by
        refine star_left_conjugate_le_conjugate ?_ q
        refine (IsSelfAdjoint.star_mul_self x).le_algebraMap_norm_self.trans (algebraMap_mono A ?_)
        rw [CStarRing.norm_star_mul_self, ← sq]
        linarith
      _ = (‖x‖ ^ 2 + 1) • t := by
        rw [hq.star_eq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hqq]
  have h := hle _ (smul_nonneg (inv_nonneg.2 hn.le) (star_mul_self_nonneg _)) hyt
  rw [← Complex.coe_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, mul_left_comm] at h
  exact le_of_mul_le_mul_left h (inv_pos.2 hn)

/-- If `ω ≤ c * ψ` below `t ≥ 0`, for a positive functional `ψ` in the predual, then `x ↦ ω (x * t)`
belongs to the predual. -/
private theorem comp_mul_flip_mem_of_forall_re_le (hP : P.IsPredual)
    (hψ : (ψ : StrongDual ℂ A) ∈ P) {c : ℝ} {t : A} (ht : 0 ≤ t)
    (hle : ∀ y, 0 ≤ y → y ≤ t → (ω y).re ≤ c * (ψ y).re) :
    (ω : StrongDual ℂ A) ∘L (ContinuousLinearMap.mul ℂ A).flip t ∈ P := by
  set q := CFC.sqrt t
  have hqq : q * q = t := CFC.sqrt_mul_sqrt_self t ht
  have hq : IsSelfAdjoint q := (CFC.sqrt_nonneg t).isSelfAdjoint
  -- The positive functional `y ↦ ψ (q * y * q)` belongs to `P`.
  let ψ' : A →P[ℂ] ℂ := .mk₀ (((ψ : StrongDual ℂ A) ∘L (ContinuousLinearMap.mul ℂ A).flip q) ∘L
    ContinuousLinearMap.mul ℂ A q) fun y hy ↦ ψ.map_nonneg <| by
      simpa [hq.star_eq] using star_left_conjugate_nonneg hy q
  have hψ' : (ψ' : StrongDual ℂ A) ∈ P := hP.comp_mul_mem q (hP.comp_mul_flip_mem q hψ)
  -- The value of `ψ'`, by definition.
  have hψ'q (y : A) : ψ' y = ψ (q * y * q) := rfl
  suffices (ω : StrongDual ℂ A) ∘L (ContinuousLinearMap.mul ℂ A).flip q ∈ P by
    convert hP.comp_mul_flip_mem q this using 1
    ext x
    simp [← hqq, mul_assoc]
  refine hP.mem_of_norm_le_norm_toGNS hψ' (K := √(‖(ω : StrongDual ℂ A)‖ * c)) fun x ↦ ?_
  have h1 := re_star_mul_self_le (x := x) hq hqq hle
  set y := star (x * q) * (x * q)
  have h2 : ‖ψ'.toPositiveLinearMap.toGNS x‖ ^ 2 = (ψ y).re := by
    have h3 := ψ'.toPositiveLinearMap.norm_toGNS_sq x
    rw [← Complex.ofReal_pow] at h3
    have h4 : ψ' (star x * x) = ψ y := by
      rw [hψ'q]; congr 1; simp only [y, star_mul, hq.star_eq, mul_assoc]
    rw [← h4]
    exact congrArg Complex.re h3
  have h3 := ω.norm_map_sq_le_opNorm_mul (x * q)
  rw [norm_eq_re ω (star_mul_self_nonneg _)] at h3
  rw [← Real.sqrt_sq (norm_nonneg (ψ'.toPositiveLinearMap.toGNS x)), h2,
    ← Real.sqrt_mul' _ (re_nonneg ψ (star_mul_self_nonneg _)), mul_assoc]
  exact Real.le_sqrt_of_sq_le (h3.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))

/-- Below every nonzero positive element `k` there is a nonzero `t` for which `x ↦ ω (x * t)`
belongs to a given predual. -/
private theorem exists_comp_mul_flip_mem_of_ne_zero (hP : P.IsPredual) (ω : A →P[ℂ] ℂ) {k : A}
    (h0 : 0 ≤ k) (hk : k ≠ 0) :
    ∃ t, 0 ≤ t ∧ t ≤ k ∧ t ≠ 0 ∧
      (ω : StrongDual ℂ A) ∘L (ContinuousLinearMap.mul ℂ A).flip t ∈ P := by
  have := hP.wStarAlgebra
  obtain ⟨ψ, hψ, hψk⟩ : ∃ ψ : A →P[ℂ] ℂ, (ψ : StrongDual ℂ A) ∈ P ∧ ψ k ≠ 0 := by
    by_contra! h
    exact hk (hP.eq_of_forall_positive_apply_eq fun ψ hψ ↦ by rw [h ψ hψ, map_zero])
  have hψk' : 0 < (ψ k).re := (Complex.pos_iff.1 ((ψ.map_nonneg h0).lt_of_ne' hψk)).1
  obtain ⟨t, ht0, htk, ht, hle⟩ := exists_forall_re_le (ω := ω) (hP.upperScottContinuous hψ)
    (c := (ω k).re / (ψ k).re + 1) h0
    (by rw [add_mul, div_mul_cancel₀ _ hψk'.ne']; linarith)
  exact ⟨t, ht0, htk, ht, hP.comp_mul_flip_mem_of_forall_re_le hψ ht0 hle⟩

/-- The least upper bound of a directed set of positive contractions `t` for which `x ↦ ω (x * t)`
belongs to a given predual has the same property. -/
private theorem comp_mul_flip_mem_of_isLUB (hP : P.IsPredual) (hω : UpperScottContinuous ω)
    {s : Set A} (hs : s.Nonempty) (hd : DirectedOn (· ≤ ·) s) {a : A} (ha : IsLUB s a)
    (hs1 : s ⊆ Icc 0 1)
    (h : ∀ t ∈ s, (ω : StrongDual ℂ A) ∘L (ContinuousLinearMap.mul ℂ A).flip t ∈ P) :
    (ω : StrongDual ℂ A) ∘L (ContinuousLinearMap.mul ℂ A).flip a ∈ P := by
  refine hP.isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  set N := ‖(ω : StrongDual ℂ A)‖
  obtain ⟨x, hx, hxa⟩ := exists_re_sub_lt hω hs hd ha
    (show 0 < (ε / 2) ^ 2 / (N + 1) by positivity)
  refine ⟨_, h x hx, (dist_eq_norm _ _).trans_lt (lt_of_le_of_lt ?_ (half_lt_self hε))⟩
  set d := a - x
  have hd0 : 0 ≤ d := sub_nonneg.2 (ha.1 hx)
  have hd1 : ‖d‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg d hd0).2 <|
    (sub_le_self a (hs1 hx).1).trans (ha.2 fun y hy ↦ (hs1 hy).2)
  -- By the Cauchy–Schwarz inequality, `|ω (y * d)| ^ 2 ≤ ‖ω‖ * ‖y‖ ^ 2 * ω d`.
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  have h1 : ‖ω (y * d)‖ ^ 2 ≤ ‖ω (y * star y)‖ * ‖ω (d * d)‖ := by
    simpa [hd0.isSelfAdjoint.star_eq] using PositiveLinearMap.norm_map_mul_star_sq_le ω y d
  have h2 : ‖ω (y * star y)‖ ≤ N * ‖y‖ ^ 2 := by
    simpa [CStarRing.norm_self_mul_star, sq] using
      (ω : StrongDual ℂ A).le_opNorm (y * star y)
  have h3 : ‖ω (d * d)‖ ≤ (ω d).re := by
    rw [norm_eq_re ω hd0.isSelfAdjoint.mul_self_nonneg]
    exact re_mono ω (CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hd0 hd1)
  have h4 : N * (ω d).re ≤ (ε / 2) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)] at hxa
    nlinarith [re_nonneg ω hd0, norm_nonneg (ω : StrongDual ℂ A)]
  have h5 : ‖ω (y * d)‖ ≤ ε / 2 * ‖y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc ‖ω (y * d)‖ ^ 2 ≤ N * ‖y‖ ^ 2 * (ω d).re := h1.trans (by gcongr)
      _ = N * (ω d).re * ‖y‖ ^ 2 := by ring
      _ ≤ (ε / 2 * ‖y‖) ^ 2 := by rw [mul_pow]; gcongr
  simpa [d, mul_sub] using h5

/-- **A positive functional belongs to a given predual if and only if it is normal.** The right side
does not mention the predual. -/
theorem mem_iff_upperScottContinuous (hP : P.IsPredual) :
    (ω : StrongDual ℂ A) ∈ P ↔ UpperScottContinuous ω := by
  refine ⟨hP.upperScottContinuous, fun hω ↦ ?_⟩
  have := hP.wStarAlgebra
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀
    {t | t ∈ Icc 0 1 ∧ (ω : StrongDual ℂ A) ∘L (ContinuousLinearMap.mul ℂ A).flip t ∈ P}
    (fun s hsS hs y hy ↦ by
      obtain ⟨h, hh⟩ := WStarAlgebra.exists_isLUB_of_directedOn ⟨y, hy⟩ hs.directedOn
        ⟨1, fun x hx ↦ (hsS hx).1.2⟩
      exact ⟨h, ⟨⟨(hsS hy).1.1.trans (hh.1 hy), hh.2 fun x hx ↦ (hsS hx).1.2⟩,
        hP.comp_mul_flip_mem_of_isLUB hω ⟨y, hy⟩ hs.directedOn hh (fun x hx ↦ (hsS hx).1)
          fun x hx ↦ (hsS hx).2⟩, fun z hz ↦ hh.1 hz⟩)
    0 ⟨⟨le_rfl, zero_le_one⟩, by simp⟩
  suffices m = 1 by
    have h := hm.prop.2
    rw [this] at h
    convert h
    ext x
    simp
  by_contra hne
  obtain ⟨t, ht0, ht1, ht, htP⟩ := hP.exists_comp_mul_flip_mem_of_ne_zero ω
    (sub_nonneg.2 hm.prop.1.2) (sub_ne_zero.2 (Ne.symm hne))
  have h1 := hm.le_of_ge ⟨⟨add_nonneg hm.prop.1.1 ht0, le_sub_iff_add_le'.1 ht1⟩, by
    simpa [ContinuousLinearMap.comp_add] using P.add_mem hm.prop.2 htP⟩ (le_add_of_nonneg_right ht0)
  exact ht (le_antisymm (by simpa using h1) ht0)

end Order

private theorem le (hP : P.IsPredual) (hQ : Q.IsPredual) : P ≤ Q := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  refine fun φ hφ ↦ (mem_iff_forall_tendsto_zero hQ.isClosed).2 fun l hl h ↦ ?_
  rw [← map_zero φ]
  -- A weak-⋆ cluster point for `P` is killed by the positive functionals, which `P` and `Q` share.
  refine hP.tendsto_nhds_of_unique_mapClusterPt hl (fun w hw ↦ ?_) hφ
  refine hP.eq_of_forall_positive_apply_eq fun ω hω ↦ ?_
  have h1 := h ω (hQ.mem_iff_upperScottContinuous.2 (hP.mem_iff_upperScottContinuous.1 hω))
  have : l.NeBot := (hw.neBot.mono inf_le_right).of_map
  have h2 := hw.continuousAt_comp (continuous_apply (⟨ω, hω⟩ : P)).continuousAt
  simpa using h1.mapClusterPt_iff_eq.1 h2

/-- **The predual of a C⋆-algebra is unique**, as a subspace of the dual. -/
theorem unique (hP : P.IsPredual) (hQ : Q.IsPredual) : P = Q :=
  (hP.le hQ).antisymm (hQ.le hP)

section Equiv

/-- Precomposition with an isometric isomorphism carries preduals to preduals. The isomorphism need
not respect the multiplication, nor its target have one. -/
theorem comp_linearIsometryEquiv_mem_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {R : Submodule ℂ (StrongDual ℂ V)} (hP : P.IsPredual) (hR : R.IsPredual) (e : A ≃ₗᵢ[ℂ] V)
    {φ : StrongDual ℂ V} : φ ∘L (e : A →L[ℂ] V) ∈ P ↔ φ ∈ R := by
  rw [hP.unique (hR.comap e), mem_comap]
  exact iff_of_eq (congrArg (· ∈ R) (ContinuousLinearMap.ext fun v ↦
    congrArg φ (e.apply_symm_apply v)))

/-- **Star isomorphisms are homeomorphisms for the weak-⋆ topologies**: a net converges weak-⋆ if
and only if its image under a star isomorphism does. -/
theorem tendsto_starAlgEquiv_iff {B : Type*} [CStarAlgebra B] {R : Submodule ℂ (StrongDual ℂ B)}
    (hP : P.IsPredual) (hR : R.IsPredual) (e : A ≃⋆ₐ[ℂ] B) {α : Type*} {l : Filter α} {v : α → A}
    {a : A} :
    (∀ φ ∈ R, Tendsto (fun i ↦ φ (e (v i))) l (𝓝 (φ (e a)))) ↔
      ∀ φ ∈ P, Tendsto (fun i ↦ φ (v i)) l (𝓝 (φ a)) := by
  refine ⟨fun h φ hφ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · simpa using h _ ((hR.comp_linearIsometryEquiv_mem_iff hP e.symm.toLinearIsometryEquiv).2 hφ)
  · simpa using h _ ((hP.comp_linearIsometryEquiv_mem_iff hR e.toLinearIsometryEquiv).2 hφ)

end Equiv

end Submodule.IsPredual

namespace WStarAlgebra

variable (A : Type*) [CStarAlgebra A] [WStarAlgebra A]

/-- The predual of a W⋆-algebra, as a subspace of its dual. By `Submodule.IsPredual.unique` it is
the only one. -/
noncomputable def predual : Submodule ℂ (StrongDual ℂ A) := (exists_isPredual A).choose

/-- `WStarAlgebra.predual A` is a predual of `A`. -/
theorem isPredual_predual : (predual A).IsPredual := (exists_isPredual A).choose_spec

variable {A} in
/-- A subspace of the dual of a W⋆-algebra is a predual exactly when it is
`WStarAlgebra.predual`. -/
theorem isPredual_iff {P : Submodule ℂ (StrongDual ℂ A)} : P.IsPredual ↔ P = predual A :=
  ⟨fun hP ↦ hP.unique (isPredual_predual A), fun h ↦ h ▸ isPredual_predual A⟩

end WStarAlgebra
