/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import TauCeti.Analysis.VonNeumannAlgebra.Predual
import TauCeti.Analysis.CStarAlgebra.State.Series
import TauCeti.Analysis.VonNeumannAlgebra.Predual.Star

/-!
# Jordan decomposition in a predual of a C⋆-algebra

Let `A` be a unital C⋆-algebra with a predual `P`, as a subspace of its dual. No representation of
`A` on a Hilbert space is used.

* A Hermitian functional `φ` in `P` is a difference `a - b` of positive functionals in `P`, with
  `‖a‖ + ‖b‖` arbitrarily close to `‖φ‖`
  (`Submodule.IsPredual.exists_positive_sub_eq_of_norm_lt`). So `‖φ‖` is the infimum of
  `‖a‖ + ‖b‖` over these decompositions (`Submodule.IsPredual.isGLB_norm_add_norm`).
* Every functional in `P` is a combination `a - b + i (c - d)` of four positive functionals in `P`
  (`Submodule.IsPredual.exists_four_positive`).

Let `C` be the set of differences `a - b` with `‖a‖ + ‖b‖ ≤ r`. Suppose that a Hermitian `φ` with
`‖φ‖ ≤ r` is not in the closure of `C`. Then the Hahn–Banach theorem gives a self-adjoint `h : A`
and a real number `u` with `ψ h ≤ u < φ h` for `ψ` in `C`. As positivity in `A` is detected by the
positive functionals in `P`, it follows that `-u / r ≤ h ≤ u / r`. So `φ h ≤ ‖φ‖ * (u / r) ≤ u`, a
contradiction. Hence such differences approximate `φ`, and summing the successive errors gives the
decomposition.

For the dual of `A` instead of `P`, the bound `‖φ‖` itself is attained; see
`ContinuousLinearMap.exists_sub_positiveContinuousLinearMap_of_map_star`.
-/

public section

open scoped ComplexOrder ComplexStarModule

namespace Submodule.IsPredual

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {P : Submodule ℂ (StrongDual ℂ A)}

/-- A self-adjoint element `h` has norm at most `u` when `|a h| ≤ u * ‖a‖` for all positive
functionals `a` in the predual. -/
private theorem norm_le_of_forall_positive (hP : P.IsPredual) {h : A} (hh : IsSelfAdjoint h)
    {u : ℝ} (hu : 0 ≤ u) (H : ∀ a : A →P[ℂ] ℂ, (a : StrongDual ℂ A) ∈ P →
      |(a h).re| ≤ u * ‖(a : StrongDual ℂ A)‖) : ‖h‖ ≤ u := by
  have hre (a : A →P[ℂ] ℂ) : a h = ((a h).re : ℂ) :=
    (Complex.conj_eq_iff_re.1 ((map_star a h).symm.trans (congrArg a hh.star_eq))).symm
  have hone (a : A →P[ℂ] ℂ) :
      a (algebraMap ℝ A u) = ((u * ‖(a : StrongDual ℂ A)‖ : ℝ) : ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul,
      ← a.ofReal_opNorm_eq_map_one, smul_eq_mul, Complex.ofReal_mul]
  have h1 : h ≤ algebraMap ℝ A u := sub_nonneg.1 <|
    hP.nonneg_iff_forall_positive.2 fun a ha ↦ by
      rw [map_sub, hone, hre, ← Complex.ofReal_sub, Complex.zero_le_real]
      linarith [abs_le.1 (H a ha)]
  have h2 : -algebraMap ℝ A u ≤ h := neg_le_iff_add_nonneg.2 <|
    hP.nonneg_iff_forall_positive.2 fun a ha ↦ by
      rw [map_add, hone, hre, ← Complex.ofReal_add, Complex.zero_le_real]
      linarith [abs_le.1 (H a ha)]
  have h3 := hh.norm_le_max_of_le_of_le h2 h1
  rw [norm_neg, max_self] at h3
  exact h3.trans <| (CStarAlgebra.norm_le_iff_le_algebraMap _ hu (algebraMap_nonneg A hu)).2 le_rfl

/-- The differences `a - b` of positive functionals in `P` with `‖a‖ + ‖b‖ ≤ r`. -/
private def differences (P : Submodule ℂ (StrongDual ℂ A)) (r : ℝ) : Set (StrongDual ℂ A) :=
  {c | ∃ a b : A →P[ℂ] ℂ, (a : StrongDual ℂ A) ∈ P ∧ (b : StrongDual ℂ A) ∈ P ∧
    ‖(a : StrongDual ℂ A)‖ + ‖(b : StrongDual ℂ A)‖ ≤ r ∧ c = a - b}

/-- Nonnegative combinations of positive functionals in `P`. -/
private theorem exists_eq_smul_add_smul {a b : A →P[ℂ] ℂ} (ha : (a : StrongDual ℂ A) ∈ P)
    (hb : (b : StrongDual ℂ A) ∈ P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ c : A →P[ℂ] ℂ, (c : StrongDual ℂ A) ∈ P ∧
      (c : StrongDual ℂ A) = (s : ℂ) • (a : StrongDual ℂ A) + (t : ℂ) • (b : StrongDual ℂ A) ∧
      ‖(c : StrongDual ℂ A)‖ ≤ s * ‖(a : StrongDual ℂ A)‖ + t * ‖(b : StrongDual ℂ A)‖ := by
  refine ⟨.mk₀ ((s : ℂ) • (a : StrongDual ℂ A) + (t : ℂ) • (b : StrongDual ℂ A)) fun x hx ↦
    _root_.add_nonneg (mul_nonneg (Complex.zero_le_real.2 hs) (a.map_nonneg hx))
      (mul_nonneg (Complex.zero_le_real.2 ht) (b.map_nonneg hx)),
    P.add_mem (P.smul_mem _ ha) (P.smul_mem _ hb),
    PositiveContinuousLinearMap.toContinuousLinearMap_mk₀ .., norm_add_le_of_le ?_ ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs]
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]

private theorem convex_differences (r : ℝ) : Convex ℝ (differences P r) := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩ _ ⟨a', b', ha', hb', hab', rfl⟩ s t hs ht hst
  obtain ⟨c, hc, hca, hcn⟩ := exists_eq_smul_add_smul ha ha' hs ht
  obtain ⟨d, hd, hdb, hdn⟩ := exists_eq_smul_add_smul hb hb' hs ht
  refine ⟨c, d, hc, hd, ?_, ?_⟩
  · refine (add_le_add hcn hdn).trans ?_
    linarith [mul_le_mul_of_nonneg_left hab hs, mul_le_mul_of_nonneg_left hab' ht,
      show s * r + t * r = r by rw [← add_mul, hst, one_mul]]
  · ext x
    simp [hca, hdb]
    ring

/-- A real number that bounds the real part of a functional on `differences P r` bounds it on all
positive functionals in `P`, up to scaling. -/
private theorem abs_re_le {r u : ℝ} (hr : 0 < r) {f : StrongDual ℂ (StrongDual ℂ A)}
    (hf : ∀ c ∈ differences P r, (f c).re ≤ u) {a : A →P[ℂ] ℂ} (ha : (a : StrongDual ℂ A) ∈ P) :
    |(f a).re| ≤ u / r * ‖(a : StrongDual ℂ A)‖ := by
  rcases (norm_nonneg (a : StrongDual ℂ A)).eq_or_lt' with h0 | h0
  · simp [norm_eq_zero.1 h0]
  set s := r / ‖(a : StrongDual ℂ A)‖
  have hs : 0 < s := by positivity
  obtain ⟨a', ha', h, hn⟩ := exists_eq_smul_add_smul ha P.zero_mem hs.le (b := 0) le_rfl
  replace hn : ‖(a' : StrongDual ℂ A)‖ ≤ r := by simpa [s, h0.ne'] using hn
  replace h : f a' = s * f a := by simp [h]
  have h1 := hf a' ⟨a', 0, ha', P.zero_mem, by simpa using hn, by simp⟩
  have h2 := hf (-a') ⟨0, a', P.zero_mem, ha', by simpa using hn, by simp⟩
  rw [map_neg, h, Complex.neg_re, Complex.re_ofReal_mul] at h2
  rw [h, Complex.re_ofReal_mul] at h1
  have h3 : s * |(f a).re| ≤ u := by
    rw [← abs_of_pos hs, ← abs_mul]
    exact abs_le.2 ⟨by linarith, h1⟩
  rwa [div_mul_eq_mul_div, le_div_iff₀ hr, ← div_le_iff₀ h0, mul_div_assoc, mul_comm]

/-- A Hermitian functional `φ` in `P` lies in the closure of the differences `a - b` with
`‖a‖ + ‖b‖ ≤ r`, for `‖φ‖ ≤ r`. -/
private theorem mem_closure_differences (hP : P.IsPredual) {φ : StrongDual ℂ A} (hφP : φ ∈ P)
    (hφ : ∀ x, φ (star x) = star (φ x)) {r : ℝ} (hr : 0 < r) (hφr : ‖φ‖ ≤ r) :
    φ ∈ closure (differences P r) := by
  by_contra hφC
  obtain ⟨f, u, hfC, hfφ⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (convex_differences r).closure isClosed_closure hφC
  replace hfC (c) (hc : c ∈ differences P r) : (f c).re ≤ u := (hfC c (subset_closure hc)).le
  -- On `P`, the functional `f` is evaluation at some `x : A`.
  set x := hP.linearIsometryEquiv.symm (f ∘L P.subtypeL)
  have hx {c : StrongDual ℂ A} (hc : c ∈ P) : f c = c x :=
    (hP.linearIsometryEquiv_symm_apply (f ∘L P.subtypeL) ⟨c, hc⟩).symm
  -- On Hermitian functionals, the real part of `f` is evaluation at `ℜ x`.
  have hre {c : StrongDual ℂ A} (hcP : c ∈ P) (hc : ∀ x, c (star x) = star (c x)) :
      (f c).re = (c (ℜ x)).re := by
    rw [hx hcP, realPart_apply_coe, ← Complex.coe_smul, map_smul, map_add, hc, smul_eq_mul,
      Complex.re_ofReal_mul]
    simp
    ring
  have hu : 0 ≤ u := by simpa using hfC 0 ⟨0, 0, by simp, by simp, by simpa using hr.le, by simp⟩
  have key : ‖(ℜ x : A)‖ ≤ u / r :=
    hP.norm_le_of_forall_positive (ℜ x).property (by positivity) fun a ha ↦ by
      have h := abs_re_le hr hfC ha
      rwa [hre ha (map_star a)] at h
  have h1 : (f φ).re ≤ u := by
    rw [hre hφP hφ]
    calc (φ (ℜ x)).re ≤ r * ‖(ℜ x : A)‖ := (Complex.re_le_norm _).trans (φ.le_of_opNorm_le hφr _)
      _ ≤ r * (u / r) := by gcongr
      _ = u := mul_div_cancel₀ u hr.ne'
  exact absurd hfφ (not_lt.2 h1)

/-- A Hermitian functional in `P` is approximated by differences `a - b` of positive functionals in
`P` with `‖a‖ + ‖b‖` close to its norm. -/
private theorem exists_norm_sub_sub_le (hP : P.IsPredual) {φ : StrongDual ℂ A} (hφP : φ ∈ P)
    (hφ : ∀ x, φ (star x) = star (φ x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : A →P[ℂ] ℂ, (a : StrongDual ℂ A) ∈ P ∧ (b : StrongDual ℂ A) ∈ P ∧
      ‖(a : StrongDual ℂ A)‖ + ‖(b : StrongDual ℂ A)‖ ≤ ‖φ‖ + ε ∧
      ‖φ - ((a : StrongDual ℂ A) - b)‖ ≤ ε := by
  obtain ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, h⟩ := Metric.mem_closure_iff.1
    (hP.mem_closure_differences hφP hφ (r := ‖φ‖ + ε) (by positivity)
      (le_add_of_nonneg_right hε.le)) ε hε
  exact ⟨a, b, ha, hb, hab, (dist_eq_norm φ _ ▸ h).le⟩

/-- **Jordan decomposition in the predual, with almost minimal norms.** A Hermitian functional `φ`
in a predual `P` is the difference of positive functionals `a` and `b` in `P` with `‖a‖ + ‖b‖`
arbitrarily close to `‖φ‖`. -/
theorem exists_positive_sub_eq_of_norm_lt (hP : P.IsPredual) {φ : StrongDual ℂ A} (hφP : φ ∈ P)
    (hφ : ∀ x, φ (star x) = star (φ x)) {r : ℝ} (hr : ‖φ‖ < r) :
    ∃ a b : A →P[ℂ] ℂ, (a : StrongDual ℂ A) ∈ P ∧ (b : StrongDual ℂ A) ∈ P ∧
      φ = (a : StrongDual ℂ A) - b ∧
      ‖(a : StrongDual ℂ A)‖ + ‖(b : StrongDual ℂ A)‖ < r := by
  let X := {ψ : StrongDual ℂ A // ψ ∈ P ∧ ∀ x, ψ (star x) = star (ψ x)}
  let δ (n : ℕ) : ℝ := (r - ‖φ‖) / 8 * (1 / 2) ^ n
  have hδ (n : ℕ) : 0 < δ n := by have := sub_pos.2 hr; positivity
  have hδs : HasSum δ ((r - ‖φ‖) / 8 * 2) := hasSum_geometric_two.mul_left _
  choose a b haP hbP hab hψ using fun (ψ : X) (n : ℕ) ↦
    hP.exists_norm_sub_sub_le ψ.property.1 ψ.property.2 (hδ n)
  -- The errors of successive approximations.
  let ψ : ℕ → X := Nat.rec ⟨φ, hφP, hφ⟩ fun n ψ ↦ ⟨ψ.val - ((a ψ n : StrongDual ℂ A) - b ψ n),
    P.sub_mem ψ.property.1 (P.sub_mem (haP ψ n) (hbP ψ n)), fun x ↦ by
      simp [ψ.property.2, map_star]⟩
  have hψn (n : ℕ) : ‖(ψ (n + 1)).val‖ ≤ δ n := hψ (ψ n) n
  have hψs' : Summable fun n ↦ ‖(ψ (n + 1)).val‖ := .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hψn
    hδs.summable
  have hψs : Summable fun n ↦ ‖(ψ n).val‖ := (summable_nat_add_iff 1).1 hψs'
  have hψ0 : ∑' n, ‖(ψ n).val‖ ≤ ‖φ‖ + (r - ‖φ‖) / 8 * 2 := by
    rw [hψs.tsum_eq_zero_add]
    exact add_le_add le_rfl (hasSum_le hψn hψs'.hasSum hδs)
  let α (n : ℕ) := a (ψ n) n
  let β (n : ℕ) := b (ψ n) n
  have hαβ : Summable fun n ↦ ‖(ψ n).val‖ + δ n := hψs.add hδs.summable
  have hα : Summable fun n ↦ (α n : StrongDual ℂ A) := .of_norm_bounded hαβ fun n ↦
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hab (ψ n) n)
  have hβ : Summable fun n ↦ (β n : StrongDual ℂ A) := .of_norm_bounded hαβ fun n ↦
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hab (ψ n) n)
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, ((α n : StrongDual ℂ A) - β n) = φ - (ψ N).val := by
    induction N with
    | zero => simp [ψ]
    | succ N ih => rw [Finset.sum_range_succ, ih]; exact sub_add _ _ _
  refine ⟨.tsum α, .tsum β, ?_, ?_, ?_, ?_⟩
  · exact PositiveContinuousLinearMap.toContinuousLinearMap_tsum α ▸ hP.isClosed.mem_of_tendsto
      hα.hasSum (.of_forall fun s ↦ sum_mem fun n _ ↦ haP _ n)
  · exact PositiveContinuousLinearMap.toContinuousLinearMap_tsum β ▸ hP.isClosed.mem_of_tendsto
      hβ.hasSum (.of_forall fun s ↦ sum_mem fun n _ ↦ hbP _ n)
  · rw [PositiveContinuousLinearMap.toContinuousLinearMap_tsum,
      PositiveContinuousLinearMap.toContinuousLinearMap_tsum]
    refine tendsto_nhds_unique ?_ (hα.hasSum.sub hβ.hasSum).tendsto_sum_nat
    simp_rw [hsum]
    simpa using tendsto_const_nhds.sub (tendsto_zero_iff_norm_tendsto_zero.2
      hψs.tendsto_atTop_zero)
  · have h := (PositiveContinuousLinearMap.hasSum_opNorm_tsum hα).add
      (PositiveContinuousLinearMap.hasSum_opNorm_tsum hβ)
    refine (hasSum_le (fun n ↦ hab (ψ n) n) h (hψs.hasSum.add hδs)).trans_lt ?_
    linarith

/-- **The norm of a Hermitian functional in a predual** is the infimum of `‖a‖ + ‖b‖` over its
decompositions `a - b` into positive functionals in the predual. -/
theorem isGLB_norm_add_norm (hP : P.IsPredual) {φ : StrongDual ℂ A} (hφP : φ ∈ P)
    (hφ : ∀ x, φ (star x) = star (φ x)) :
    IsGLB {r | ∃ a b : A →P[ℂ] ℂ, (a : StrongDual ℂ A) ∈ P ∧ (b : StrongDual ℂ A) ∈ P ∧
      φ = (a : StrongDual ℂ A) - b ∧
      r = ‖(a : StrongDual ℂ A)‖ + ‖(b : StrongDual ℂ A)‖} ‖φ‖ := by
  refine ⟨?_, fun s hs ↦ le_of_forall_gt fun r hr ↦ ?_⟩
  · rintro _ ⟨a, b, -, -, rfl, rfl⟩
    exact norm_sub_le _ _
  · obtain ⟨a, b, ha, hb, hab, hlt⟩ := hP.exists_positive_sub_eq_of_norm_lt hφP hφ hr
    exact (hs ⟨a, b, ha, hb, hab, rfl⟩).trans_lt hlt

/-- **Four positive functionals.** Every functional in a predual `P` is a combination
`a - b + i (c - d)` of positive functionals in `P`. -/
theorem exists_four_positive (hP : P.IsPredual) {φ : StrongDual ℂ A} (hφ : φ ∈ P) :
    ∃ a b c d : A →P[ℂ] ℂ, (a : StrongDual ℂ A) ∈ P ∧ (b : StrongDual ℂ A) ∈ P ∧
      (c : StrongDual ℂ A) ∈ P ∧ (d : StrongDual ℂ A) ∈ P ∧
      φ = (a : StrongDual ℂ A) - b + Complex.I • ((c : StrongDual ℂ A) - d) := by
  let c : WithConv (StrongDual ℂ A) := WithConv.toConv φ
  have hs : (star c).ofConv ∈ P := hP.ofConv_star_mem hφ
  have hR : (ℜ c : WithConv (StrongDual ℂ A)).ofConv ∈ P := by
    rw [realPart_apply_coe]
    exact (P.restrictScalars ℝ).smul_mem _ (P.add_mem hφ hs)
  have hI : (ℑ c : WithConv (StrongDual ℂ A)).ofConv ∈ P := by
    rw [imaginaryPart_apply_coe]
    exact P.smul_mem _ ((P.restrictScalars ℝ).smul_mem _ (P.sub_mem hφ hs))
  obtain ⟨a, b, ha, hb, hab, -⟩ := hP.exists_positive_sub_eq_of_norm_lt hR
    ((ContinuousLinearMap.IntrinsicStar.isSelfAdjoint_iff_map_star _).1 (ℜ c).property)
    (lt_add_one _)
  obtain ⟨a', b', ha', hb', hab', -⟩ := hP.exists_positive_sub_eq_of_norm_lt hI
    ((ContinuousLinearMap.IntrinsicStar.isSelfAdjoint_iff_map_star _).1 (ℑ c).property)
    (lt_add_one _)
  refine ⟨a, b, a', b', ha, hb, ha', hb', ?_⟩
  rw [← hab, ← hab']
  exact congrArg WithConv.ofConv (realPart_add_I_smul_imaginaryPart c).symm

end Submodule.IsPredual
