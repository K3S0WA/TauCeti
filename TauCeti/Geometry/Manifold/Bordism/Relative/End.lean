/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Relative.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Boundary.Collar.Existence
import TauCeti.Geometry.Manifold.Boundary.Collar.Extend
import TauCeti.Geometry.Manifold.Instances.HalfLine
import TauCeti.Geometry.Manifold.SmoothEmbedding.CodimensionZero
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.ProjIcc

/-!
# One end of a relative bordism, prepared for gluing

Let `W` be a relative bordism from `s` to `t`, which is to be glued along `s.M` to another one. The
corner of the glued manifold along `∂(s.M)` is not rounded but avoided: only the interior of `s.M`
is used for the gluing, and the result is cut out of an open manifold by a function. This file
constructs the function and the map to `X` on one side.

The data are a structure `TauCeti.RelBordism.GluingEnd`. It consists of a smooth function `f` on `W`
which on a collar of `∂W` is `1 - α - 16 d²`, for the depth `d` and a function `α` on `s.M` which
vanishes near `∂(s.M)`, continued by zero. The part `{f ≤ 0}` meets `∂W` in the interior of `s.M`
only, and `f⁻¹(0)` is a copy of `∂W` pushed into `W`, which goes back to `∂W` near the boundary of
`{α ≥ 1}`. The map to `X` is changed by a homotopy, such that the part of `f⁻¹(0)` over `s.M` goes
to `A`.

## Main definitions

* `TauCeti.RelBordism.endProfile`: the function `1 - a - 16 t²`, cut off to `-1` for `|t| ≥ 1 / 2`.
* `TauCeti.RelBordism.GluingEnd`: the data above.

## Main results

* `TauCeti.RelBordism.nonempty_gluingEnd`: they exist, for a function on `s.M` which detects a
  collar of the boundary and a homotopy which pushes this collar to the boundary.
-/

public noncomputable section

open Function Set Topology Manifold
open scoped Manifold ContDiff

universe u v

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

namespace RelBordism

/-! ### The profile -/

/-- The function `1 - a - 16 t²` of `t`, cut off to `-1` for `3 / 8 ≤ |t| ≤ 1 / 2`. -/
def endProfile (a t : ℝ) : ℝ :=
  -1 + (1 - Real.smoothTransition ((64 * t ^ 2 - 9) / 7)) * (2 - a - 16 * t ^ 2)

theorem endProfile_of_le (a : ℝ) {t : ℝ} (ht : |t| ≤ 3 / 8) :
    endProfile a t = 1 - a - 16 * t ^ 2 := by
  have : t ^ 2 ≤ (3 / 8) ^ 2 := sq_le_sq' (neg_le_of_abs_le ht) (le_of_abs_le ht)
  rw [endProfile, Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

theorem endProfile_of_ge (a : ℝ) {t : ℝ} (ht : 1 / 2 ≤ |t|) : endProfile a t = -1 := by
  have : (1 / 2) ^ 2 ≤ t ^ 2 := sq_abs t ▸ pow_le_pow_left₀ (by norm_num) ht 2
  rw [endProfile, Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem endProfile_neg (a t : ℝ) : endProfile a (-t) = endProfile a t := by simp [endProfile]

theorem endProfile_abs (a t : ℝ) : endProfile a |t| = endProfile a t := by simp [endProfile]

@[simp] theorem endProfile_zero (a : ℝ) : endProfile a 0 = 1 - a := by
  rw [endProfile_of_le a (by norm_num)]; ring

/-- A zero of the profile, for `0 ≤ a`, lies in the region without cut-off. -/
theorem le_of_endProfile_eq_zero {a t : ℝ} (ha : 0 ≤ a) (h : endProfile a t = 0) :
    |t| ≤ 1 / 4 ∧ a + 16 * t ^ 2 = 1 := by
  rcases le_or_gt |t| (3 / 8) with h' | h'
  · rw [endProfile_of_le a h'] at h
    exact ⟨abs_le_of_sq_le_sq (by linarith) (by norm_num), by linarith⟩
  · have h₀ : (3 / 8) ^ 2 < t ^ 2 := sq_abs t ▸ pow_lt_pow_left₀ h' (by norm_num) two_ne_zero
    have h₁ : (1 - Real.smoothTransition ((64 * t ^ 2 - 9) / 7)) * (2 - a - 16 * t ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (Real.smoothTransition.le_one _)) (by linarith)
    unfold endProfile at h
    linarith

/-- The profile is smooth in both variables. -/
theorem contDiff_endProfile : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ endProfile p.1 p.2 := by
  unfold endProfile
  fun_prop (disch := first | exact Real.smoothTransition.contDiff | norm_num)

/-- The point of depth `1 / 4` in the parameter space of a collar. -/
def depthQuarter : normalIioOpens 1 := (homeomorphNormalIioOpens 1).symm ⟨1 / 4, by norm_num⟩

@[simp] theorem val_zero_depthQuarter :
    (depthQuarter : EuclideanHalfSpace 1).val 0 = 1 / 4 :=
  val_zero_homeomorphNormalIioOpens_symm _

/-! ### Functions and maps on a collar -/

section Collar

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [T2Space W]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary W)] (C : SmoothCollar n ∞ W)

/-- The function `endProfile (a z) d` on the collar, extended by `-1`. -/
private theorem exists_end_function
    {a : ↥((𝓡∂ (n + 1)).boundary W) → ℝ} (ha : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ a) (ha0 : ∀ z, 0 ≤ a z) :
    ∃ f : W → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f ∧
      (∀ z q, f (C (z, q)) = endProfile (a z) ((q : EuclideanHalfSpace 1).val 0)) ∧
      (∀ w, f w = 0 → w ∈ range C) ∧
      ∀ w ∉ (𝓡∂ (n + 1)).boundary W, f w = 0 → IsRegularPoint (𝓡∂ (n + 1)) 𝓘(ℝ) f w := by
  let ψ (p : ↥((𝓡∂ (n + 1)).boundary W) × normalIioOpens 1) : ℝ :=
    endProfile (a p.1) ((p.2 : EuclideanHalfSpace 1).val 0)
  have hd : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      fun p : ↥((𝓡∂ (n + 1)).boundary W) × normalIioOpens 1 ↦
        (p.2 : EuclideanHalfSpace 1).val 0 :=
    contMDiff_val_zero.comp (contMDiff_subtypeVal.comp contMDiff_snd)
  have hψ : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ ψ :=
    ContMDiff.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (g := fun q : ℝ × ℝ ↦ endProfile q.1 q.2)
      (f := fun p : ↥((𝓡∂ (n + 1)).boundary W) × normalIioOpens 1 ↦
        (a p.1, (p.2 : EuclideanHalfSpace 1).val 0)) contDiff_endProfile.contMDiff
      (ContMDiff.prodMk_space (ha.comp contMDiff_fst) hd)
  have hf := C.contMDiff_extend hψ (contMDiff_const (c := (-1 : ℝ))) fun p hp ↦
    endProfile_of_ge _ (hp.trans (le_abs_self _))
  set f : W → ℝ := extend C ψ fun _ ↦ -1
  have hfC (p) : f (C p) = ψ p := C.injective.extend_apply _ _ p
  have hr (w) (h0 : f w = 0) : w ∈ range C := by
    by_contra h
    rw [show f w = -1 from extend_apply' _ _ _ h] at h0
    norm_num at h0
  refine ⟨f, hf, fun z q ↦ hfC (z, q), hr, fun w hw h0 ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hr w h0
  have hp := (le_of_endProfile_eq_zero (ha0 p.1) ((hfC p).symm.trans h0)).1
  have hp' : (p.2 : EuclideanHalfSpace 1).val 0 ≠ 0 := fun h ↦
    hw ((C.apply_mem_boundary_iff p).2
      (normalIioOpens_ext (by rw [h, val_zero_normalIioOpensZero])))
  refine C.isRegularPoint_of_comp_line (by simp) ((hf _).mdifferentiableAt (by simp))
    (φ := fun t ↦ 1 - a p.1 - 16 * t ^ 2)
    (φ' := -(16 * (2 * (p.2 : EuclideanHalfSpace 1).val 0))) ?_ (by simpa using hp') ?_
  · simpa using ((hasDerivAt_pow 2 ((p.2 : EuclideanHalfSpace 1).val 0)).const_mul
      16).const_sub (1 - a p.1)
  · filter_upwards [(SmoothCollar.continuous_val_zero_normalIioOpens.abs).continuousAt.eventually
      (Iio_mem_nhds (hp.trans_lt (by norm_num : (1 / 4 : ℝ) < 3 / 8)))] with q hq
    exact (hfC _).trans (endProfile_of_le _ (le_of_lt hq))

/-- A homotopy `S` of `∂W` which starts at the identity changes a map `F` on `W`, such that it
becomes `F ∘ S₁` on the points of the collar of depth at most `1 / 4`. -/
private theorem exists_end_map (F : C(W, X))
    (S : C(unitInterval × ↥((𝓡∂ (n + 1)).boundary W), ↥((𝓡∂ (n + 1)).boundary W)))
    (hS0 : ∀ z, S (0, z) = z) :
    ∃ F' : C(W, X), ∀ z (q : normalIioOpens 1), (q : EuclideanHalfSpace 1).val 0 ≤ 1 / 4 →
      F' (C (z, q)) = F (S (1, z)) := by
  -- at depth `t`, the homotopy is used at time `3 - 8 t` and the depth is changed to `4 t - 3 / 2`
  let κ (t : ℝ) : unitInterval := projIcc (0 : ℝ) 1 zero_le_one (3 - 8 * t)
  let lam (t : ℝ) : ℝ := max 0 (min t (4 * t - 3 / 2))
  have hlam (t : Ico (0 : ℝ) 1) : lam t ∈ Ico (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_lt one_pos ((min_le_left _ _).trans_lt t.property.2)⟩
  have hκ : Continuous κ := continuous_projIcc.comp (by fun_prop)
  have hl : Continuous lam := by fun_prop
  obtain ⟨Φ, hΦ, -⟩ := C.isCollar.exists_continuousMap_extend_id (Z := Unit) (r := 1 / 2)
    (by norm_num) ⟨fun p ↦ (S (κ p.2.2, p.2.1), ⟨_, hlam p.2.2⟩), by fun_prop⟩ fun _ p hp ↦ by
      have h₁ : κ p.2 = 0 := projIcc_of_le_left _ (by linarith)
      have h₂ : lam p.2 = p.2 := by
        simp only [lam]
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      exact Prod.ext (by simp [h₁, hS0]) (Subtype.ext h₂)
  refine ⟨F.comp (Φ.comp (.prodMk (.const W ()) (.id W))), fun z q hq ↦ congrArg F ?_⟩
  have h := hΦ () (z, homeomorphNormalIioOpens 1 q)
  rw [comp_apply, Prod.map_apply, id_eq, Homeomorph.symm_apply_apply] at h
  refine h.trans (.trans (congrArg C (Prod.ext ?_ ?_)) (C.apply_zero _))
  · have h₁ : κ ((q : EuclideanHalfSpace 1).val 0) = 1 := projIcc_of_right_le _ (by linarith)
    simp [h₁]
  · refine normalIioOpens_ext ?_
    have h₂ : lam ((q : EuclideanHalfSpace 1).val 0) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [h₂]

end Collar

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A : Set X} {s t : RelBordismCycle.{u} n X A}

/-- **An end of a relative bordism, prepared for gluing.** For a relative bordism `b` from `s` to
`t`, a function `α` on `s.M` and a map `r : s.M → s.M`, this is a collar of `∂W`, a smooth function
`f` and a map `F` on `W`. Near `s.M` the function `f` is a function of `α` and the depth, and `F`
is changed by `r`. Near `t.M`, the level `f⁻¹(0)` is a copy of `t.M` at depth `1 / 4`, and `F` is
the map of `t`. The rest of the level goes to `A`. -/
structure GluingEnd (b : RelBordism s t) (α : s.M → ℝ) (r : s.M → s.M) where
  /-- The collar of the boundary. -/
  collar : SmoothCollar n ∞ b.W
  /-- The function. -/
  f : b.W → ℝ
  /-- The map to `X`. -/
  F : C(b.W, X)
  contMDiff_f : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f
  f_collar_inl (y : s.M) (q : normalIioOpens 1) : f (collar (b.incl (.inl y), q)) =
    endProfile (α y) ((q : EuclideanHalfSpace 1).val 0)
  exists_of_f_nonpos (z : ↥((𝓡∂ (n + 1)).boundary b.W)) : f z ≤ 0 →
    ∃ y ∈ (borderedModel n).interior s.M, b.incl (.inl y) = z
  isRegularPoint_f : ∀ w ∉ (𝓡∂ (n + 1)).boundary b.W, f w = 0 →
    IsRegularPoint (𝓡∂ (n + 1)) 𝓘(ℝ) f w
  F_inl (y : s.M) : F (b.incl (.inl y)) = s.f (r y)
  f_collar_inr (y : t.M) : ∀ᶠ z in 𝓝 (b.incl (.inr y)), f (collar (z, depthQuarter)) = 0
  F_collar_inr (y : t.M) : F (collar (b.incl (.inr y), depthQuarter)) = t.f y
  F_mem (w : b.W) : f w = 0 → (∀ y, collar (b.incl (.inr y), depthQuarter) ≠ w) → F w ∈ A

/-- The function `α` and the homotopy `R` on the first end of a relative bordism, continued to the
boundary by zero and by the identity. -/
private theorem exists_extend_end (b : RelBordism s t) {α : s.M → ℝ}
    {R : C(unitInterval × s.M, s.M)} (hαs : ContMDiff (borderedModel n) 𝓘(ℝ) ∞ α)
    (hα0 : ∀ x, 0 ≤ α x) (hα : ∀ x ∈ (borderedModel n).boundary s.M, α =ᶠ[𝓝 x] 0)
    (hR0 : ∀ x, R (0, x) = x) (hRb : ∀ u, ∀ x ∈ (borderedModel n).boundary s.M, R (u, x) = x) :
    ∃ (a : ↥((𝓡∂ (n + 1)).boundary b.W) → ℝ)
      (S : C(unitInterval × ↥((𝓡∂ (n + 1)).boundary b.W), ↥((𝓡∂ (n + 1)).boundary b.W))),
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ a ∧ (∀ z, 0 ≤ a z) ∧ (∀ y, a (b.incl (.inl y)) = α y) ∧
      (∀ z ∉ (b.incl ∘ Sum.inl) '' (borderedModel n).interior s.M, a =ᶠ[𝓝 z] 0) ∧
      (∀ z, S (0, z) = z) ∧ (∀ y, S (1, b.incl (.inl y)) = b.incl (.inl (R (1, y)))) ∧
      ∀ z ∉ range (b.incl ∘ Sum.inl), S (1, z) = z := by
  have := isManifold_boundary (n := n) (k := ∞) b.W
  let ι : s.M → ↥((𝓡∂ (n + 1)).boundary b.W) := b.incl ∘ Sum.inl
  have hι : IsSmoothEmbedding (borderedModel n) (𝓡 n) ∞ ι := b.isSmoothEmbedding_incl_inl
  have haι (y) : extend ι α 0 (ι y) = α y := hι.isEmbedding.injective.extend_apply _ _ y
  have hSι (u y) : extend (Prod.map id ι) (ι ∘ R) Prod.snd (u, ι y) = ι (R (u, y)) :=
    (injective_id.prodMap hι.isEmbedding.injective).extend_apply _ _ (u, y)
  have hSn (u : unitInterval) (z) (hz : z ∉ range ι) :
      extend (Prod.map id ι) (ι ∘ R) Prod.snd (u, z) = z :=
    extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ hz ⟨p.2, congrArg Prod.snd hp⟩
  refine ⟨extend ι α 0, ⟨_, hι.continuous_extend_snd (by simp) rfl R hRb⟩,
    hι.contMDiff_extend_zero (by simp) rfl hαs hα, fun z ↦ ?_, haι,
    fun z hz ↦ hι.eventually_extend_eq_zero hα hz, fun z ↦ ?_, hSι 1, hSn 1⟩
  · by_cases h : z ∈ range ι
    · obtain ⟨y, rfl⟩ := h
      exact (haι y).symm ▸ hα0 y
    · rw [extend_apply' _ _ _ h, Pi.zero_apply]
  · by_cases h : z ∈ range ι
    · obtain ⟨y, rfl⟩ := h
      exact (hSι 0 y).trans (congrArg ι (hR0 y))
    · exact hSn 0 z h

/-- **Every relative bordism has a gluing end**, for a depth function `α` and a homotopy `R` which
pushes `{α ≤ 1}` to the boundary. -/
theorem nonempty_gluingEnd (b : RelBordism s t) {α : s.M → ℝ} {R : C(unitInterval × s.M, s.M)}
    (hαs : ContMDiff (borderedModel n) 𝓘(ℝ) ∞ α) (hα0 : ∀ x, 0 ≤ α x)
    (hα : ∀ x ∈ (borderedModel n).boundary s.M, α =ᶠ[𝓝 x] 0) (hR0 : ∀ x, R (0, x) = x)
    (hRb : ∀ u, ∀ x ∈ (borderedModel n).boundary s.M, R (u, x) = x)
    (hR1 : ∀ x, α x ≤ 1 → R (1, x) ∈ (borderedModel n).boundary s.M) :
    Nonempty (b.GluingEnd α fun y ↦ R (1, y)) := by
  have : CompactSpace ↥((𝓡∂ (n + 1)).boundary b.W) := isCompact_iff_compactSpace.1
    ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional b.W).isCompact
  obtain ⟨C⟩ := nonempty_smoothCollar (n := n) (M := b.W)
  obtain ⟨a, S, ha, ha0, haι, hev, hS0, hSι, hSn⟩ := b.exists_extend_end hαs hα0 hα hR0 hRb
  have han (z) (hz : z ∉ range (b.incl ∘ Sum.inl)) : a z = 0 :=
    (hev z (notMem_subset (image_subset_range _ _) hz)).self_of_nhds
  obtain ⟨f, hf, hfC, hfr, hreg⟩ := exists_end_function C ha ha0
  obtain ⟨F, hFC⟩ := exists_end_map C b.F S hS0
  have hnl (y : t.M) : b.incl (.inr y) ∉ range (b.incl ∘ Sum.inl) := fun ⟨x, hx⟩ ↦
    Sum.inl_ne_inr (b.isSmoothEmbedding_incl.isEmbedding.injective hx)
  refine ⟨{
    collar := C, f, F, contMDiff_f := hf, isRegularPoint_f := hreg
    f_collar_inl := fun y q ↦ (hfC _ _).trans (congrArg (endProfile · _) (haι y))
    exists_of_f_nonpos := fun z hz ↦ ?_
    F_inl := fun y ↦ ?_
    f_collar_inr := fun y ↦ ?_
    F_collar_inr := fun y ↦ ?_
    F_mem := fun w h0 hw ↦ ?_ }⟩
  · by_contra h
    rw [← C.apply_zero z, hfC, val_zero_normalIioOpensZero, endProfile_zero,
      (hev z h).self_of_nhds, Pi.zero_apply] at hz
    norm_num at hz
  · rw [← C.apply_zero (b.incl (.inl y)), hFC _ _ (by rw [val_zero_normalIioOpensZero]; norm_num)]
    exact (congrArg (fun z ↦ b.F (Subtype.val z)) (hSι y)).trans (b.F_inl _)
  · filter_upwards [hev _ fun ⟨x, _, h⟩ ↦ hnl y ⟨x, h⟩] with z hz
    rw [hfC, val_zero_depthQuarter, endProfile_of_le _ (by norm_num [abs_of_pos]), hz]
    norm_num
  · rw [hFC _ _ val_zero_depthQuarter.le, hSn _ (hnl y), b.F_inr]
  · obtain ⟨⟨z, q⟩, rfl⟩ := hfr w h0
    have hq0 := (q : EuclideanHalfSpace 1).property
    obtain ⟨hq, hq'⟩ := le_of_endProfile_eq_zero (ha0 z) ((hfC z q).symm.trans h0)
    rw [abs_of_nonneg hq0] at hq
    rw [hFC z q hq]
    by_cases hz : z ∈ range (b.incl ∘ Sum.inl)
    · obtain ⟨y, rfl⟩ := hz
      rw [comp_apply, hSι]
      refine mem_of_eq_of_mem (b.F_inl _) (s.mapsTo_boundary (hR1 y ?_))
      rw [comp_apply, haι] at hq'
      nlinarith [sq_nonneg ((q : EuclideanHalfSpace 1).val 0)]
    · rw [hSn _ hz]
      refine b.F_mem z ?_
      rintro ⟨x | y, rfl⟩
      · exact hz ⟨x, rfl⟩
      · refine hw y (congrArg (fun q ↦ C (_, q)) (normalIioOpens_ext ?_))
        rw [han _ hz] at hq'
        rw [val_zero_depthQuarter]
        nlinarith

end RelBordism

end TauCeti
