/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Analysis.Normed.Module.Ball
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A bounded smooth-ball exterior by canonical bounded-image transport

Given an equal-dimensional smooth embedding `e` of an open Euclidean ball of radius `R > 1`,
this module constructs the manifold-with-boundary atlas on the literal complement of `e`'s
open unit-ball image. The explicit full-space parametrization is the composition of `e` with
Mathlib's radial homeomorphism `OpenPartialHomeomorph.univBall 0 R`, bundled with its actual
bounded open-ball codomain. No extension of `e` is assumed.

The parameter radius `unitBallParameter R = (√(R ^ 2 - 1))⁻¹` has exactly the actual unit ball
and unit sphere as its images. These formulas identify the generic full-space ball exterior
with the literal bounded target. Dependent transport across that set equality gives the atlas,
its interior and boundary, the smooth-manifold theorem, and smoothness of subtype inclusion.
The selected generic bicollar is also identified with the direct bounded reparametrized
composition. Its nonnegative half is exactly the actual annulus with radii `1 ≤ r < R`.
-/

public section
noncomputable section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

/-- The open metric ball as an open subtype; this is the actual bounded source. -/
def openBall {E : Type*} [PseudoMetricSpace E] (c : E) (r : ℝ) : Opens E :=
  ⟨ball c r, isOpen_ball⟩

@[simp] theorem coe_openBall {E : Type*} [PseudoMetricSpace E] (c : E) (r : ℝ) :
    (openBall c r : Set E) = ball c r := by
  rw [openBall, Opens.coe_mk]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mathlib's radial parametrization with its literal bounded open-ball codomain. -/
def univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) (x : E) : openBall c r :=
  ⟨OpenPartialHomeomorph.univBall c r x, by
    rw [← SetLike.mem_coe, coe_openBall, ← OpenPartialHomeomorph.univBall_target c hr]
    exact (OpenPartialHomeomorph.univBall c r).map_source (by
      rw [OpenPartialHomeomorph.univBall_source c r]; exact mem_univ x)⟩

@[simp] theorem coe_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) (x : E) :
    (univBallToOpenBall c hr x : E) = OpenPartialHomeomorph.univBall c r x := by
  rw [univBallToOpenBall]

/-- The radial parametrization covers its literal open-ball codomain. -/
theorem surjective_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) :
    Function.Surjective (univBallToOpenBall c hr) := by
  intro z
  have hz : (z : E) ∈ (openBall c r : Set E) := z.property
  refine ⟨(OpenPartialHomeomorph.univBall c r).symm z, Subtype.ext ?_⟩
  rw [coe_univBallToOpenBall]
  exact (OpenPartialHomeomorph.univBall c r).right_inv (by
    rw [OpenPartialHomeomorph.univBall_target c hr, ← coe_openBall]
    exact hz)

/-- The parameter sphere mapped to the unit sphere by `univBall 0 R`. -/
def unitBallParameter (R : ℝ) : ℝ := (√(R ^ 2 - 1))⁻¹

/-- The parameter radius is positive when the bounded source has nonzero radial room. -/
theorem unitBallParameter_pos {R : ℝ} (hR : 1 < R) : 0 < unitBallParameter R := by
  rw [unitBallParameter]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))

private theorem unitBallParameter_mul_sqrt_aux {R : ℝ} (hR : 1 < R) :
    unitBallParameter R * √(R ^ 2 - 1) = 1 := by
  have hk : 0 < R ^ 2 - 1 := by
    have h₁ : 0 < R - 1 := sub_pos.mpr hR
    have h₂ : 0 < R + 1 := by linarith
    nlinarith [mul_pos h₁ h₂]
  have hD : 0 < √(R ^ 2 - 1) := Real.sqrt_pos.mpr hk
  simpa only [unitBallParameter] using inv_mul_cancel₀ hD.ne'

private theorem unitBallParameter_sq_mul_aux {R : ℝ} (hR : 1 < R) :
    (unitBallParameter R) ^ 2 * (R ^ 2 - 1) = 1 := by
  have hk : 0 < R ^ 2 - 1 := by
    have h₁ : 0 < R - 1 := sub_pos.mpr hR
    have h₂ : 0 < R + 1 := by linarith
    nlinarith [mul_pos h₁ h₂]
  calc
    (unitBallParameter R) ^ 2 * (R ^ 2 - 1) =
        (unitBallParameter R) ^ 2 * (√(R ^ 2 - 1)) ^ 2 := by
      rw [Real.sq_sqrt hk.le]
    _ = (unitBallParameter R * √(R ^ 2 - 1)) ^ 2 := by
      rw [mul_pow]
    _ = 1 := by rw [unitBallParameter_mul_sqrt_aux hR, one_pow]

/-- `univBall 0 R` rescales norms by `s ↦ R * s / √(1+s²)`. -/
theorem norm_coe_univBallToOpenBall {R : ℝ} (hR : 0 < R) (x : E) :
    ‖(univBallToOpenBall 0 hR x : E)‖ = R * ‖x‖ / √(1 + ‖x‖ ^ 2) := by
  have hsum : 0 < 1 + ‖x‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)
  have hs : 0 < √(1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hsum
  have hRdiv : 0 ≤ R / √(1 + ‖x‖ ^ 2) := div_nonneg hR.le hs.le
  rw [coe_univBallToOpenBall, OpenPartialHomeomorph.univBall_apply hR]
  simp only [vadd_eq_add, add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hRdiv]
  ring

/-- The parameter ball corresponds exactly to the actual open unit ball. -/
theorem norm_univBallToOpenBall_lt_one_iff {R : ℝ} (hR : 1 < R) (x : E) :
    ‖(univBallToOpenBall 0 (zero_lt_one.trans hR) x : E)‖ < 1 ↔
      ‖x‖ < unitBallParameter R := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hk : 0 < R ^ 2 - 1 := by
    have h₁ : 0 < R - 1 := sub_pos.mpr hR
    have h₂ : 0 < R + 1 := by linarith
    nlinarith [mul_pos h₁ h₂]
  have hsum : 0 < 1 + ‖x‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)
  have hs : 0 < √(1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hsum
  have ha : 0 < unitBallParameter R := unitBallParameter_pos hR
  have hscale := unitBallParameter_sq_mul_aux hR
  rw [norm_coe_univBallToOpenBall hR0, div_lt_one hs,
    Real.lt_sqrt (mul_nonneg hR0.le (norm_nonneg x)),
    ← sq_lt_sq₀ (norm_nonneg x) ha.le]
  constructor
  · intro h
    by_contra hn
    have hle : (unitBallParameter R) ^ 2 ≤ ‖x‖ ^ 2 := le_of_not_gt hn
    have hm := mul_le_mul_of_nonneg_right hle hk.le
    nlinarith only [h, hm, hscale]
  · intro h
    have hm := mul_lt_mul_of_pos_right h hk
    nlinarith only [h, hm, hscale]

/-- The parameter sphere corresponds exactly to the actual unit sphere. -/
theorem norm_univBallToOpenBall_eq_one_iff {R : ℝ} (hR : 1 < R) (x : E) :
    ‖(univBallToOpenBall 0 (zero_lt_one.trans hR) x : E)‖ = 1 ↔
      ‖x‖ = unitBallParameter R := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hk : 0 < R ^ 2 - 1 := by
    have h₁ : 0 < R - 1 := sub_pos.mpr hR
    have h₂ : 0 < R + 1 := by linarith
    nlinarith [mul_pos h₁ h₂]
  have hsum : 0 < 1 + ‖x‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)
  have hs : 0 < √(1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hsum
  have ha : 0 < unitBallParameter R := unitBallParameter_pos hR
  have hRs : 0 ≤ R * ‖x‖ := mul_nonneg hR0.le (norm_nonneg x)
  have hscale := unitBallParameter_sq_mul_aux hR
  rw [norm_coe_univBallToOpenBall hR0, div_eq_one_iff_eq hs.ne',
    ← sq_eq_sq₀ hRs (Real.sqrt_nonneg _), Real.sq_sqrt hsum.le,
    ← sq_eq_sq₀ (norm_nonneg x) ha.le]
  constructor
  · intro h
    apply mul_right_cancel₀ hk.ne'
    nlinarith only [h, hscale]
  · intro h
    have hm := congrArg (fun z : ℝ => z * (R ^ 2 - 1)) h
    nlinarith only [hm, hscale]

end TauCeti

namespace TauCeti.SmoothEmbedding

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M]
  {R : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (m + 1))

/-- The radial parametrization maps the parameter sphere onto the actual bounded unit sphere. -/
theorem univBallToOpenBall_image_sphere (hR : 1 < R) :
    TauCeti.univBallToOpenBall (0 : 𝔼) (zero_lt_one.trans hR) ''
        sphere 0 (TauCeti.unitBallParameter R) =
      Subtype.val ⁻¹' sphere 0 1 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (TauCeti.univBallToOpenBall (0 : 𝔼) (zero_lt_one.trans hR) x : 𝔼) ∈
      sphere 0 1
    exact mem_sphere_zero_iff_norm.mpr
      ((TauCeti.norm_univBallToOpenBall_eq_one_iff hR x).mpr
        (mem_sphere_zero_iff_norm.mp hx))
  · intro hz
    obtain ⟨x, rfl⟩ := TauCeti.surjective_univBallToOpenBall
      (0 : 𝔼) (zero_lt_one.trans hR) z
    change (TauCeti.univBallToOpenBall (0 : 𝔼) (zero_lt_one.trans hR) x : 𝔼) ∈
      sphere 0 1 at hz
    refine ⟨x, ?_, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr
      ((TauCeti.norm_univBallToOpenBall_eq_one_iff hR x).mp
        (mem_sphere_zero_iff_norm.mp hz))

/-- The nonnegative radial time gives exactly bounded-source radii at least one. -/
theorem radial_time_iff_one_le_radius (hR : 1 < R) (t : ℝ) :
    0 ≤ t ↔ 1 ≤ R * (TauCeti.unitBallParameter R * Real.exp t) /
      √(1 + (TauCeti.unitBallParameter R * Real.exp t) ^ 2) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hprofile : ∀ s : ℝ, 0 ≤ s →
      (1 ≤ R * s / √(1 + s ^ 2) ↔ TauCeti.unitBallParameter R ≤ s) := by
    intro s hs
    have hnorm := TauCeti.norm_coe_univBallToOpenBall (E := ℝ) hR0 s
    have hlt := TauCeti.norm_univBallToOpenBall_lt_one_iff (E := ℝ) hR s
    simp only [Real.norm_eq_abs, abs_of_nonneg hs] at hnorm hlt
    rw [← hnorm]
    simpa only [not_lt] using not_congr hlt
  have ha : 0 < TauCeti.unitBallParameter R := TauCeti.unitBallParameter_pos hR
  have htime : TauCeti.unitBallParameter R ≤
      TauCeti.unitBallParameter R * Real.exp t ↔ 0 ≤ t :=
    (le_mul_iff_one_le_right ha).trans Real.one_le_exp_iff
  have hp := hprofile (TauCeti.unitBallParameter R * Real.exp t)
    (mul_nonneg ha.le (Real.exp_pos t).le)
  exact htime.symm.trans hp.symm

end TauCeti.SmoothEmbedding


namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial parametrization is a topological embedding. -/
theorem isEmbedding_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsEmbedding (univBallToOpenBall c hr) := by
  have hΘ : IsOpenEmbedding (OpenPartialHomeomorph.univBall c r) :=
    (OpenPartialHomeomorph.univBall c r).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source c r)
  exact hΘ.isEmbedding.codRestrict (openBall c r)
    (fun x => (univBallToOpenBall c hr x).property)

/-- The radial parametrization is a local diffeomorphism into its bounded codomain. -/
theorem isLocalDiffeomorph_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (univBallToOpenBall c hr) := by
  have hΘ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (OpenPartialHomeomorph.univBall c r) := by
    intro x
    exact OpenPartialHomeomorph.isLocalDiffeomorphAt_of_contMDiffOn
      (OpenPartialHomeomorph.univBall c r)
      (contMDiffOn_iff_contDiffOn.2 OpenPartialHomeomorph.contDiff_univBall.contDiffOn)
      (by rw [OpenPartialHomeomorph.univBall_target c hr]
          exact contMDiffOn_iff_contDiffOn.2
            OpenPartialHomeomorph.contDiffOn_univBall_symm)
      (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ x)
  intro x
  apply IsLocalDiffeomorphAt.of_comp_left (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E))
    (K := 𝓘(ℝ, E)) (f := (Subtype.val : openBall c r → E)) (e := univBallToOpenBall c hr)
  · simpa only [Function.comp_def, coe_univBallToOpenBall] using hΘ x
  · exact TauCeti.isLocalDiffeomorph_subtype_val _
  · exact (isEmbedding_univBallToOpenBall c hr).continuous.continuousAt

/-- The radial parametrization is an open embedding onto its bounded codomain. -/
theorem isOpenEmbedding_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding (univBallToOpenBall c hr) :=
  (isEmbedding_univBallToOpenBall c hr).isOpenEmbedding_of_surjective
    (surjective_univBallToOpenBall c hr)

/-- The parameter open ball corresponds exactly to the actual open unit ball. -/
theorem univBallToOpenBall_image_ball {R : ℝ} (hR : 1 < R) :
    univBallToOpenBall (0 : E) (zero_lt_one.trans hR) '' ball 0 (unitBallParameter R) =
      Subtype.val ⁻¹' ball 0 1 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.2 ((norm_univBallToOpenBall_lt_one_iff hR x).2
      (mem_ball_zero_iff.1 hx))
  · intro hz
    obtain ⟨x, rfl⟩ := surjective_univBallToOpenBall (0 : E) (zero_lt_one.trans hR) z
    refine ⟨x, mem_ball_zero_iff.2 ((norm_univBallToOpenBall_lt_one_iff hR x).1 ?_), rfl⟩
    exact mem_ball_zero_iff.1 hz

/-- The parameter closed ball corresponds exactly to the actual closed unit ball. -/
theorem univBallToOpenBall_image_closedBall {m : ℕ} {R : ℝ} (hR : 1 < R) :
    univBallToOpenBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (zero_lt_one.trans hR) ''
        closedBall 0 (unitBallParameter R) = Subtype.val ⁻¹' closedBall 0 1 := by
  rw [← ball_union_sphere, image_union, univBallToOpenBall_image_ball hR,
    SmoothEmbedding.univBallToOpenBall_image_sphere hR, ← preimage_union, ball_union_sphere]

/-- Dependent transport of a half-space atlas across an equality of ambient sets. -/
@[instance_reducible]
private def transportChartedSpace {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    {C D : Set M} (h : C = D) (s : ChartedSpace (EuclideanHalfSpace n) C) :
    ChartedSpace (EuclideanHalfSpace n) D := h ▸ s

private theorem boundary_transportChartedSpace {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] {C D : Set M} (h : C = D)
    (s : ChartedSpace (EuclideanHalfSpace n) C) (S : Set M)
    (hb : letI := s; (𝓡∂ n).boundary C = Subtype.val ⁻¹' S) :
    letI := transportChartedSpace h s
    (𝓡∂ n).boundary D = Subtype.val ⁻¹' S := by
  cases h
  exact hb

private theorem interior_transportChartedSpace {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] {C D : Set M} (h : C = D)
    (s : ChartedSpace (EuclideanHalfSpace n) C) (S : Set M)
    (hb : letI := s; (𝓡∂ n).interior C = Subtype.val ⁻¹' S) :
    letI := transportChartedSpace h s
    (𝓡∂ n).interior D = Subtype.val ⁻¹' S := by
  cases h
  exact hb

private theorem isManifold_transportChartedSpace {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] {C D : Set M} (h : C = D)
    (s : ChartedSpace (EuclideanHalfSpace n) C) {k : WithTop ℕ∞}
    (hm : letI := s; IsManifold (𝓡∂ n) k C) :
    letI := transportChartedSpace h s
    IsManifold (𝓡∂ n) k D := by
  cases h
  exact hm

private theorem contMDiff_subtypeVal_transportChartedSpace {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {C D : Set M} (h : C = D) (s : ChartedSpace (EuclideanHalfSpace n) C)
    {k : WithTop ℕ∞}
    (hm : letI := s; ContMDiff (𝓡∂ n) (𝓡 n) k (Subtype.val : C → M)) :
    letI := transportChartedSpace h s
    ContMDiff (𝓡∂ n) (𝓡 n) k (Subtype.val : D → M) := by
  cases h
  exact hm

end TauCeti

namespace TauCeti.SmoothEmbedding

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M]
  {R : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (m + 1))

/-- The open unit ball inside the bounded source and its actual image under `e`. -/
abbrev imageOpenUnitBall
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) : Set M :=
  e '' (Subtype.val ⁻¹' ball 0 1)

/-- The unit sphere inside the bounded source and its actual image under `e`. -/
abbrev imageUnitSphere
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) : Set M :=
  e '' (Subtype.val ⁻¹' sphere 0 1)

/-- The closed unit ball inside the bounded source and its actual image under `e`. -/
abbrev imageClosedUnitBall
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) : Set M :=
  e '' (Subtype.val ⁻¹' closedBall 0 1)

/-- The literal complement of the embedded open unit ball; no generic carrier is substituted. -/
abbrev boundedBallExterior
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) : Set M :=
  (imageOpenUnitBall e)ᶜ

/-- The explicit full-space parametrization, factored through the existing bounded source. -/
abbrev boundedBallParametrization (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    𝔼 → M :=
  e ∘ univBallToOpenBall 0 hR

omit [T2Space M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- An equal-dimension smooth embedding from the bounded open ball is an open embedding. -/
theorem isOpenEmbedding_bounded
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    IsOpenEmbedding e := by
  rw [isOpenEmbedding_iff_isEmbedding_isOpenMap]
  exact ⟨e.isEmbedding, (e.isLocalDiffeomorph (by simp) (by simp)).isOpenMap⟩

omit [T2Space M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The canonical full-space parametrization is an open embedding. -/
theorem isOpenEmbedding_boundedBallParametrization (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    IsOpenEmbedding (boundedBallParametrization hR e) := by
  exact (isOpenEmbedding_bounded e).comp (isOpenEmbedding_univBallToOpenBall 0 hR)

omit [T2Space M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The canonical full-space parametrization is a local diffeomorphism. -/
theorem isLocalDiffeomorph_boundedBallParametrization (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    IsLocalDiffeomorph 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (boundedBallParametrization hR e) := by
  intro x
  exact IsLocalDiffeomorphAt.comp
    (hg := e.isLocalDiffeomorph (by simp) (by simp) _)
    (hf := isLocalDiffeomorph_univBallToOpenBall 0 hR x)

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The canonical full-space parametrization is smooth. -/
theorem contMDiff_boundedBallParametrization (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    ContMDiff 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (boundedBallParametrization hR e) :=
  e.contMDiff.comp (isLocalDiffeomorph_univBallToOpenBall 0 hR).contMDiff

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The generic parameter ball has exactly the actual bounded open-unit-ball image. -/
theorem boundedBallParametrization_image_ball (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    boundedBallParametrization (zero_lt_one.trans hR) e '' ball 0 (unitBallParameter R) =
      imageOpenUnitBall e := by
  unfold boundedBallParametrization imageOpenUnitBall
  rw [image_comp, univBallToOpenBall_image_ball hR]

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The generic parameter sphere has exactly the actual bounded unit-sphere image. -/
theorem boundedBallParametrization_image_sphere (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    boundedBallParametrization (zero_lt_one.trans hR) e '' sphere 0 (unitBallParameter R) =
      imageUnitSphere e := by
  unfold boundedBallParametrization imageUnitSphere
  rw [image_comp, univBallToOpenBall_image_sphere hR]

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The generic closed parameter ball has exactly the actual bounded closed-unit-ball image. -/
theorem boundedBallParametrization_image_closedBall (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    boundedBallParametrization (zero_lt_one.trans hR) e ''
        closedBall 0 (unitBallParameter R) = imageClosedUnitBall e := by
  unfold boundedBallParametrization imageClosedUnitBall
  rw [image_comp, univBallToOpenBall_image_closedBall hR]

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The generic exterior of the canonical parametrization is literally the bounded target. -/
theorem ballExterior_boundedBallParametrization (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    ballExterior (boundedBallParametrization (zero_lt_one.trans hR) e) (unitBallParameter R) =
      boundedBallExterior e := by
  ext x
  simp only [mem_ballExterior, boundedBallParametrization_image_ball hR,
    boundedBallExterior, mem_compl_iff]

end TauCeti.SmoothEmbedding


namespace TauCeti.SmoothEmbedding

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M]
  {R : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (m + 1))

omit [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The generic radial atlas, dependently transported to the literal bounded exterior. -/
@[instance_reducible]
def boundedBallExteriorTransportChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (boundedBallExterior e) := by
  letI : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  let hφ := isOpenEmbedding_boundedBallParametrization (zero_lt_one.trans hR) e
  exact transportChartedSpace (ballExterior_boundedBallParametrization hR e)
    (hφ.ballExteriorChartedSpace (unitBallParameter_pos hR))

omit [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The transported boundary is exactly the embedded unit sphere in the original bounded source. -/
theorem boundary_boundedBallExteriorTransportChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    letI := boundedBallExteriorTransportChartedSpace hR e
    (𝓡∂ (m + 1)).boundary (boundedBallExterior e) =
      Subtype.val ⁻¹' imageUnitSphere e := by
  let := boundedBallExteriorTransportChartedSpace hR e
  let _ : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  let hφ := isOpenEmbedding_boundedBallParametrization (zero_lt_one.trans hR) e
  apply boundary_transportChartedSpace (ballExterior_boundedBallParametrization hR e)
    (hφ.ballExteriorChartedSpace (unitBallParameter_pos hR)) (imageUnitSphere e)
  rw [← boundedBallParametrization_image_sphere hR e]
  exact hφ.boundary_ballExteriorChartedSpace (unitBallParameter_pos hR)

omit [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The transported interior is exactly the complement of the embedded closed unit ball. -/
theorem interior_boundedBallExteriorTransportChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    letI := boundedBallExteriorTransportChartedSpace hR e
    (𝓡∂ (m + 1)).interior (boundedBallExterior e) =
      Subtype.val ⁻¹' (imageClosedUnitBall e)ᶜ := by
  let := boundedBallExteriorTransportChartedSpace hR e
  let _ : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  let hφ := isOpenEmbedding_boundedBallParametrization (zero_lt_one.trans hR) e
  apply interior_transportChartedSpace (ballExterior_boundedBallParametrization hR e)
    (hφ.ballExteriorChartedSpace (unitBallParameter_pos hR)) (imageClosedUnitBall e)ᶜ
  rw [← boundedBallParametrization_image_closedBall hR e]
  exact hφ.interior_ballExteriorChartedSpace (unitBallParameter_pos hR)

omit [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The literal bounded exterior with its transported atlas is a smooth manifold with boundary. -/
theorem isManifold_boundedBallExteriorTransportChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    letI := boundedBallExteriorTransportChartedSpace hR e
    IsManifold (𝓡∂ (m + 1)) ∞ (boundedBallExterior e) := by
  let := boundedBallExteriorTransportChartedSpace hR e
  let _ : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  let hφ := isOpenEmbedding_boundedBallParametrization (zero_lt_one.trans hR) e
  apply isManifold_transportChartedSpace (ballExterior_boundedBallParametrization hR e)
    (hφ.ballExteriorChartedSpace (unitBallParameter_pos hR))
  exact hφ.isManifold_ballExteriorChartedSpace
    (isLocalDiffeomorph_boundedBallParametrization (zero_lt_one.trans hR) e)
    (by simp) (unitBallParameter_pos hR)

omit [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- Inclusion of the literal bounded exterior into the ambient manifold is smooth. -/
theorem contMDiff_subtypeVal_boundedBallExteriorTransportChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    letI := boundedBallExteriorTransportChartedSpace hR e
    ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞
      (Subtype.val : boundedBallExterior e → M) := by
  let := boundedBallExteriorTransportChartedSpace hR e
  let _ : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  let hφ := isOpenEmbedding_boundedBallParametrization (zero_lt_one.trans hR) e
  apply contMDiff_subtypeVal_transportChartedSpace
    (ballExterior_boundedBallParametrization hR e)
    (hφ.ballExteriorChartedSpace (unitBallParameter_pos hR))
  exact hφ.contMDiff_subtypeVal_ballExteriorChartedSpace
    (contMDiff_boundedBallParametrization (zero_lt_one.trans hR) e)
    (unitBallParameter_pos hR)

end TauCeti.SmoothEmbedding


namespace TauCeti.SmoothEmbedding

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M]
  {R : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (m + 1))

/-- The actual generic radial bicollar selected for the bounded transport construction. -/
abbrev boundedTransportBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    sphere (0 : 𝔼) 1 × ℝ → M :=
  sphereBicollar (boundedBallParametrization (zero_lt_one.trans hR) e) (unitBallParameter R)

/-- Its zero slice, using the given bounded parametrization and the unit parameter sphere. -/
abbrev boundedTransportZeroSlice (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    sphere (0 : 𝔼) 1 → M :=
  fun u => boundedBallParametrization (zero_lt_one.trans hR) e
    (unitBallParameter R • (u : 𝔼))

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- Evaluation retains the original bounded-source map and its subtype coercions. -/
theorem boundedTransportBicollar_apply (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M)
    (q : sphere (0 : 𝔼) 1 × ℝ) :
    boundedTransportBicollar hR e q =
      e (univBallToOpenBall 0 (zero_lt_one.trans hR)
        ((unitBallParameter R * Real.exp q.2) • (q.1 : 𝔼))) := by
  unfold boundedTransportBicollar boundedBallParametrization
  rw [sphereBicollar_apply]
  rfl

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The transported generic bicollar is the direct bounded reparametrized composition. -/
theorem boundedTransportBicollar_eq_directComposition (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    boundedTransportBicollar hR e =
      e ∘ univBallToOpenBall 0 (zero_lt_one.trans hR) ∘
        sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R) := by
  funext q
  rw [boundedTransportBicollar_apply]
  simp only [Function.comp_apply, sphereBicollar_apply, id_eq]

omit [T2Space M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The selected radial map is a bicollar of its zero slice. -/
theorem isBicollar_boundedTransportBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    IsBicollar (boundedTransportZeroSlice hR e) (boundedTransportBicollar hR e) := by
  unfold boundedTransportZeroSlice boundedTransportBicollar
  let hφ := isOpenEmbedding_boundedBallParametrization (zero_lt_one.trans hR) e
  exact hφ.isBicollar_sphereBicollar (unitBallParameter_pos hR)

omit [T2Space M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The selected radial bicollar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_boundedTransportBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ)) (𝓡 (m + 1)) ∞
      (boundedTransportBicollar hR e) := by
  let _ : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  exact isLocalDiffeomorph_sphereBicollar
    (isLocalDiffeomorph_boundedBallParametrization (zero_lt_one.trans hR) e)
    (by simp) (unitBallParameter_pos hR).ne'

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The selected radial bicollar is smooth. -/
theorem contMDiff_boundedTransportBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    ContMDiff ((𝓡 m).prod 𝓘(ℝ)) (𝓡 (m + 1)) ∞ (boundedTransportBicollar hR e) := by
  let _ : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  exact contMDiff_sphereBicollar
    (contMDiff_boundedBallParametrization (zero_lt_one.trans hR) e)

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The zero-slice range is the actual embedded unit sphere. -/
theorem range_boundedTransportZeroSlice (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    range (boundedTransportZeroSlice hR e) = imageUnitSphere e := by
  -- Expose the canonical parametrization composed with scaling of the unit sphere.
  change range (boundedBallParametrization (zero_lt_one.trans hR) e ∘
    fun u : sphere (0 : 𝔼) 1 => unitBallParameter R • (u : 𝔼)) = imageUnitSphere e
  rw [range_comp, range_smul_coe_sphere (unitBallParameter_pos hR),
    boundedBallParametrization_image_sphere hR]

/-- The exact radius at time `q.2` in the original bounded source. -/
theorem norm_boundedTransportBicollar_source (q : sphere (0 : 𝔼) 1 × ℝ) (hR : 1 < R) :
    ‖(univBallToOpenBall (0 : 𝔼) (zero_lt_one.trans hR)
      ((unitBallParameter R * Real.exp q.2) • (q.1 : 𝔼)) : 𝔼)‖ =
      R * (unitBallParameter R * Real.exp q.2) /
        √(1 + (unitBallParameter R * Real.exp q.2) ^ 2) := by
  have hr : 0 ≤ unitBallParameter R * Real.exp q.2 :=
    (mul_pos (unitBallParameter_pos hR) (Real.exp_pos q.2)).le
  rw [norm_coe_univBallToOpenBall, norm_smul, Real.norm_of_nonneg hr,
    norm_eq_of_mem_sphere, mul_one]

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The nonnegative radial half is exactly the part in the literal bounded exterior. -/
theorem preimage_boundedTransportBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    boundedTransportBicollar hR e ⁻¹' boundedBallExterior e = univ ×ˢ Ici 0 := by
  unfold boundedTransportBicollar
  rw [← ballExterior_boundedBallParametrization hR e]
  exact preimage_sphereBicollar_ballExterior
    (e.isEmbedding.injective.comp
      (isEmbedding_univBallToOpenBall 0 (zero_lt_one.trans hR)).injective)
    (unitBallParameter_pos hR)

/-- The actual bounded annulus, with both radial bounds explicit. -/
abbrev imageRadialAnnulus
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) : Set M :=
  e '' {z | 1 ≤ ‖(z : 𝔼)‖ ∧ ‖(z : 𝔼)‖ < R}

/-- The part covered by the nonnegative half of the selected radial bicollar. -/
abbrev boundedTransportAnnulus (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) : Set M :=
  boundedTransportBicollar hR e '' (univ ×ˢ Ici 0)

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The radial-chart domain is exactly the actual annulus `1 ≤ r < R`, and exactly the radial part
of the literal bounded exterior. The converse uses normalized polar coordinates and logarithmic
radial time; no connectedness or positive-dimensional-sphere premise is needed. -/
theorem boundedTransportAnnulus_eq (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    boundedTransportAnnulus hR e = imageRadialAnnulus e ∧
      boundedTransportAnnulus hR e =
        boundedBallExterior e ∩ range (boundedTransportBicollar hR e) := by
  constructor
  · unfold boundedTransportAnnulus imageRadialAnnulus
    ext y
    constructor
    · rintro ⟨⟨u, t⟩, hq, rfl⟩
      simp only [mem_prod, mem_univ, true_and, mem_Ici] at hq
      refine ⟨univBallToOpenBall (0 : 𝔼) (zero_lt_one.trans hR)
        ((unitBallParameter R * Real.exp t) • (u : 𝔼)), ⟨?_, ?_⟩, ?_⟩
      · rw [norm_boundedTransportBicollar_source (u, t) hR]
        exact (radial_time_iff_one_le_radius hR t).1 hq
      · have hz := (univBallToOpenBall (0 : 𝔼) (zero_lt_one.trans hR)
          ((unitBallParameter R * Real.exp t) • (u : 𝔼))).property
        rw [← SetLike.mem_coe, coe_openBall, mem_ball_zero_iff] at hz
        exact hz
      · exact (boundedTransportBicollar_apply hR e (u, t)).symm
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hxz⟩ := surjective_univBallToOpenBall (0 : 𝔼) (zero_lt_one.trans hR) z
      have ha : 0 < unitBallParameter R := unitBallParameter_pos hR
      have hax : unitBallParameter R ≤ ‖x‖ := by
        rw [← not_lt]
        intro hxa
        have hzlt : ‖(z : 𝔼)‖ < 1 := by
          rw [← hxz]
          exact (norm_univBallToOpenBall_lt_one_iff hR x).2 hxa
        exact (not_lt_of_ge hz.1) hzlt
      have hxpos : 0 < ‖x‖ := ha.trans_le hax
      let u : sphere (0 : 𝔼) 1 :=
        ⟨‖x‖⁻¹ • x, by simp [norm_smul, hxpos.ne']⟩
      let t : ℝ := Real.log (‖x‖ / unitBallParameter R)
      have hratio : 1 ≤ ‖x‖ / unitBallParameter R :=
        (le_div_iff₀ ha).2 (by simpa using hax)
      have ht : 0 ≤ t := Real.log_nonneg hratio
      have hrepr : (unitBallParameter R * Real.exp t) • (u : 𝔼) = x := by
        dsimp [t, u]
        rw [Real.exp_log (div_pos hxpos ha), smul_smul]
        have hscalar :
            unitBallParameter R * (‖x‖ / unitBallParameter R) * ‖x‖⁻¹ = 1 := by
          field_simp [ha.ne', hxpos.ne']
        rw [hscalar, one_smul]
      refine ⟨(u, t), ⟨mem_univ _, ht⟩, ?_⟩
      rw [boundedTransportBicollar_apply, hrepr, hxz]
  · unfold boundedTransportAnnulus
    rw [← preimage_boundedTransportBicollar hR e]
    exact Set.image_preimage_eq_inter_range

end TauCeti.SmoothEmbedding


namespace TauCeti.SmoothEmbedding

variable {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [BoundarylessManifold (𝓡 n) M]

/-- The literal roadmap dimension/radius interface for the transported bounded radial atlas. -/
@[instance_reducible]
def boundedBallExteriorChartedSpace
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) ∞
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    ChartedSpace (EuclideanHalfSpace n)
      ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    exact boundedBallExteriorTransportChartedSpace (m := m) (R := 1 + δ) (by linarith) e

/-- In the literal roadmap binders, the transported atlas is a smooth manifold with boundary. -/
theorem isManifold_boundedBallExteriorChartedSpace
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) ∞
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    letI := boundedBallExteriorChartedSpace hn hδ e
    IsManifold (𝓡∂ n) ∞
      ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    let := boundedBallExteriorChartedSpace hn hδ e
    simpa [boundedBallExteriorChartedSpace] using
      isManifold_boundedBallExteriorTransportChartedSpace (m := m)
      (R := 1 + δ) (by linarith) e

/-- In the literal roadmap binders, the manifold boundary is the actual embedded unit sphere. -/
theorem boundary_boundedBallExteriorChartedSpace
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) ∞
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    letI := boundedBallExteriorChartedSpace hn hδ e
    (𝓡∂ n).boundary
        ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) =
      Subtype.val ⁻¹' (e '' (Subtype.val ⁻¹'
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    let := boundedBallExteriorChartedSpace hn hδ e
    simpa [boundedBallExteriorChartedSpace] using
      boundary_boundedBallExteriorTransportChartedSpace (m := m)
      (R := 1 + δ) (by linarith) e

/-- In the literal roadmap binders, the interior avoids the actual embedded closed unit ball. -/
theorem interior_boundedBallExteriorChartedSpace
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) ∞
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    letI := boundedBallExteriorChartedSpace hn hδ e
    (𝓡∂ n).interior
        ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) =
      Subtype.val ⁻¹'
        (e '' (Subtype.val ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    let := boundedBallExteriorChartedSpace hn hδ e
    simpa [boundedBallExteriorChartedSpace] using
      interior_boundedBallExteriorTransportChartedSpace (m := m)
      (R := 1 + δ) (by linarith) e

/-- Inclusion into the ambient manifold is smooth in the literal roadmap binders. -/
theorem contMDiff_subtypeVal_boundedBallExteriorChartedSpace
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) ∞
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    letI := boundedBallExteriorChartedSpace hn hδ e
    ContMDiff (𝓡∂ n) (𝓡 n) ∞
      (Subtype.val :
        ↥((e '' (Subtype.val ⁻¹'
          ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) → M) := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    let := boundedBallExteriorChartedSpace hn hδ e
    simpa [boundedBallExteriorChartedSpace] using
      contMDiff_subtypeVal_boundedBallExteriorTransportChartedSpace (m := m)
      (R := 1 + δ) (by linarith) e

end TauCeti.SmoothEmbedding

namespace TauCeti.SmoothEmbedding

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] {R : ℝ}

/-- Removing the actual sphere from the bounded exterior gives the closed-ball complement. -/
theorem boundedBallExterior_sdiff_imageUnitSphere
    (e : SmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡 (m + 1)) ∞
      (openBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R) M) :
    boundedBallExterior e \ imageUnitSphere e = (imageClosedUnitBall e)ᶜ := by
  unfold boundedBallExterior imageClosedUnitBall imageUnitSphere imageOpenUnitBall
  rw [← ball_union_sphere, preimage_union, image_union, compl_union, Set.sdiff_eq]

end TauCeti.SmoothEmbedding

namespace TauCeti

/-- The Euclidean bounded-ball inclusion, a concrete input to the transport wrapper. -/
def euclideanOpenBallEmbedding (m : ℕ) {R : ℝ} (_hR : 0 < R) :
    SmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (openBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R) (EuclideanSpace ℝ (Fin (m + 1))) :=
  SmoothEmbedding.ofOpens (openBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)

/-- For the Euclidean inclusion, the literal bounded exterior is the open-unit-ball complement. -/
theorem boundedBallExterior_euclideanOpenBallEmbedding (m : ℕ) {R : ℝ} (hR : 1 < R) :
    SmoothEmbedding.boundedBallExterior
      (euclideanOpenBallEmbedding m (zero_lt_one.trans hR)) =
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)ᶜ := by
  have himage : SmoothEmbedding.imageOpenUnitBall
      (euclideanOpenBallEmbedding m (zero_lt_one.trans hR)) =
      ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      -- Reduce the bounded-source preimage before simplifying the open-subtype inclusion.
      change (z : EuclideanSpace ℝ (Fin (m + 1))) ∈ ball 0 1 at hz
      simpa only [euclideanOpenBallEmbedding, SmoothEmbedding.ofOpens_apply] using hz
    · intro hx
      have hxR : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R :=
        mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hx).trans hR)
      refine ⟨⟨x, ?_⟩, hx, ?_⟩
      · rw [← SetLike.mem_coe, coe_openBall]
        exact hxR
      · simp [euclideanOpenBallEmbedding]
  unfold SmoothEmbedding.boundedBallExterior
  rw [himage]

/-- Twice a coordinate unit vector lies in the Euclidean exterior, including dimension one. -/
theorem nonempty_boundedBallExterior_euclideanOpenBallEmbedding (m : ℕ) {R : ℝ} (hR : 1 < R) :
    (SmoothEmbedding.boundedBallExterior
      (euclideanOpenBallEmbedding m (zero_lt_one.trans hR))).Nonempty := by
  rw [boundedBallExterior_euclideanOpenBallEmbedding m hR]
  let u : EuclideanSpace ℝ (Fin (m + 1)) :=
    EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one (0 : Fin (m + 1))
  refine ⟨(2 : ℝ) • u, ?_⟩
  simp only [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_smul, hu, mul_one,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end TauCeti
