/-
SOURCE-ONLY RESEARCH FRAGMENT. NOT ELABORATED OR COMPILED.

Candidate proofs for exactly the five Direction A obligations of
BoundedBallExteriorDirect.draft.lean. The definitions below are copied to make the
fragment self-contained for later integration; the two private auxiliary identities
are additional proved facts, not changes to any of the five statements.
No Lean/Lake/build/check command was run while preparing this file.
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.InnerProductSpace.Calculus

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
