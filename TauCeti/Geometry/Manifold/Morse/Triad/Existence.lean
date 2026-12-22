/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.DefiningFunction.Basic
public import TauCeti.Geometry.Manifold.Morse.Triad.Excellent
public import TauCeti.Geometry.Manifold.Morse.Interior
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.Morse.Generic.Relative
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph

/-!
# Existence of excellent Morse functions on compact triads

An explicit interpolation of a global boundary-defining function supplies the initial triad germ.
On the boundaryless interior, relative Morse approximation on a compact region away from the
boundary gives a compactly supported perturbation. A compact-open tolerance preserves strict values
in `(0, 1)`, so extension by the original germ has exactly the required endpoint fibres. The landed
critical-value separation theorem then gives an excellent triad function. Empty boundary is handled
separately by the landed rescaled boundaryless construction.

## Roadmap checks

* `TauCeti.exists_isTriadFunction_isExcellent` proves GT1.3.1.02 for every closed boundary
  partition, including the empty-boundary case by the separate rescaled transport.
* `TauCeti.exists_isTriadFunction_isExcellent_and_finite` exposes the finiteness consequence.
* `TauCeti.isTriadFunction_and_isExcellent_Icc` is the explicit non-vacuity witness on a
  nondegenerate compact interval.
-/



public section

open Filter Function Set TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {n : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

/-- A bounded smooth scalar height associated to a nonnegative boundary-defining function. -/
noncomputable def boundaryHeight (ρ : W → ℝ) (x : W) : ℝ := 1 - Real.exp (-ρ x)

/-- Interpolate between the boundary height at one end and one minus it at the other. -/
noncomputable def triadInterpolation (ρ χ : W → ℝ) (x : W) : ℝ :=
  (1 - χ x) * boundaryHeight ρ x + χ x * (1 - boundaryHeight ρ x)

theorem contMDiff_boundaryHeight {ρ : W → ℝ}
    (hρ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ρ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (boundaryHeight ρ) := by
  exact contMDiff_const.sub (Real.contDiff_exp.contMDiff.comp hρ.neg)

theorem contMDiff_triadInterpolation {ρ χ : W → ℝ}
    (hρ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ρ)
    (hχ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ χ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (triadInterpolation ρ χ) := by
  exact (contMDiff_const.sub hχ).mul (contMDiff_boundaryHeight hρ) |>.add
    (hχ.mul (contMDiff_const.sub (contMDiff_boundaryHeight hρ)))

omit [TopologicalSpace W] in
theorem boundaryHeight_nonneg {ρ : W → ℝ} {x : W} (hx : 0 ≤ ρ x) :
    0 ≤ boundaryHeight ρ x := by
  rw [boundaryHeight, sub_nonneg, Real.exp_le_one_iff]
  exact neg_nonpos.mpr hx

omit [TopologicalSpace W] in
theorem boundaryHeight_lt_one (ρ : W → ℝ) (x : W) : boundaryHeight ρ x < 1 := by
  rw [boundaryHeight, sub_lt_self_iff]
  exact Real.exp_pos _

omit [TopologicalSpace W] in
theorem boundaryHeight_pos {ρ : W → ℝ} {x : W} (hx : 0 < ρ x) :
    0 < boundaryHeight ρ x := by
  rw [boundaryHeight, sub_pos, Real.exp_lt_one_iff]
  exact neg_neg_of_pos hx

omit [TopologicalSpace W] in
@[simp] theorem boundaryHeight_eq_zero {ρ : W → ℝ} {x : W} (hx : ρ x = 0) :
    boundaryHeight ρ x = 0 := by simp [boundaryHeight, hx]

omit [TopologicalSpace W] in
theorem boundaryHeight_eq_zero_iff {ρ : W → ℝ} {x : W} (hx : 0 ≤ ρ x) :
    boundaryHeight ρ x = 0 ↔ ρ x = 0 := by
  refine ⟨fun h ↦ ?_, boundaryHeight_eq_zero⟩
  by_contra hne
  exact (boundaryHeight_pos (lt_of_le_of_ne hx (Ne.symm hne))).ne' h

omit [TopologicalSpace W] in
theorem triadInterpolation_mem_Icc {ρ χ : W → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (x : W) : triadInterpolation ρ χ x ∈ Icc 0 1 := by
  have ha0 := hχ x |>.1
  have ha1 := hχ x |>.2
  have hr0 := boundaryHeight_nonneg (hρ x)
  have hr1 := boundaryHeight_lt_one ρ x
  have he : 0 < 1 - boundaryHeight ρ x := sub_pos.mpr hr1
  rw [triadInterpolation]
  constructor <;> nlinarith [mul_nonneg ha0 hr0, mul_nonneg (sub_nonneg.mpr ha1) he.le]

private theorem triadInterpolation_eq_zero_algebra {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : (1 - a) * r + a * (1 - r) = 0 ↔ a = 0 ∧ r = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · simpa [ha] using h
    · have ha' : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have : 0 < a * (1 - r) := mul_pos ha' (sub_pos.mpr hr1)
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hr0]
  · rintro ⟨rfl, rfl⟩
    norm_num

private theorem triadInterpolation_eq_one_algebra {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : (1 - a) * r + a * (1 - r) = 1 ↔ a = 1 ∧ r = 0 := by
  constructor
  · intro h
    by_cases ha : a = 1
    · simpa [ha] using h
    · have ha' : 0 < 1 - a := sub_pos.mpr (lt_of_le_of_ne ha1 ha)
      have : 0 < (1 - a) * (1 - r) := mul_pos ha' (sub_pos.mpr hr1)
      nlinarith [mul_nonneg ha0 hr0]
  · rintro ⟨rfl, rfl⟩
    norm_num

omit [TopologicalSpace W] in
theorem triadInterpolation_eq_zero_iff {ρ χ : W → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (x : W) :
    triadInterpolation ρ χ x = 0 ↔ χ x = 0 ∧ ρ x = 0 := by
  rw [triadInterpolation, triadInterpolation_eq_zero_algebra (hχ x).1 (hχ x).2
    (boundaryHeight_nonneg (hρ x)) (boundaryHeight_lt_one ρ x)]
  exact and_congr_right fun _ ↦ boundaryHeight_eq_zero_iff (hρ x)

omit [TopologicalSpace W] in
theorem triadInterpolation_eq_one_iff {ρ χ : W → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (x : W) :
    triadInterpolation ρ χ x = 1 ↔ χ x = 1 ∧ ρ x = 0 := by
  rw [triadInterpolation, triadInterpolation_eq_one_algebra (hχ x).1 (hχ x).2
    (boundaryHeight_nonneg (hρ x)) (boundaryHeight_lt_one ρ x)]
  exact and_congr_right fun _ ↦ boundaryHeight_eq_zero_iff (hρ x)


theorem notMem_criticalPoints_boundaryHeight {ρ : W → ℝ}
    (hρ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ρ) {x : W}
    (hd : mvfderiv (𝓡∂ (n + 1)) ρ x ≠ 0) : x ∉ criticalPoints (𝓡∂ (n + 1)) (boundaryHeight ρ) := by
  let φ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  have hφ : deriv φ (ρ x) ≠ 0 := by simp [φ, deriv_comp_neg]
  have heq : boundaryHeight ρ = φ ∘ ρ := rfl
  rw [heq, mem_criticalPoints_scalar_comp_iff (hρ.mdifferentiableAt (by simp)) hφ,
    mem_criticalPoints]
  exact hd

theorem criticalPoints_one_sub_boundaryHeight {ρ : W → ℝ}
    (hρ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ρ) :
    criticalPoints (𝓡∂ (n + 1)) (fun x ↦ 1 - boundaryHeight ρ x) =
      criticalPoints (𝓡∂ (n + 1)) (boundaryHeight ρ) := by
  ext x
  change x ∈ criticalPoints (𝓡∂ (n + 1)) ((fun _ : W ↦ (1 : ℝ)) - boundaryHeight ρ) ↔ _
  rw [mem_criticalPoints, mem_criticalPoints, mvfderiv_sub
    ((contMDiff_const (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_boundaryHeight hρ).mdifferentiableAt (by simp)), mvfderiv_const, zero_sub,
    neg_eq_zero]


theorem triadInterpolation_apply_eq_zero_iff {V₀ V₁ : Set W}
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) {ρ χ : W → ℝ}
    (hρ : IsBoundaryDefiningFunctionOn n ρ univ)
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχ₀ : ∀ᶠ x in 𝓝ˢ V₀, χ x = 0)
    (hχ₁ : ∀ᶠ x in 𝓝ˢ V₁, χ x = 1) (x : W) :
    triadInterpolation ρ χ x = 0 ↔ x ∈ V₀ := by
  have hρn (y : W) : 0 ≤ ρ y := hρ.nonneg (mem_univ y)
  rw [triadInterpolation_eq_zero_iff hρn hχ]
  constructor
  · rintro ⟨hxχ, hxρ⟩
    have hb := (hρ.eq_zero_iff (mem_univ x)).1 hxρ
    rw [hV] at hb
    rcases hb with hx₀ | hx₁
    · exact hx₀
    · have heq := hχ₁.self_of_nhdsSet x hx₁
      rw [hxχ] at heq
      exact (zero_ne_one heq).elim
  · intro hx₀
    have hb : x ∈ (𝓡∂ (n + 1)).boundary W := by rw [hV]; exact Or.inl hx₀
    exact ⟨hχ₀.self_of_nhdsSet x hx₀, hρ.eq_zero x (mem_univ x) hb⟩

theorem triadInterpolation_apply_eq_one_iff {V₀ V₁ : Set W}
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) {ρ χ : W → ℝ}
    (hρ : IsBoundaryDefiningFunctionOn n ρ univ)
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχ₀ : ∀ᶠ x in 𝓝ˢ V₀, χ x = 0)
    (hχ₁ : ∀ᶠ x in 𝓝ˢ V₁, χ x = 1) (x : W) :
    triadInterpolation ρ χ x = 1 ↔ x ∈ V₁ := by
  have hρn (y : W) : 0 ≤ ρ y := hρ.nonneg (mem_univ y)
  rw [triadInterpolation_eq_one_iff hρn hχ]
  constructor
  · rintro ⟨hxχ, hxρ⟩
    have hb := (hρ.eq_zero_iff (mem_univ x)).1 hxρ
    rw [hV] at hb
    rcases hb with hx₀ | hx₁
    · have heq := hχ₀.self_of_nhdsSet x hx₀
      rw [hxχ] at heq
      exact (one_ne_zero heq).elim
    · exact hx₁
  · intro hx₁
    have hb : x ∈ (𝓡∂ (n + 1)).boundary W := by rw [hV]; exact Or.inr hx₁
    exact ⟨hχ₁.self_of_nhdsSet x hx₁, hρ.eq_zero x (mem_univ x) hb⟩

/-- The explicit interpolation associated to a boundary-defining function and an endpoint cutoff
is a triad function. -/
theorem isTriadFunction_triadInterpolation {V₀ V₁ : Set W}
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) {ρ χ : W → ℝ}
    (hρ : IsBoundaryDefiningFunctionOn n ρ univ)
    (hχ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ χ)
    (hχ₀ : ∀ᶠ x in 𝓝ˢ V₀, χ x = 0) (hχ₁ : ∀ᶠ x in 𝓝ˢ V₁, χ x = 1)
    (hχr : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ (triadInterpolation ρ χ) where
  contMDiff := contMDiff_triadInterpolation (contMDiffOn_univ.1 hρ.contMDiffOn) hχ
  mem_Icc := triadInterpolation_mem_Icc (fun x ↦ hρ.nonneg (mem_univ x)) hχr
  preimage_zero := Set.ext <| triadInterpolation_apply_eq_zero_iff hV hρ hχr hχ₀ hχ₁
  preimage_one := Set.ext <| triadInterpolation_apply_eq_one_iff hV hρ hχr hχ₀ hχ₁
  disjoint_criticalPoints_boundary := by
    rw [disjoint_left]
    intro x hxc hxb
    have hρs := contMDiffOn_univ.1 hρ.contMDiffOn
    have hn := notMem_criticalPoints_boundaryHeight hρs
      (hρ.mvfderiv_ne_zero x (mem_univ x) hxb)
    rw [hV] at hxb
    rcases hxb with hx₀ | hx₁
    · have heq : triadInterpolation ρ χ =ᶠ[𝓝 x] boundaryHeight ρ := by
        filter_upwards [hχ₀.filter_mono (nhds_le_nhdsSet hx₀)] with y hy
        simp [triadInterpolation, hy]
      exact hn (heq.mem_criticalPoints_iff.1 hxc)
    · have heq : triadInterpolation ρ χ =ᶠ[𝓝 x] fun y ↦ 1 - boundaryHeight ρ y := by
        filter_upwards [hχ₁.filter_mono (nhds_le_nhdsSet hx₁)] with y hy
        simp [triadInterpolation, hy]
      rw [← criticalPoints_one_sub_boundaryHeight hρs] at hn
      exact hn (heq.mem_criticalPoints_iff.1 hxc)

section InteriorApproximation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]



omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem isTriadFunction_of_eqOn_boundary_of_mem_Ioo
    {V₀ V₁ : Set M} (hV : I.boundary M = V₀ ∪ V₁)
    {f₀ : M → ℝ} (hf₀ : IsTriadFunction I V₀ V₁ f₀) {f : M → ℝ}
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {U : Set M} (hU : IsOpen U)
    (hbU : I.boundary M ⊆ U) (hfU : EqOn f f₀ U) {g : I.interior M → ℝ}
    (hf_int : ∀ x : I.interior M, f (x : M) = g x)
    (hgval : ∀ x, g x ∈ Ioo 0 1) :
    IsTriadFunction I V₀ V₁ f := by
  have hnc : Disjoint (criticalPoints I f) (I.boundary M) := by
    rw [disjoint_left]
    intro x hxc hxb
    have heq : f =ᶠ[𝓝 x] f₀ := eventuallyEq_of_mem (hU.mem_nhds (hbU hxb)) hfU
    exact hf₀.notMem_criticalPoints hxb (heq.mem_criticalPoints_iff.1 hxc)
  refine (isTriadFunction_iff_mapsTo_criticalPoints_Ioo hV hfs ?_ ?_).2 ?_
  · intro x hx
    have hb : x ∈ I.boundary M := by rw [hV]; exact Or.inl hx
    exact (hfU (hbU hb)).trans (hf₀.apply_eq_zero_iff.2 hx)
  · intro x hx
    have hb : x ∈ I.boundary M := by rw [hV]; exact Or.inr hx
    exact (hfU (hbU hb)).trans (hf₀.apply_eq_one_iff.2 hx)
  · intro x hxc
    have hi : x ∈ I.interior M := by
      rw [← I.compl_boundary]
      exact hnc.subset_compl_right hxc
    rw [hf_int ⟨x, hi⟩]
    exact hgval ⟨x, hi⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private theorem IsTriadFunction.mem_Ioo_of_mem_interior
    {V₀ V₁ : Set M} (hV : I.boundary M = V₀ ∪ V₁) {f : M → ℝ}
    (hf : IsTriadFunction I V₀ V₁ f) {x : M} (hx : x ∈ I.interior M) : f x ∈ Ioo 0 1 := by
  have hxb : x ∉ I.boundary M := fun hb ↦
    I.disjoint_interior_boundary.notMem_of_mem_left hx hb
  have hx₀ : x ∉ V₀ := fun hx₀ ↦ hxb (hV.symm ▸ Or.inl hx₀)
  have hx₁ : x ∉ V₁ := fun hx₁ ↦ hxb (hV.symm ▸ Or.inr hx₁)
  exact ⟨lt_of_le_of_ne (hf.nonneg _) fun h ↦ hx₀ (hf.apply_eq_zero_iff.1 h.symm),
    lt_of_le_of_ne (hf.le_one _) fun h ↦ hx₁ (hf.apply_eq_one_iff.1 h)⟩

/-- A triad function admits a compactly supported interior perturbation which is Morse on the
interior and remains a triad function for the same ends.

Q5 justification (102 lines): this is the single construction of the approximation data. Its local
sets `K`, `C`, functions `F₀`, `g`, `δ`, and their support proofs share one scope. The independent
interior extension and final triad certificate are already separate declarations; splitting the
remaining scope further would require a wide auxiliary structure rather than a mathematical lemma.
-/
theorem IsTriadFunction.exists_isTriadFunction_isMorseOn_interior
    {V₀ V₁ : Set M} (hV : I.boundary M = V₀ ∪ V₁)
    {f₀ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (hf : IsTriadFunction I V₀ V₁ f₀) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction I V₀ V₁ f ∧ IsMorseOn I f (I.interior M) := by
  let N : Set M := (criticalPoints I f₀)ᶜ
  have hN : IsOpen N := hf.isClosed_criticalPoints.isOpen_compl
  have hbN : I.boundary M ⊆ N := hN.mem_nhdsSet.1 hf.compl_criticalPoints_mem_nhdsSet_boundary
  obtain ⟨U, hU, hbU, hclU⟩ := normal_exists_closure_subset
    (I.isClosed_boundary (n := ∞) (by simp)) hN hbN
  have hKint : Uᶜ ⊆ I.interior M := by
    rw [← I.compl_boundary]
    exact compl_subset_compl.mpr hbU
  let K : Set (I.interior M) := Subtype.val ⁻¹' Uᶜ
  let C : Set (I.interior M) := Subtype.val ⁻¹' closure U
  have hK : IsCompact K := Topology.IsInducing.subtypeVal.isCompact_preimage'
    hU.isClosed_compl.isCompact (by simpa only [Subtype.range_coe] using hKint)
  have hC : IsClosed C := isClosed_closure.preimage continuous_subtypeVal
  let F₀ : C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯ :=
    ⟨f₀ ∘ Subtype.val, f₀.contMDiff.comp I.contMDiff_subtypeVal_interior⟩
  have hfKC : IsMorseOn 𝓘(ℝ, E) F₀ (K ∩ C) := by
    rw [isMorseOn_iff_criticalPoints]
    refine ⟨F₀.contMDiff.contMDiffOn, fun x hx hxc ↦ ?_⟩
    exact ((hclU hx.2) (mem_criticalPoints_interior_iff.1 hxc)).elim
  have hF₀ (x : I.interior M) : F₀ x ∈ Ioo 0 1 := hf.mem_Ioo_of_mem_interior hV x.property
  let ε : I.interior M → ℝ := fun x ↦ min (F₀ x) (1 - F₀ x) / 2
  have hεc : Continuous ε :=
    (F₀.contMDiff.continuous.min (continuous_const.sub F₀.contMDiff.continuous)).div_const 2
  have hε0 (x : I.interior M) : 0 < ε x :=
    half_pos (lt_min (hF₀ x).1 (sub_pos.mpr (hF₀ x).2))
  let 𝒰 : Set C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯ :=
    {g | ∀ x ∈ K, dist (g x) (F₀ x) < ε x}
  have h𝒰 : 𝒰 ∈ 𝓝 F₀ := F₀.eventually_forall_dist_lt hK hεc fun x _ ↦ hε0 x
  obtain ⟨g, hg𝒰, hgK, hgc, hgs⟩ :=
    F₀.exists_isMorseOn_hasCompactSupport_sub_compl hK hC hfKC h𝒰
  have hgC_eq (x : I.interior M) (hx : x ∈ C) : (g : I.interior M → ℝ) =ᶠ[𝓝 x] F₀ := by
    have hzero : (fun y ↦ g y - F₀ y) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun hxT ↦ hgs hxT hx
    filter_upwards [hzero] with y hy
    exact sub_eq_zero.mp hy
  have hcover : K ∪ C = univ := eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ K
    · exact Or.inl hx
    · exact Or.inr (subset_closure (not_not.mp hx))
  have hgval (x : I.interior M) : g x ∈ Ioo 0 1 := by
    by_cases hxK : x ∈ K
    · have hd := abs_lt.1 (hg𝒰 x hxK)
      have _hf₀x := hF₀ x
      have hm₀ := min_le_left (F₀ x) (1 - F₀ x)
      have hm₁ := min_le_right (F₀ x) (1 - F₀ x)
      dsimp [ε] at hd
      constructor <;> dsimp [F₀] at * <;> nlinarith
    · have hxC : x ∈ C := subset_closure (not_not.mp hxK)
      rw [(hgC_eq x hxC).self_of_nhds]
      exact hF₀ x
  have hgC : IsMorseOn 𝓘(ℝ, E) g C := by
    rw [isMorseOn_iff_criticalPoints]
    refine ⟨g.contMDiff.contMDiffOn, fun x hx hxc ↦ ?_⟩
    have hc₀ : x ∈ criticalPoints 𝓘(ℝ, E) F₀ := (hgC_eq x hx).mem_criticalPoints_iff.1 hxc
    exact ((hclU hx) (mem_criticalPoints_interior_iff.1 hc₀)).elim
  have hg : IsMorse 𝓘(ℝ, E) g := by
    rw [← isMorseOn_univ, ← hcover, isMorseOn_iff_criticalPoints]
    refine ⟨g.contMDiff.contMDiffOn, fun x hx hxc ↦ ?_⟩
    exact hx.elim (fun hxK ↦ hgK.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hxK hxc)
      (fun hxC ↦ hgC.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hxC hxc)
  let δ : M → ℝ := interiorExtendSub g f₀
  have hδsupp : tsupport δ ⊆ Uᶜ := by
    refine (hgc.tsupport_extend_zero_subset continuous_subtypeVal).trans ?_
    rintro y ⟨x, hxT, rfl⟩
    exact fun hxU ↦ hgs hxT (subset_closure hxU)
  have hδint : tsupport δ ⊆ I.interior M := hδsupp.trans hKint
  have hδsmooth : ContMDiff I 𝓘(ℝ) ∞ δ :=
    contMDiff_interiorExtendSub g.contMDiff f₀.contMDiff hδint
  let f : M → ℝ := f₀ + δ
  have hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f := f₀.contMDiff.add hδsmooth
  have hf_int (x : I.interior M) : f (x : M) = g x := by
    change f₀ x + interiorExtendSub g f₀ x = g x
    rw [interiorExtendSub_apply]
    ring
  have hfU : EqOn f f₀ U := by
    intro x hxU
    have hδx : δ x = 0 := image_eq_zero_of_notMem_tsupport fun hxT ↦ hδsupp hxT hxU
    simp [f, hδx]
  have hf_morse : IsMorseOn I f (I.interior M) := by
    apply (isMorse_comp_subtypeVal_interior_iff hf_smooth).1
    rw [show f ∘ (Subtype.val : I.interior M → M) = g from funext hf_int]
    exact hg
  have hf_triad : IsTriadFunction I V₀ V₁ f :=
    isTriadFunction_of_eqOn_boundary_of_mem_Ioo hV hf hf_smooth hU hbU hfU hf_int hgval
  exact ⟨⟨f, hf_smooth⟩, hf_triad, hf_morse⟩

end InteriorApproximation


section ExplicitSeed

variable {n : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
  [T2Space W] [CompactSpace W]

/-- Every compact triad modelled on a Euclidean half-space carries the explicit initial triad
function `triadInterpolation`. -/
theorem exists_isTriadFunction_of_isClosed {V₀ V₁ : Set W}
    (hV₀ : IsClosed V₀) (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁)
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), W; 𝓘(ℝ), ℝ⟯, IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f := by
  obtain ⟨ρ, hρ⟩ := exists_isBoundaryDefiningFunctionOn_univ (n := n) (M := W)
  obtain ⟨χ, hχ₀, hχ₁, hχr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡∂ (n + 1)) (n := ⊤) hV₀ hV₁ hd
  exact ⟨⟨triadInterpolation ρ χ,
    contMDiff_triadInterpolation (contMDiffOn_univ.1 hρ.contMDiffOn) χ.contMDiff⟩,
    isTriadFunction_triadInterpolation hV hρ χ.contMDiff hχ₀ hχ₁ hχr⟩

/-- Construction of an excellent Morse triad function from the explicit seed, interior
approximation, and the landed critical-value separation theorem. -/
theorem exists_isTriadFunction_isExcellent_of_isClosed {V₀ V₁ : Set W}
    (hV₀ : IsClosed V₀) (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁)
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), W; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f ∧ IsExcellent (𝓡∂ (n + 1)) f := by
  obtain ⟨f₀, hf₀⟩ := exists_isTriadFunction_of_isClosed hV₀ hV₁ hd hV
  obtain ⟨f, hf, hfm⟩ := hf₀.exists_isTriadFunction_isMorseOn_interior hV
  obtain ⟨g, -, hg, hge, -⟩ := hf.exists_isTriadFunction_isExcellent hV hfm univ_mem
  exact ⟨g, hg, hge⟩

end ExplicitSeed

section EmptyBoundary

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- If the ambient boundary is empty, transport the landed rescaled boundaryless excellent
function to the original model with corners. -/
theorem exists_isTriadFunction_empty_isExcellent_of_boundary_eq_empty
    (hb : I.boundary M = ∅) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsTriadFunction I ∅ ∅ f ∧ IsExcellent I f := by
  let _ : BoundarylessManifold I M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hb
  let _ : ChartedSpace E (BoundarylessModel I M) := BoundarylessModel.interiorChartedSpace I
  obtain ⟨g, hg, hge⟩ := exists_isTriadFunction_empty_isExcellent
    (I := 𝓘(ℝ, E)) (M := BoundarylessModel I M)
  let Φ : Diffeomorph I 𝓘(ℝ, E) M (BoundarylessModel I M) ∞ :=
    BoundarylessModel.interiorDiffeomorph I ∞
  let f : M → ℝ := g ∘ Φ
  have hfs : ContMDiff I 𝓘(ℝ) ∞ f := g.contMDiff.comp Φ.contMDiff
  have hc : criticalPoints I f = Φ ⁻¹' criticalPoints 𝓘(ℝ, E) g :=
    Φ.isLocalDiffeomorph.criticalPoints_comp (by simp)
  have hgM : IsMorse 𝓘(ℝ, E) g := by
    rw [← isMorseOn_univ]
    simpa only [ModelWithCorners.interior_eq_univ] using hge.isMorseOn_interior
  have hψ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (Φ ∘ (Subtype.val : I.interior M → M)) := by
    intro x
    exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, E)) (P := BoundarylessModel I M)
      (I.isLocalDiffeomorph_subtypeVal_interior x) (Φ.isLocalDiffeomorph (x : M))
  have hfm : IsMorseOn I f (I.interior M) := by
    apply (isMorse_comp_subtypeVal_interior_iff hfs).1
    exact hgM.comp_isLocalDiffeomorph hψ
  have hinj : InjOn f (criticalPoints I f) := by
    intro x hx y hy hxy
    apply Φ.toEquiv.injective
    simp only [Diffeomorph.coe_toEquiv]
    apply hge.injOn_criticalPoints
    · simpa only [hc, mem_preimage] using hx
    · simpa only [hc, mem_preimage] using hy
    · exact hxy
  refine ⟨⟨f, hfs⟩, ⟨hfs, ?_, ?_, ?_, ?_⟩, hfm, hinj⟩
  · intro x
    exact hg.mem_Icc (Φ x)
  · change Φ ⁻¹' (g ⁻¹' {0}) = ∅
    rw [hg.preimage_zero, preimage_empty]
  · change Φ ⁻¹' (g ⁻¹' {1}) = ∅
    rw [hg.preimage_one, preimage_empty]
  · simp only [ModelWithCorners.Boundaryless.boundary_eq_empty, disjoint_empty]

end EmptyBoundary

/-- **Excellent Morse functions exist on every compact triad.** -/
theorem exists_isTriadFunction_isExcellent {n : ℕ} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
    [T2Space W] [CompactSpace W] {V₀ V₁ : Set W}
    (hV₀ : IsClosed V₀) (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁)
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), W; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f ∧ IsExcellent (𝓡∂ (n + 1)) f := by
  by_cases hb : (𝓡∂ (n + 1)).boundary W = ∅
  · have h01 : V₀ ∪ V₁ = ∅ := hV.symm.trans hb
    have h0 : V₀ = ∅ := eq_empty_of_subset_empty (h01 ▸ subset_union_left)
    have h1 : V₁ = ∅ := eq_empty_of_subset_empty (h01 ▸ subset_union_right)
    subst V₀
    subst V₁
    exact exists_isTriadFunction_empty_isExcellent_of_boundary_eq_empty hb
  · exact exists_isTriadFunction_isExcellent_of_isClosed hV₀ hV₁ hd hV

/-- The excellent function supplied by `exists_isTriadFunction_isExcellent` has finitely many
critical points. -/
theorem exists_isTriadFunction_isExcellent_and_finite {n : ℕ} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
    [T2Space W] [CompactSpace W] {V₀ V₁ : Set W}
    (hV₀ : IsClosed V₀) (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁)
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), W; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f ∧ IsExcellent (𝓡∂ (n + 1)) f ∧
        (criticalPoints (𝓡∂ (n + 1)) f).Finite := by
  obtain ⟨f, hf, hfe⟩ := exists_isTriadFunction_isExcellent hV₀ hV₁ hd hV
  exact ⟨f, hf, hfe, hfe.finite_criticalPoints (f.contMDiff.of_le (by simp))
    hf.disjoint_criticalPoints_boundary⟩

end TauCeti

namespace TauCeti

/-- The affine function on a nondegenerate compact interval is an explicit excellent triad
function, giving a concrete non-vacuity check for the general existence API. -/
theorem isTriadFunction_and_isExcellent_Icc {a b : ℝ} [Fact (a < b)] :
    IsTriadFunction (𝓡∂ 1) {z : Set.Icc a b | (z : ℝ) = a} {z | (z : ℝ) = b}
      (fun z : Set.Icc a b ↦ ((z : ℝ) - a) / (b - a)) ∧
      IsExcellent (𝓡∂ 1) (fun z : Set.Icc a b ↦ ((z : ℝ) - a) / (b - a)) :=
  ⟨isTriadFunction_Icc, isExcellent_Icc⟩

end TauCeti
