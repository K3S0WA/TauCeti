/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.Independence
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Basic
public import TauCeti.Topology.Homotopy.Isotopy.RadialShrink
public import TauCeti.Topology.Homotopy.Isotopy.Linearization
public import Mathlib.Topology.FiberBundle.Constructions

/-!
# Uniqueness of framed tubular neighbourhoods up to linear comparison

The Alexander isotopy linearizes the transition between two framed tubes.  Unlike the
literal endpoint assertion, the corrected conclusion has an explicit fibrewise-linear
reparametrization at the final endpoint.

This is a conditional framed construction: the continuous linear family and
`HasTransitionFDeriv` are explicit hypotheses.  It is not the unrestricted theorem for two
arbitrary topological `IsTubularNeighborhood` instances; `UniquenessObstruction.lean` shows
that those instances do not in general supply the transition derivative used here.
-/

public section

open Set Function Topology Bundle

namespace TauCeti

variable {S M V : Type*} [TopologicalSpace S] [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The common whole-bundle domain in the trivial total-space model. -/
abbrev trivialTubularDomain (S V : Type*) : Set (TotalSpace V (Bundle.Trivial S V)) :=
  Set.univ

/-- The whole trivial bundle, viewed as a subtype of its total space, is the product model. -/
@[expose] def trivialTubularDomainHomeomorph :
    (Set.univ : Set (TotalSpace V (Bundle.Trivial S V))) ≃ₜ S × V :=
  (Homeomorph.Set.univ _).trans (Bundle.Trivial.homeomorphProd S V)

omit [NormedSpace ℝ V] in
@[simp] theorem trivialTubularDomainHomeomorph_apply
    (p : (Set.univ : Set (TotalSpace V (Bundle.Trivial S V)))) :
    trivialTubularDomainHomeomorph p = (p.val.proj, p.val.snd) := rfl

/-- A framed tube on the product model is a tubular neighbourhood on the whole trivial bundle. -/
theorem isTubularNeighborhood_of_isFramedTube {f : S → M} {τ : S × V → M}
    (h : IsFramedTube f τ) :
    IsTubularNeighborhood f Set.univ
      (τ ∘ trivialTubularDomainHomeomorph) where
  isOpen := isOpen_univ
  zero_mem _ := mem_univ _
  fiberwise_starConvex x := by
    simpa using starConvex_univ (𝕜 := ℝ) (0 : V)
  isOpenEmbedding := h.isOpenEmbedding.comp trivialTubularDomainHomeomorph.isOpenEmbedding
  isEmbedding_f := h.isEmbedding
  map_zeroSection x := by simpa [zeroSection] using h.apply_zero x
  continuous_radial := by
    apply (Bundle.Trivial.homeomorphProd S V).isInducing.continuous_iff.2
    change Continuous (fun p : Icc (0 : ℝ) 1 ×
      (Set.univ : Set (TotalSpace V (Bundle.Trivial S V))) ↦
        (p.2.val.proj, (p.1 : ℝ) • p.2.val.snd))
    have hval : Continuous (fun p : trivialTubularDomain S V ↦ p.val) :=
      continuous_subtypeVal
    have he := (Bundle.Trivial.homeomorphProd S V).continuous.comp hval
    simpa only [Function.comp_def, Bundle.Trivial.homeomorphProd_apply,
        Pi.smul_apply, Pi.smul_apply'] using
      (he.fst.comp continuous_snd).prodMk
        (((continuous_subtypeVal.comp continuous_fst).smul (he.snd.comp continuous_snd)))

/-- A tubular neighbourhood on the whole trivial bundle gives a framed tube on the product. -/
theorem isFramedTube_of_isTubularNeighborhood {f : S → M}
    {toFun : trivialTubularDomain S V → M}
    (h : IsTubularNeighborhood f Set.univ toFun) :
    IsFramedTube f (toFun ∘ trivialTubularDomainHomeomorph.symm) where
  isOpenEmbedding := h.isOpenEmbedding.comp trivialTubularDomainHomeomorph.symm.isOpenEmbedding
  apply_zero x := by
    have hz : trivialTubularDomainHomeomorph.symm (x, 0) =
        ⟨zeroSection V (Bundle.Trivial S V) x, h.zero_mem x⟩ := by
      apply Subtype.ext
      simp [trivialTubularDomainHomeomorph, Bundle.Trivial.homeomorphProd,
        Bundle.TotalSpace.toProd, zeroSection]
    rw [Function.comp_apply, hz, h.map_zeroSection]


omit [NormedSpace ℝ V] in
/-- A total open embedding with a fixed zero section has framed-tube slices. -/
theorem isFramedTube_slice {f : S → M} {H : unitInterval × (S × V) → M}
    (hH : IsOpenEmbedding fun q ↦ (q.1, H q))
    (hzero : ∀ t x, H (t, (x, 0)) = f x) (t : unitInterval) :
    IsFramedTube f (fun p ↦ H (t, p)) := by
  let e : (S × unitInterval) × V ≃ₜ unitInterval × (S × V) :=
    { toFun := fun q ↦ (q.1.2, (q.1.1, q.2))
      invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let T : (S × unitInterval) × V → M × unitInterval := fun q ↦ (H (e q), q.1.2)
  have hT : IsOpenEmbedding T := by
    simpa [T, e, Function.comp_def] using (Homeomorph.prodComm unitInterval M).isOpenEmbedding.comp
      (hH.comp e.isOpenEmbedding)
  have hFT : IsFramedTube (fun q : S × unitInterval ↦ (f q.1, q.2)) T :=
    ⟨hT, fun x ↦ by simp [T, e, hzero]⟩
  have heq : tubeSlice T t = fun p ↦ H (t, p) := by
    funext p
    rcases p with ⟨x, v⟩
    simp [T, e]
  rw [← heq]
  exact hFT.tubeSlice (fun _ ↦ rfl) t

/-- The transition `g`, read in `τ₀`, linearized by running Alexander rescaling backwards. -/
@[expose] noncomputable def framedAlexanderIsotopy (τ₀ : S × V → M) (g : S × V → S × V)
    (A : S → V →L[ℝ] V)
    (q : unitInterval × (S × V)) : M :=
  τ₀ (zeroSectionRescale g A (unitInterval.symm q.1, q.2))

/-- The total map of the reversed Alexander isotopy is an open embedding. -/
theorem isOpenEmbedding_framedAlexanderIsotopy [CompactSpace S]
    {τ₀ : S × V → M} {g : S × V → S × V}
    {A : S → (V →L[ℝ] V)ˣ} (hτ₀ : IsOpenEmbedding τ₀) (hg : IsOpenEmbedding g)
    (hg0 : ∀ x, g (x, 0) = (x, 0)) (hA : Continuous A)
    (hest : ∀ ε > 0, ∃ δ > 0, ∀ x v, ‖v‖ < δ →
      ‖(g (x, v)).2 - (A x : V →L[ℝ] V) v‖ ≤ ε * ‖v‖) :
    IsOpenEmbedding fun q ↦ (q.1,
      framedAlexanderIsotopy τ₀ g (fun x ↦ (A x : V →L[ℝ] V)) q) := by
  let e := unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl (S × V))
  let eM := unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl M)
  have hG := (IsOpenEmbedding.id.prodMap hτ₀).comp
    (isOpenEmbedding_zeroSectionRescale hg hg0 hA hest)
  simpa [framedAlexanderIsotopy, e, eM, Function.comp_def, Prod.map_apply'] using
    eM.isOpenEmbedding.comp (hG.comp e.isOpenEmbedding)

omit [TopologicalSpace S] [TopologicalSpace M] in
/-- Every stage of the Alexander isotopy fixes the zero section. -/
theorem framedAlexanderIsotopy_map_zeroSection {τ₀ : S × V → M} {g : S × V → S × V}
    (hg0 : ∀ x, g (x, 0) = (x, 0)) (A : S → V →L[ℝ] V) (t : unitInterval) (x : S) :
    framedAlexanderIsotopy τ₀ g A (t, (x, 0)) = τ₀ (x, 0) := by
  change τ₀ (zeroSectionRescale g A (unitInterval.symm t, (x, 0))) = τ₀ (x, 0)
  by_cases ht : ((unitInterval.symm t : unitInterval) : ℝ) = 0
  · rw [zeroSectionRescale_of_eq_zero ht]
    simp
  · rw [zeroSectionRescale_of_ne_zero ht]
    simp [hg0]

omit [TopologicalSpace S] [TopologicalSpace M] in
@[simp] theorem framedAlexanderIsotopy_zero {τ₀ : S × V → M} {g : S × V → S × V}
    (A : S → V →L[ℝ] V) (p : S × V) :
    framedAlexanderIsotopy τ₀ g A (0, p) = τ₀ (g p) := by
  simp [framedAlexanderIsotopy]

omit [TopologicalSpace S] [TopologicalSpace M] in
@[simp] theorem framedAlexanderIsotopy_one {τ₀ : S × V → M} {g : S × V → S × V}
    (A : S → V →L[ℝ] V) (p : S × V) :
    framedAlexanderIsotopy τ₀ g A (1, p) = τ₀ (p.1, A p.1 p.2) := by
  simp [framedAlexanderIsotopy]

omit [TopologicalSpace M] in
/-- At time one, precomposition by the inverse framing recovers the second tube. -/
theorem framedAlexanderIsotopy_one_comp_comparison {τ₀ : S × V → M} {g : S × V → S × V}
    {A : S → (V →L[ℝ] V)ˣ} (hA : Continuous A) (p : S × V) :
    framedAlexanderIsotopy τ₀ g (fun x ↦ (A x : V →L[ℝ] V))
      (1, (prodUnitsHomeomorph A hA).symm p) = τ₀ p := by
  rw [framedAlexanderIsotopy_one]
  simp [← mul_apply_eq_comp]


/-- Radial shrinking makes the first framed tube a transition inside the second. -/
theorem exists_openEmbedding_framedTransition [CompactSpace S]
    {f : S → M} {τ₀ τ₁ : S × V → M}
    (h₀ : IsFramedTube f τ₀) (h₁ : IsFramedTube f τ₁) {A : S → (V →L[ℝ] V)ˣ}
    (hτ : HasTransitionFDeriv τ₀ τ₁ fun x ↦ (A x : V →L[ℝ] V)) :
    ∃ r > 0, ∃ g : S × V → S × V, IsOpenEmbedding g ∧
      (∀ x, g (x, 0) = (x, 0)) ∧
      ∀ p, τ₀ (g p) = τ₁ (p.1, radialShrink r 1 p.2) := by
  obtain ⟨r, hr, hτr⟩ := hτ 1 one_pos
  have hmem (p : S × V) : τ₁ (p.1, radialShrink r 1 p.2) ∈ range τ₀ := by
    obtain ⟨q, hq, -⟩ := hτr p.1 _
      (by simpa using mul_norm_radialShrink_lt hr zero_le_one p.2)
    exact ⟨q, hq.symm⟩
  let g : S × V → S × V := fun p ↦ (hmem p).choose
  have hτ₀g (p : S × V) : τ₀ (g p) = τ₁ (p.1, radialShrink r 1 p.2) :=
    (hmem p).choose_spec
  have hg : IsOpenEmbedding g := (IsOpenEmbedding.of_comp_iff g h₀.isOpenEmbedding).1 <| by
    convert h₁.isOpenEmbedding.comp
      (isOpenEmbedding_prodMap_radialShrink (X := S) hr zero_le_one) using 1
    exact funext hτ₀g
  have hg0 (x : S) : g (x, 0) = (x, 0) :=
    h₀.isOpenEmbedding.injective (by simp [hτ₀g, h₀.apply_zero, h₁.apply_zero])
  exact ⟨r, hr, g, hg, hg0, hτ₀g⟩

/-- The identification isotopy and explicit fibrewise-linear comparison for two framed tubes.
The comparison acts by precomposition at time one; no isotopy of it to the identity is assumed. -/
structure FramedTubularIsotopyWithLinearComparison {f : S → M} (τ₀ τ₁ : S × V → M)
    (A : S → (V →L[ℝ] V)ˣ) (hA : Continuous A) where
  radius : ℝ
  radius_pos : 0 < radius
  H : unitInterval × (S × V) → M
  comparison : (S × V) ≃ₜ (S × V)
  comparison_eq : comparison = (prodUnitsHomeomorph A hA).symm
  isOpenEmbedding_total : IsOpenEmbedding fun q ↦ (q.1, H q)
  map_zeroSection : ∀ t x, H (t, (x, 0)) = f x
  initial : ∀ p : S × V, H (0, p) = τ₁ (p.1, radialShrink radius 1 p.2)
  final : ∀ p : S × V, H (1, comparison p) = τ₀ p
  shrunk_range : ∀ p : S × V, τ₁ (p.1, radialShrink radius 1 p.2) ∈ range τ₀
  isTubularNeighborhood (t : unitInterval) :
    IsTubularNeighborhood f Set.univ ((fun p ↦ H (t, p)) ∘ trivialTubularDomainHomeomorph)


namespace FramedTubularIsotopyWithLinearComparison

variable {f : S → M} {τ₀ τ₁ : S × V → M} {A : S → (V →L[ℝ] V)ˣ}
  {hA : Continuous A}

/-- The identification maps are jointly continuous on time and the common total space. -/
theorem continuous_H (D : FramedTubularIsotopyWithLinearComparison (f := f) τ₀ τ₁ A hA) :
    Continuous D.H := by
  simpa [Function.comp_def] using continuous_snd.comp D.isOpenEmbedding_total.continuous

/-- The comparison preserves base points and is the inverse linear equivalence on each fibre. -/
theorem comparison_apply (D : FramedTubularIsotopyWithLinearComparison (f := f) τ₀ τ₁ A hA)
    (p : S × V) : D.comparison p = (p.1, (↑(A p.1)⁻¹ : V →L[ℝ] V) p.2) := by
  rw [D.comparison_eq, prodUnitsHomeomorph_symm_apply]

end FramedTubularIsotopyWithLinearComparison

/-- **Uniqueness of framed tubes with an explicit linear endpoint comparison.** -/
theorem nonempty_framedTubularIsotopyWithLinearComparison [CompactSpace S] {f : S → M}
    {τ₀ τ₁ : S × V → M} (h₀ : IsFramedTube f τ₀) (h₁ : IsFramedTube f τ₁)
    {A : S → (V →L[ℝ] V)ˣ} (hA : Continuous A)
    (hτ : HasTransitionFDeriv τ₀ τ₁ fun x ↦ (A x : V →L[ℝ] V)) :
    Nonempty (FramedTubularIsotopyWithLinearComparison (f := f) τ₀ τ₁ A hA) := by
  obtain ⟨r, hr, g, hg, hg0, hτ₀g⟩ := exists_openEmbedding_framedTransition h₀ h₁ hτ
  let H := framedAlexanderIsotopy τ₀ g fun x ↦ (A x : V →L[ℝ] V)
  have hest : ∀ ε > 0, ∃ δ > 0, ∀ x v, ‖v‖ < δ →
      ‖(g (x, v)).2 - (A x : V →L[ℝ] V) v‖ ≤ ε * ‖v‖ := fun ε hε ↦
    exists_norm_transition_sub_le h₀.isOpenEmbedding.injective hr hτ₀g hA hτ ε hε
  have hH : IsOpenEmbedding fun q ↦ (q.1, H q) := by
    simpa [H] using isOpenEmbedding_framedAlexanderIsotopy h₀.isOpenEmbedding hg hg0 hA hest
  have hzero : ∀ t x, H (t, (x, 0)) = f x := by
    intro t x
    exact (framedAlexanderIsotopy_map_zeroSection hg0 _ t x).trans (h₀.apply_zero x)
  refine ⟨{
    radius := r
    radius_pos := hr
    H := H
    comparison := (prodUnitsHomeomorph A hA).symm
    comparison_eq := rfl
    isOpenEmbedding_total := hH
    map_zeroSection := hzero
    initial := fun p ↦ by simpa [H] using
      (framedAlexanderIsotopy_zero (τ₀ := τ₀) (g := g)
        (fun x ↦ (A x : V →L[ℝ] V)) p).trans (hτ₀g p)
    final := fun p ↦ by simpa [H] using
      framedAlexanderIsotopy_one_comp_comparison (τ₀ := τ₀) (g := g) hA p
    shrunk_range := fun p ↦ ⟨g p, hτ₀g p⟩
    isTubularNeighborhood := fun t ↦ isTubularNeighborhood_of_isFramedTube
      (isFramedTube_slice hH hzero t) }⟩

/-- In the whole trivial-bundle framed setting, two tubular neighbourhoods with a supplied
transition derivative have the corrected isotopy and comparison.  This is not an unconditional
statement for arbitrary topological tubular data. -/
theorem nonempty_tubularNeighborhood_isotopy_with_linear_comparison [CompactSpace S] {f : S → M}
    {toFun₀ toFun₁ : trivialTubularDomain S V → M}
    (h₀ : IsTubularNeighborhood f Set.univ toFun₀)
    (h₁ : IsTubularNeighborhood f Set.univ toFun₁)
    {A : S → (V →L[ℝ] V)ˣ} (hA : Continuous A)
    (hτ : HasTransitionFDeriv (toFun₀ ∘ trivialTubularDomainHomeomorph.symm)
      (toFun₁ ∘ trivialTubularDomainHomeomorph.symm) fun x ↦ (A x : V →L[ℝ] V)) :
    Nonempty (FramedTubularIsotopyWithLinearComparison (f := f)
      (toFun₀ ∘ trivialTubularDomainHomeomorph.symm)
      (toFun₁ ∘ trivialTubularDomainHomeomorph.symm) A hA) :=
  nonempty_framedTubularIsotopyWithLinearComparison
    (isFramedTube_of_isTubularNeighborhood h₀) (isFramedTube_of_isTubularNeighborhood h₁) hA hτ

end TauCeti
