/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.StarConvex
public import TauCeti.Topology.Order.LocalMonotone
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.UnitInterval

/-!
# A restriction on isotopies of tubular identifications

Hirsch's uniqueness theorem for tubular neighbourhoods includes a fibrewise linear
isomorphism at one endpoint.  That isomorphism is essential.  This file records the
one-dimensional obstruction to omitting it, even when the domains are allowed to vary
with time: the identity and reflection are not joined by continuous identifications
which are injective on each time slice and fix the zero section.

The proof uses only order topology.  Positivity on a right interval measures the local
direction of an injective continuous map.  It is independent of the chosen interval,
and the corresponding set of times is clopen.

## References

* M. W. Hirsch, *Differential Topology*, Chapter 4, Theorem 5.3.
-/

public section

open Bundle Function Set Topology Filter

namespace TauCeti

/-- The standard identification of the trivial real line bundle over a point with `ℝ`. -/
def trivialLineHomeomorph : TotalSpace ℝ (Bundle.Trivial PUnit ℝ) ≃ₜ ℝ :=
  (Bundle.Trivial.homeomorphProd PUnit ℝ).trans
    (Homeomorph.punitProd ℝ)

@[simp] theorem trivialLineHomeomorph_apply (p : TotalSpace ℝ (Bundle.Trivial PUnit ℝ)) :
    trivialLineHomeomorph p = p.snd := by simp [trivialLineHomeomorph]

/-- The identity identification of the whole trivial line bundle. -/
def trivialLineId (u : (Set.univ : Set (TotalSpace ℝ (Bundle.Trivial PUnit ℝ)))) : ℝ :=
  trivialLineHomeomorph u.val

/-- The reflected identification of the whole trivial line bundle. -/
def trivialLineNeg (u : (Set.univ : Set (TotalSpace ℝ (Bundle.Trivial PUnit ℝ)))) : ℝ :=
  -trivialLineHomeomorph u.val

private theorem isOpenEmbedding_trivialLineId : IsOpenEmbedding trivialLineId :=
  trivialLineHomeomorph.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal

private theorem continuous_trivialLine_radial :
    Continuous (fun p : Icc (0 : ℝ) 1 ×
      (Set.univ : Set (TotalSpace ℝ (Bundle.Trivial PUnit ℝ))) ↦
      (⟨p.2.val.proj, (p.1 : ℝ) • p.2.val.snd⟩ :
        TotalSpace ℝ (Bundle.Trivial PUnit ℝ))) :=
  (continuous_subtypeVal.comp continuous_fst).smul_totalSpace
    (continuous_subtypeVal.comp continuous_snd)

@[simp] theorem trivialLineId_apply
    (u : (Set.univ : Set (TotalSpace ℝ (Bundle.Trivial PUnit ℝ)))) :
    trivialLineId u = trivialLineHomeomorph u.val := by simp [trivialLineId]

@[simp] theorem trivialLineNeg_apply
    (u : (Set.univ : Set (TotalSpace ℝ (Bundle.Trivial PUnit ℝ)))) :
    trivialLineNeg u = -trivialLineHomeomorph u.val := by simp [trivialLineNeg]

/-- The identity is tubular-neighborhood data for the zero core in `ℝ`. -/
theorem isTubularNeighborhood_trivialLineId :
    IsTubularNeighborhood (fun _ : PUnit ↦ (0 : ℝ))
      (Set.univ : Set (TotalSpace ℝ (Bundle.Trivial PUnit ℝ))) trivialLineId where
  isOpen := isOpen_univ
  zero_mem _ := mem_univ _
  fiberwise_starConvex _ := by simpa using starConvex_univ (𝕜 := ℝ) (0 : ℝ)
  isOpenEmbedding := isOpenEmbedding_trivialLineId
  isEmbedding_f := Topology.IsEmbedding.of_subsingleton _
  map_zeroSection _ := rfl
  continuous_radial := continuous_trivialLine_radial

/-- Reflection is tubular-neighborhood data for the same zero core in `ℝ`. -/
theorem isTubularNeighborhood_trivialLineNeg :
    IsTubularNeighborhood (fun _ : PUnit ↦ (0 : ℝ))
      (Set.univ : Set (TotalSpace ℝ (Bundle.Trivial PUnit ℝ))) trivialLineNeg where
  isOpen := isOpen_univ
  zero_mem _ := mem_univ _
  fiberwise_starConvex _ := by simpa using starConvex_univ (𝕜 := ℝ) (0 : ℝ)
  isOpenEmbedding := (Homeomorph.neg ℝ).isOpenEmbedding.comp isOpenEmbedding_trivialLineId
  isEmbedding_f := Topology.IsEmbedding.of_subsingleton _
  map_zeroSection _ := by simp [trivialLineNeg]
  continuous_radial := continuous_trivialLine_radial

private def increasingNearZero (D : Set (unitInterval × ℝ))
    (H : unitInterval × ℝ → ℝ) : Set unitInterval :=
  {t | ∃ a : ℝ, 0 < a ∧ Icc 0 a ⊆ {x | (t, x) ∈ D} ∧ 0 < H (t, a)}

private lemma exists_rightInterval {D : Set (unitInterval × ℝ)} (hD : IsOpen D)
    {t : unitInterval} (ht : (t, 0) ∈ D) :
    ∃ a : ℝ, 0 < a ∧ Icc 0 a ⊆ {x | (t, x) ∈ D} := by
  have hnhds : {x | (t, x) ∈ D} ∈ 𝓝 (0 : ℝ) :=
    (hD.preimage (continuous_const.prodMk continuous_id)).mem_nhds ht
  obtain ⟨ε, hε, hεD⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨ε / 2, half_pos hε, fun x hx ↦ hεD ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2.trans_lt (half_lt_self hε)

private lemma eventually_rightInterval {D : Set (unitInterval × ℝ)} (hD : IsOpen D)
    {t : unitInterval} {a : ℝ} (ha : Icc 0 a ⊆ {x | (t, x) ∈ D}) :
    ∀ᶠ s in 𝓝 t, Icc 0 a ⊆ {x | (s, x) ∈ D} := by
  have hsub : ({t} : Set unitInterval) ×ˢ Icc 0 a ⊆ D := by
    rintro ⟨s, x⟩ ⟨rfl, hx⟩
    exact ha hx
  obtain ⟨u, v, hu, _hv, htu, hav, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hD hsub
  filter_upwards [hu.mem_nhds (htu rfl)] with s hs x hx
  exact huv ⟨hs, hav hx⟩

private lemma pos_iff_pos_of_injOn {f : ℝ → ℝ} {s : Set ℝ} (hf0 : f 0 = 0)
    (hc : ContinuousOn f s) (hi : InjOn f s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haI : Icc 0 a ⊆ s) (hbI : Icc 0 b ⊆ s) : 0 < f a ↔ 0 < f b := by
  have hcI : Icc 0 (max a b) ⊆ s := by
    intro x hx
    by_cases hab : a ≤ b
    · exact hbI ⟨hx.1, by simpa [max_eq_right hab] using hx.2⟩
    · exact haI ⟨hx.1, by simpa [max_eq_left (le_of_not_ge hab)] using hx.2⟩
  have hab : 0 < max a b := ha.trans_le (le_max_left _ _)
  have h0 : (0 : ℝ) ∈ Icc 0 (max a b) := ⟨le_rfl, hab.le⟩
  have ha' : a ∈ Icc 0 (max a b) := ⟨ha.le, le_max_left _ _⟩
  have hb' : b ∈ Icc 0 (max a b) := ⟨hb.le, le_max_right _ _⟩
  rcases (hc.mono hcI).strictMonoOn_of_injOn_Icc' hab.le (hi.mono hcI) with hm | hm
  · have hfa : 0 < f a := by simpa [hf0] using hm h0 ha' ha
    have hfb : 0 < f b := by simpa [hf0] using hm h0 hb' hb
    exact iff_of_true hfa hfb
  · have hfa : f a < 0 := by simpa [hf0] using hm h0 ha' ha
    have hfb : f b < 0 := by simpa [hf0] using hm h0 hb' hb
    exact iff_of_false (not_lt_of_ge hfa.le) (not_lt_of_ge hfb.le)

private lemma slice_continuousOn {D : Set (unitInterval × ℝ)}
    {H : unitInterval × ℝ → ℝ} (hH : ContinuousOn H D) (t : unitInterval) :
    ContinuousOn (fun x ↦ H (t, x)) {x | (t, x) ∈ D} :=
  hH.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ hx

private lemma isOpen_increasingNearZero {D : Set (unitInterval × ℝ)} (hD : IsOpen D)
    {H : unitInterval × ℝ → ℝ} (hH : ContinuousOn H D) :
    IsOpen (increasingNearZero D H) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨a, ha, haD, haH⟩
  have hta : (t, a) ∈ D := haD ⟨ha.le, le_rfl⟩
  have hc : ContinuousAt (fun s ↦ H (s, a)) t :=
    (hH.continuousAt (hD.mem_nhds hta)).comp
      (f := fun s : unitInterval ↦ (s, a))
      (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [eventually_rightInterval hD haD,
    hc.preimage_mem_nhds ((isOpen_lt continuous_const continuous_id).mem_nhds haH)]
    with s hsD hsH
  exact ⟨a, ha, hsD, hsH⟩

private lemma not_mem_increasingNearZero {D : Set (unitInterval × ℝ)}
    {H : unitInterval × ℝ → ℝ} (hzero : ∀ t, H (t, 0) = 0)
    (hinj : ∀ t, InjOn (fun x ↦ H (t, x)) {x | (t, x) ∈ D})
    (hH : ContinuousOn H D) {t : unitInterval} {a : ℝ} (ha : 0 < a)
    (haD : Icc 0 a ⊆ {x | (t, x) ∈ D}) (haH : H (t, a) < 0) :
    t ∉ increasingNearZero D H := by
  rintro ⟨b, hb, hbD, hbH⟩
  have hpos : 0 < H (t, a) := (pos_iff_pos_of_injOn (hzero t)
    (slice_continuousOn hH t) (hinj t) ha hb haD hbD).2 hbH
  exact (not_lt_of_ge haH.le) hpos

private lemma isOpen_compl_increasingNearZero {D : Set (unitInterval × ℝ)}
    (hD : IsOpen D) {H : unitInterval × ℝ → ℝ} (hH : ContinuousOn H D)
    (hD0 : ∀ t, (t, 0) ∈ D) (hzero : ∀ t, H (t, 0) = 0)
    (hinj : ∀ t, InjOn (fun x ↦ H (t, x)) {x | (t, x) ∈ D}) :
    IsOpen (increasingNearZero D H)ᶜ := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨a, ha, haD⟩ := exists_rightInterval hD (hD0 t)
  have hta : (t, a) ∈ D := haD ⟨ha.le, le_rfl⟩
  have hne : H (t, a) ≠ 0 := by
    intro h
    have ha0 := hinj t hta (hD0 t) (h.trans (hzero t).symm)
    exact ha.ne' ha0
  have hneg : H (t, a) < 0 :=
    lt_of_le_of_ne (le_of_not_gt fun hpos ↦ ht ⟨a, ha, haD, hpos⟩) hne
  have hc : ContinuousAt (fun s ↦ H (s, a)) t :=
    (hH.continuousAt (hD.mem_nhds hta)).comp
      (f := fun s : unitInterval ↦ (s, a))
      (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [eventually_rightInterval hD haD,
    hc.preimage_mem_nhds ((isOpen_lt continuous_id continuous_const).mem_nhds hneg)]
    with s hsD hsH
  exact not_mem_increasingNearZero hzero hinj hH ha hsD hsH

/-- There is no continuous, slice-injective isotopy from the identity to reflection on
an interval, even with an open time-dependent domain.  The two endpoint laws hold on
one common right interval, and every slice fixes zero. -/
theorem not_isotopy_id_neg_on_line {D : Set (unitInterval × ℝ)}
    (hD : IsOpen D) {H : unitInterval × ℝ → ℝ} (hH : ContinuousOn H D)
    (hD0 : ∀ t, (t, 0) ∈ D) (hzero : ∀ t, H (t, 0) = 0)
    (hinj : ∀ t, InjOn (fun x ↦ H (t, x)) {x | (t, x) ∈ D})
    {a : ℝ} (ha : 0 < a) (haD0 : Icc 0 a ⊆ {x | ((0 : unitInterval), x) ∈ D})
    (haD1 : Icc 0 a ⊆ {x | ((1 : unitInterval), x) ∈ D})
    (h0 : ∀ x ∈ Icc 0 a, H (0, x) = x) (h1 : ∀ x ∈ Icc 0 a, H (1, x) = -x) : False := by
  have ha0 : (0 : unitInterval) ∈ increasingNearZero D H := by
    refine ⟨a, ha, haD0, ?_⟩
    rw [h0 a ⟨ha.le, le_rfl⟩]
    exact ha
  have ha1 : (1 : unitInterval) ∉ increasingNearZero D H := by
    apply not_mem_increasingNearZero hzero hinj hH ha haD1
    rw [h1 a ⟨ha.le, le_rfl⟩]
    exact neg_lt_zero.2 ha
  have hclopen : IsClopen (increasingNearZero D H) :=
    ⟨isOpen_compl_iff.1 (isOpen_compl_increasingNearZero hD hH hD0 hzero hinj),
      isOpen_increasingNearZero hD hH⟩
  rcases isClopen_iff.1 hclopen with hempty | huniv
  · rw [hempty] at ha0
    exact ha0
  · rw [huniv] at ha1
    exact ha1 (mem_univ _)


@[simp] theorem trivialLineHomeomorph_symm_zero :
    trivialLineHomeomorph.symm 0 = zeroSection ℝ (Bundle.Trivial PUnit ℝ) default := by
  apply trivialLineHomeomorph.injective
  simp

private def lineTimeHomeomorph :
    (unitInterval × TotalSpace ℝ (Bundle.Trivial PUnit ℝ)) ≃ₜ (unitInterval × ℝ) :=
  (Homeomorph.refl unitInterval).prodCongr trivialLineHomeomorph

private lemma lineTimeHomeomorph_symm_apply (t : unitInterval) (x : ℝ) :
    lineTimeHomeomorph.symm (t, x) = (t, trivialLineHomeomorph.symm x) := rfl

private lemma injOn_lineTimeHomeomorph
    {D : Set (unitInterval × TotalSpace ℝ (Bundle.Trivial PUnit ℝ))}
    {H : unitInterval × TotalSpace ℝ (Bundle.Trivial PUnit ℝ) → ℝ}
    (hinj : ∀ t, InjOn (fun p ↦ H (t, p)) {p | (t, p) ∈ D}) (t : unitInterval) :
    InjOn (fun x ↦ H (lineTimeHomeomorph.symm (t, x)))
      {x | lineTimeHomeomorph.symm (t, x) ∈ D} := by
  intro x hx y hy hxy
  simp only [lineTimeHomeomorph_symm_apply] at hx hy hxy
  exact trivialLineHomeomorph.symm.injective (hinj t hx hy hxy)

/-- The two concrete tubular identifications above have no strict common-endpoint
isotopy.  This remains false after restricting both endpoint laws to any common right
interval and allowing all intermediate domains to vary. -/
theorem not_isotopy_trivialLineId_trivialLineNeg
    {D : Set (unitInterval × TotalSpace ℝ (Bundle.Trivial PUnit ℝ))}
    (hD : IsOpen D) {H : unitInterval × TotalSpace ℝ (Bundle.Trivial PUnit ℝ) → ℝ}
    (hH : ContinuousOn H D)
    (hD0 : ∀ t, (t, zeroSection ℝ (Bundle.Trivial PUnit ℝ) default) ∈ D)
    (hzero : ∀ t, H (t, zeroSection ℝ (Bundle.Trivial PUnit ℝ) default) = 0)
    (hinj : ∀ t, InjOn (fun p ↦ H (t, p)) {p | (t, p) ∈ D})
    {a : ℝ} (ha : 0 < a)
    (haD0 : Icc 0 a ⊆ {x | ((0 : unitInterval), trivialLineHomeomorph.symm x) ∈ D})
    (haD1 : Icc 0 a ⊆ {x | ((1 : unitInterval), trivialLineHomeomorph.symm x) ∈ D})
    (h0 : ∀ x ∈ Icc 0 a, H (0, trivialLineHomeomorph.symm x) =
      trivialLineId ⟨trivialLineHomeomorph.symm x, mem_univ _⟩)
    (h1 : ∀ x ∈ Icc 0 a, H (1, trivialLineHomeomorph.symm x) =
      trivialLineNeg ⟨trivialLineHomeomorph.symm x, mem_univ _⟩) : False := by
  let D' := lineTimeHomeomorph.symm ⁻¹' D
  let H' := H ∘ lineTimeHomeomorph.symm
  have hD' : IsOpen D' := hD.preimage lineTimeHomeomorph.symm.continuous
  have hH' : ContinuousOn H' D' :=
    hH.comp lineTimeHomeomorph.symm.continuous.continuousOn fun _ hx ↦ hx
  have hD0' : ∀ t, (t, 0) ∈ D' := by
    intro t
    change lineTimeHomeomorph.symm (t, 0) ∈ D
    rw [lineTimeHomeomorph_symm_apply]
    simpa using hD0 t
  have hzero' : ∀ t, H' (t, 0) = 0 := by
    intro t
    change H (lineTimeHomeomorph.symm (t, 0)) = 0
    rw [lineTimeHomeomorph_symm_apply]
    simpa using hzero t
  have hinj' : ∀ t, InjOn (fun x ↦ H' (t, x)) {x | (t, x) ∈ D'} :=
    injOn_lineTimeHomeomorph hinj
  refine not_isotopy_id_neg_on_line hD' hH' hD0' hzero' hinj' ha ?_ ?_ ?_ ?_
  · intro x hx
    change lineTimeHomeomorph.symm (0, x) ∈ D
    rw [lineTimeHomeomorph_symm_apply]
    exact haD0 hx
  · intro x hx
    change lineTimeHomeomorph.symm (1, x) ∈ D
    rw [lineTimeHomeomorph_symm_apply]
    exact haD1 hx
  · intro x hx
    change H (lineTimeHomeomorph.symm (0, x)) = x
    rw [lineTimeHomeomorph_symm_apply]
    simpa [trivialLineId] using h0 x hx
  · intro x hx
    change H (lineTimeHomeomorph.symm (1, x)) = -x
    rw [lineTimeHomeomorph_symm_apply]
    simpa [trivialLineNeg] using h1 x hx

end TauCeti
