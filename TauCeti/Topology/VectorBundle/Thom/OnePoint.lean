/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.VectorBundle.Ball
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.Thom.Space
import TauCeti.Topology.Compactification.OnePoint.Collapse

/-!
# The Thom space over a compact base is the one-point compactification of the total space

Let `E → B` be a vector bundle with continuous fibre norm, whose unit disc bundle is compact. Radial
compression `v ↦ v / √(1 + ‖v‖²)` identifies the total space with the open unit disc bundle, and
induces a homeomorphism

  `Th(E) ≃ₜ OnePoint (TotalSpace F E)`

which sends the basepoint to infinity (`TauCeti.thomSpaceHomeomorphOnePoint`). In particular its
homeomorphism type does not depend on the fibre norm.

The disc bundle is compact for a bundle of finite rank over a compact base, for instance by
`TauCeti.compactSpace_discBundle` when the fibres carry inner products. Over a base which is not
compact the statement fails: the Thom space of the bundle of rank zero is the base with an isolated
point added.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §18.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Set Topology
open scoped OnePoint

universe u

namespace TauCeti

section OpenEmbedding

variable (𝕜 : Type*) {B : Type*} (F : Type*) (E : B → Type*) [NontriviallyNormedField 𝕜]
  [NormedAlgebra ℝ 𝕜] [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, NormedSpace ℝ (E b)]
  [∀ b, IsScalarTower ℝ 𝕜 (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]

/-- Radial compression, as a map from the total space to the unit disc bundle. -/
private def radialDisc (v : TotalSpace F E) : discBundle F E :=
  ⟨v.radialMap, mem_discBundle.2 (TotalSpace.norm_radialMap_lt_one v).le⟩

omit [NormedAddCommGroup F] [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)] in
private theorem range_radialDisc :
    range (radialDisc F E) = {v : discBundle F E | (v : TotalSpace F E) ∉ sphereBundle F E} := by
  ext v
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨w, rfl⟩ h
    exact (TotalSpace.norm_radialMap_lt_one w).ne (mem_sphereBundle.1 h)
  · have hv' : ‖(v : TotalSpace F E).snd‖ < 1 :=
      (mem_discBundle.1 v.property).lt_of_ne fun h ↦ hv (mem_sphereBundle.2 h)
    exact ⟨(v : TotalSpace F E).radialInverse,
      Subtype.ext (TotalSpace.radialMap_inverse _ hv')⟩

include 𝕜 in
/-- Radial compression is an open embedding of the total space into the unit disc bundle. -/
private theorem isOpenEmbedding_radialDisc : IsOpenEmbedding (radialDisc F E) := by
  have hnorm : Continuous fun v : TotalSpace F E ↦ ‖v.snd‖ := ContinuousFiberNorm.continuous_norm
  have hsub : {v : TotalSpace F E | ‖v.snd‖ < 1} ⊆ discBundle F E :=
    fun v hv ↦ mem_discBundle.2 (le_of_lt hv)
  have h := (IsOpenEmbedding.inclusion hsub ((isOpen_lt hnorm continuous_const).preimage
    continuous_subtypeVal)).comp (TotalSpace.radialHomeomorph 𝕜 hnorm).isOpenEmbedding
  convert h using 1
  exact funext fun v ↦ Subtype.ext (TotalSpace.coe_radialHomeomorph 𝕜 hnorm v).symm

end OpenEmbedding

variable (𝕜 : Type*) {B : Type u} (F : Type*) (E : B → Type u) [NontriviallyNormedField 𝕜]
  [NormedAlgebra ℝ 𝕜] [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, NormedSpace ℝ (E b)]
  [∀ b, IsScalarTower ℝ 𝕜 (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [CompactSpace (discBundle F E)]

omit [CompactSpace (discBundle F E)] in
include 𝕜 in
/-- The expansion of the open unit disc bundle, extended by infinity on the unit sphere bundle, is
continuous. The disc bundle need not be Hausdorff; the norm separates the unit sphere bundle from
the compact subsets of the open unit disc bundle. -/
private theorem continuous_onePointCollapse_radialDisc :
    Continuous (onePointCollapse (radialDisc F E) id) := by
  have he := isOpenEmbedding_radialDisc 𝕜 F E
  have hnorm : Continuous fun v : discBundle F E ↦ ‖(v : TotalSpace F E).snd‖ :=
    (ContinuousFiberNorm.continuous_norm (F := F) (E := E)).comp continuous_subtypeVal
  refine (continuous_onePointCollapse_iff he continuous_id).2 fun K hK hKc ↦ ?_
  rw [preimage_id]
  -- The norm is at most some `c < 1` on the image of the compact set `K`.
  obtain ⟨c, hc1, hcK⟩ : ∃ c < 1, ∀ v ∈ K, ‖(radialDisc F E v : TotalSpace F E).snd‖ ≤ c := by
    obtain hK0 | hK0 := K.eq_empty_or_nonempty
    · exact ⟨0, zero_lt_one, by simp [hK0]⟩
    · obtain ⟨w, -, hw⟩ := hKc.exists_isMaxOn hK0 (hnorm.comp he.continuous).continuousOn
      exact ⟨_, TotalSpace.norm_radialMap_lt_one w, hw⟩
  refine isClosed_of_closure_subset fun v hv ↦ ?_
  have hvc : ‖(v : TotalSpace F E).snd‖ ≤ c :=
    closure_minimal (t := {v : discBundle F E | ‖(v : TotalSpace F E).snd‖ ≤ c})
      (image_subset_iff.2 hcK) (isClosed_le hnorm continuous_const) hv
  obtain ⟨w, rfl⟩ : v ∈ range (radialDisc F E) := by
    rw [range_radialDisc]
    exact fun h ↦ (hvc.trans_lt hc1).ne (mem_sphereBundle.1 h)
  exact ⟨w, by rwa [← hK.closure_eq, he.isInducing.closure_eq_preimage_closure_image], rfl⟩

/-- The map `D(E) → OnePoint (TotalSpace F E)` which expands the open unit disc bundle radially and
sends the unit sphere bundle to infinity. -/
private def discToOnePoint : TopCat.of (discBundle F E) ⟶ TopCat.of (OnePoint (TotalSpace F E)) :=
  TopCat.ofHom ⟨onePointCollapse (radialDisc F E) id,
    continuous_onePointCollapse_radialDisc 𝕜 F E⟩

omit [CompactSpace (discBundle F E)] in
private theorem discToOnePoint_radialDisc (v : TotalSpace F E) :
    discToOnePoint 𝕜 F E (radialDisc F E v) = (v : OnePoint (TotalSpace F E)) :=
  onePointCollapse_apply (isOpenEmbedding_radialDisc 𝕜 F E).injective id v

omit [CompactSpace (discBundle F E)] in
private theorem discToOnePoint_of_mem_sphereBundle (v : discBundle F E)
    (hv : (v : TotalSpace F E) ∈ sphereBundle F E) : discToOnePoint 𝕜 F E v = ∞ :=
  onePointCollapse_of_notMem_range (by rw [range_radialDisc]; exact fun h ↦ h hv)

/-- The map `OnePoint (TotalSpace F E) → Th(E)` which compresses radially. -/
private def onePointToThomSpace (z : OnePoint (TotalSpace F E)) : thomSpace F E :=
  z.elim (thomSpaceBasepoint F E) fun v ↦ thomSpaceπ F E (radialDisc F E v)

include 𝕜 in
private theorem continuous_onePointToThomSpace : Continuous (onePointToThomSpace F E) := by
  have he := isOpenEmbedding_radialDisc 𝕜 F E
  have hπ := (thomSpaceπ F E).hom.continuous
  refine (OnePoint.continuous_iff _).2 ⟨fun U hU ↦ ?_, hπ.comp he.continuous⟩
  obtain ⟨V, hVU, hV, hVb⟩ := mem_nhds_iff.1 hU
  -- The complement of a neighbourhood of the basepoint is a compact subset of the open discs.
  have hK : IsClosed (thomSpaceπ F E ⁻¹' V)ᶜ := (hV.preimage hπ).isClosed_compl
  have hKe : (thomSpaceπ F E ⁻¹' V)ᶜ ⊆ range (radialDisc F E) := by
    rw [range_radialDisc]
    intro v hv hvS
    refine hv ?_
    rw [mem_preimage, thomSpaceπ_apply_of_mem_sphereBundle F E v hvS]
    exact hVb
  exact Filter.hasBasis_coclosedCompact.mem_iff.2 ⟨_, ⟨hK.preimage he.continuous,
    he.isInducing.isCompact_preimage' hK.isCompact hKe⟩, fun v hv ↦ hVU (not_not.1 hv)⟩

/-- **The Thom space over a compact base is the one-point compactification of the total space.** For
a vector bundle with continuous fibre norm and compact unit disc bundle, the Thom space is
homeomorphic to the one-point compactification of the total space. The class of `v / √(1 + ‖v‖²)`
corresponds to `v`, and the basepoint to infinity. -/
def thomSpaceHomeomorphOnePoint : thomSpace F E ≃ₜ OnePoint (TotalSpace F E) where
  toFun := thomSpaceDesc (discToOnePoint 𝕜 F E) ∞ (discToOnePoint_of_mem_sphereBundle 𝕜 F E)
  invFun := onePointToThomSpace F E
  left_inv z := by
    obtain ⟨v, rfl⟩ | rfl := exists_thomSpaceπ_or_eq_basepoint F E z
    · rw [thomSpaceπ_desc_apply]
      by_cases hv : (v : TotalSpace F E) ∈ sphereBundle F E
      · rw [discToOnePoint_of_mem_sphereBundle 𝕜 F E v hv,
          thomSpaceπ_apply_of_mem_sphereBundle F E v hv]
        exact OnePoint.elim_infty _ _
      · obtain ⟨w, rfl⟩ : v ∈ range (radialDisc F E) := by rwa [range_radialDisc]
        rw [discToOnePoint_radialDisc]
        exact OnePoint.elim_some _ _ _
    · rw [thomSpaceDesc_basepoint]
      exact OnePoint.elim_infty _ _
  right_inv z := by
    induction z using OnePoint.rec with
    | infty => exact thomSpaceDesc_basepoint _ _ _
    | coe v => exact (thomSpaceπ_desc_apply _ _ _ _).trans (discToOnePoint_radialDisc 𝕜 F E v)
  continuous_toFun := (thomSpaceDesc _ _ _).hom.continuous
  continuous_invFun := continuous_onePointToThomSpace 𝕜 F E

/-- The class of the radial compression `v / √(1 + ‖v‖²)` corresponds to `v`. -/
@[simp]
theorem thomSpaceHomeomorphOnePoint_symm_coe (v : TotalSpace F E) :
    (thomSpaceHomeomorphOnePoint 𝕜 F E).symm v =
      thomSpaceπ F E ⟨v.radialMap,
        mem_discBundle.2 (TotalSpace.norm_radialMap_lt_one v).le⟩ :=
  (rfl)

@[simp]
theorem thomSpaceHomeomorphOnePoint_symm_infty :
    (thomSpaceHomeomorphOnePoint 𝕜 F E).symm ∞ = thomSpaceBasepoint F E :=
  (rfl)

@[simp]
theorem thomSpaceHomeomorphOnePoint_basepoint :
    thomSpaceHomeomorphOnePoint 𝕜 F E (thomSpaceBasepoint F E) = ∞ := by
  rw [← thomSpaceHomeomorphOnePoint_symm_infty 𝕜, Homeomorph.apply_symm_apply]

/-- The class of a vector `v` of norm less than one corresponds to its radial expansion
`v / √(1 - ‖v‖²)`. -/
theorem thomSpaceHomeomorphOnePoint_thomSpaceπ (v : discBundle F E)
    (hv : ‖(v : TotalSpace F E).snd‖ < 1) :
    thomSpaceHomeomorphOnePoint 𝕜 F E (thomSpaceπ F E v) =
      ((v : TotalSpace F E).radialInverse : OnePoint (TotalSpace F E)) := by
  rw [← Homeomorph.eq_symm_apply, thomSpaceHomeomorphOnePoint_symm_coe]
  exact congrArg _ (Subtype.ext (TotalSpace.radialMap_inverse _ hv).symm)

end TauCeti
