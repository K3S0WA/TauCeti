/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Section

/-!
# Equivariant maps out of a principal bundle as sections

Let `Q` be a principal `G`-bundle over `B` and let `Z` be a space with a continuous right action of
`G`. An equivariant map from the total space of `Q` to `Z` is the same as a section of the bundle
`Q ×_G Z` associated with the left action `g • z = z • g⁻¹`
(`TauCeti.AssociatedBundle.mulActionOfRight`): the map `F` corresponds to the section with value
`[q, F q]` at the base point of `q`.

This file gives the two directions in the form needed to construct and extend equivariant maps: an
equivariant map defined over a subset `A` of the base gives a continuous section over `A`
(`TauCeti.AssociatedBundle.exists_section_of_equivariantOn`), and a continuous section over the
whole base gives a continuous equivariant map
(`TauCeti.AssociatedBundle.exists_equivariantMap_of_section`). For maps to a left `G`-space, defined
on the whole total space, the correspondence is
`TauCeti.AssociatedBundle.continuousSectionEquiv`.
-/

public section

open Bundle Filter MulOpposite Set Topology

namespace TauCeti.AssociatedBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
  {B : Type*} [TopologicalSpace B] {Q : B → Type*}
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  {Z : Type*} [TopologicalSpace Z] [MulAction Gᵐᵒᵖ Z] [ContinuousSMul Gᵐᵒᵖ Z]

/-- The left action of `G` on a right `G`-space in which `g` acts by `g⁻¹`. -/
abbrev mulActionOfRight (G Z : Type*) [Group G] [MulAction Gᵐᵒᵖ Z] : MulAction G Z :=
  .compHom Z (MulEquiv.inv' G).toMonoidHom

attribute [local instance] mulActionOfRight

omit [TopologicalSpace G] [TopologicalSpace Z] [ContinuousSMul Gᵐᵒᵖ Z] [ContinuousInv G] in
/-- In the left action `mulActionOfRight`, the element `g` acts as `g⁻¹` does on the right. -/
theorem mulActionOfRight_smul (g : G) (z : Z) : g • z = op g⁻¹ • z := rfl

/-- The left action given by a continuous right action is continuous. -/
theorem continuousSMul_mulActionOfRight : ContinuousSMul G Z :=
  ⟨(continuous_op.comp continuous_fst.inv).smul continuous_snd⟩

attribute [local instance] continuousSMul_mulActionOfRight

/-- **An equivariant map over a subset of the base defines a section over it.** If `F` is
equivariant and continuous on the part of `Q` over `A`, then the classes `[q, F q]` define a section
of `Q ×_G Z` which is continuous on `A`. -/
theorem exists_section_of_equivariantOn {A : Set B} {F : TotalSpace G Q → Z}
    (hc : ContinuousOn F (π G Q ⁻¹' A))
    (hF : ∀ (g : G) (q : TotalSpace G Q), q.proj ∈ A → F (op g • q) = op g • F q) :
    ∃ s : ∀ b, AssociatedBundle G Q Z b,
      (Continuous fun a : A ↦ (⟨a, s a⟩ : TotalSpace Z (AssociatedBundle G Q Z))) ∧
        ∀ q : TotalSpace G Q, q.proj ∈ A → mk G q.snd (F q) = s q.proj := by
  have := nonempty_fiber_of_nonempty G Q
  let q₀ (b : B) : Q b := Classical.arbitrary _
  have hs (q : TotalSpace G Q) (hq : q.proj ∈ A) :
      mk G q.snd (F q) = mk G (q₀ q.proj) (F ⟨q.proj, q₀ q.proj⟩) := by
    refine mk_eq_mk_iff.2 ?_
    have h : F ⟨q.proj, q₀ q.proj⟩ =
        op (PrincipalBundle.division G q.snd (q₀ q.proj)) • F q :=
      (congrArg F (PrincipalBundle.smul_division_mk q.snd (q₀ q.proj))).symm.trans (hF _ q hq)
    rw [mulActionOfRight_smul, h, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  refine ⟨fun b ↦ mk G (q₀ b) (F ⟨b, q₀ b⟩), continuous_iff_continuousAt.2 fun a₀ ↦ ?_, hs⟩
  -- Near `a₀` compute the section with a continuous local section of `Q`.
  set τ := trivializationAt G Q (a₀ : B)
  have hq : ContinuousAt (fun a : A ↦ TotalSpace.mk' G (a : B) (τ.symm a 1)) a₀ :=
    (τ.continuousAt_totalSpaceMk_symm (mem_baseSet_trivializationAt G Q _) 1).comp
      continuous_subtypeVal.continuousAt
  have hv : ContinuousAt (fun a : A ↦ F ⟨a, τ.symm a 1⟩) a₀ :=
    (hc ⟨a₀, τ.symm a₀ 1⟩ a₀.property).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hq, .of_forall fun a ↦ a.property⟩)
  exact (hq.totalSpaceMk_associatedBundleMk hv).congr (.of_forall fun a ↦
    congrArg (TotalSpace.mk (a : B)) (hs ⟨a, τ.symm a 1⟩ a.property))

/-- **A section of the associated bundle defines an equivariant map.** For a continuous section `s`
of `Q ×_G Z` there is a continuous equivariant map `F` from the total space of `Q` to `Z` with
`[q, F q] = s q.proj`. -/
theorem exists_equivariantMap_of_section (s : ∀ b, AssociatedBundle G Q Z b)
    (hs : Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace Z (AssociatedBundle G Q Z))) :
    ∃ F : C(TotalSpace G Q, Z), (∀ (g : G) (q : TotalSpace G Q), F (op g • q) = op g • F q) ∧
      ∀ q : TotalSpace G Q, mk G q.snd (F q) = s q.proj := by
  refine ⟨⟨sectionFunction s, continuous_sectionFunction s hs⟩, fun g q ↦ ?_,
    fun q ↦ mk_sectionFunction s q.snd⟩
  exact (sectionFunction_smul s q.snd g).trans
    ((mulActionOfRight_smul _ _).trans (by rw [inv_inv]; rfl))

omit [TopologicalSpace B] in
/-- A point of a total space over `b` is given by a point of the fibre over `b`. -/
theorem _root_.Bundle.TotalSpace.exists_eq_mk {F : Type*} {E : B → Type*} {y : TotalSpace F E}
    {b : B} (h : y.proj = b) : ∃ v : E b, y = ⟨b, v⟩ := by
  subst h
  exact ⟨y.snd, rfl⟩

end TauCeti.AssociatedBundle
