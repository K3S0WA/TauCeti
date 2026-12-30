/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Constructions.ReducedSuspension
public import TauCeti.Topology.FiberBundle.Prod
public import TauCeti.Topology.VectorBundle.Thom.Space

/-!
# The Thom space of a bundle plus a trivial line bundle is a suspension

Let `E → B` be a bundle with normed fibres. The Thom space of the direct sum `ℝ ⊕ E` with the
trivial line bundle is the reduced suspension of the Thom space of `E`:

  `Th(ℝ ⊕ E) ≃ₜ Σ Th(E)`,   `[(t, v)] ↦ [([v], (1 + t) / 2)]`

(`TauCeti.thomSpaceTrivialProdHomeomorph`), natural in norm-preserving maps
(`TauCeti.thomSpaceTrivialProdHomeomorph_naturality`). There is no condition on the base, and the
fibres need no linear structure.

## Conventions

The sum `ℝ ⊕ E` is Mathlib's fibrewise product `Bundle.Trivial B ℝ ×ᵇ E`, whose fibres carry the
maximum norm. So its unit disc bundle is `[-1, 1] × D(E)`, and its unit sphere bundle is
`{±1} × D(E) ∪ [-1, 1] × S(E)`, which is what the suspension collapses.

The reduced suspension is `TauCeti.ReducedSuspension`, the quotient of `X × I` by
`X × {0, 1} ∪ {x₀} × I`: the suspension coordinate is the second factor. It is the trivial
coordinate `t`, rescaled from `[-1, 1]` to `[0, 1]` preserving the orientation. The trivial summand
stands on the left and the suspension coordinate on the right, which matters for signs when the
construction is iterated.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §18.
* M. F. Atiyah, *Thom complexes*, Proceedings of the London Mathematical Society (3) 11 (1961),
  291–310.
-/

public section

noncomputable section

open Bundle CategoryTheory Set Topology
open scoped unitInterval

universe u

namespace TauCeti

variable {B : Type u} {F : Type*} {E : B → Type u} [∀ b, NormedAddCommGroup (E b)]
  [TopologicalSpace (TotalSpace F E)]

section TrivialProd

variable [TopologicalSpace B] (hproj : Continuous (TotalSpace.proj : TotalSpace F E → B))

variable (F E) in
/-- The unit disc bundle of `ℝ ⊕ E`, with the maximum norm on the fibres, is the product of the unit
disc bundle of `E` with the interval, the vector `(t, v)` corresponding to `(v, (1 + t) / 2)`. -/
def discBundleTrivialProdHomeomorph :
    discBundle (ℝ × F) (Trivial B ℝ ×ᵇ E) ≃ₜ discBundle F E × I where
  toFun v := ⟨⟨⟨v.val.proj, v.val.snd.2⟩, mem_discBundle.2
      ((norm_snd_le v.val.snd).trans (mem_discBundle.1 v.property))⟩,
    ⟨(1 + v.val.snd.1) / 2, by
      have := abs_le.1 ((norm_fst_le v.val.snd).trans (mem_discBundle.1 v.property))
      constructor <;> linarith⟩⟩
  invFun p := ⟨⟨p.1.val.proj, (2 * p.2 - 1 : ℝ), p.1.val.snd⟩, mem_discBundle.2
    (max_le (abs_le.2 ⟨by linarith [p.2.property.1], by linarith [p.2.property.2]⟩)
      (mem_discBundle.1 p.1.property))⟩
  left_inv v := by
    refine Subtype.ext ?_
    obtain ⟨⟨b, t, v⟩, hv⟩ := v
    refine congrArg (fun r ↦ (⟨b, r, v⟩ : TotalSpace (ℝ × F) (Trivial B ℝ ×ᵇ E))) ?_
    -- The two maps are unfolded on the coordinate `t`.
    change 2 * ((1 + t) / 2) - 1 = t
    ring
  right_inv p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    -- The two maps are unfolded on the coordinate in `I`.
    change (1 + (2 * (p.2 : ℝ) - 1)) / 2 = p.2
    ring
  continuous_toFun := by
    have h := FiberBundle.Prod.continuous_trivial_prod_iff.1
      (continuous_subtypeVal (p := (· ∈ discBundle (ℝ × F) (Trivial B ℝ ×ᵇ E))))
    exact (h.2.2.subtype_mk _).prodMk (((continuous_const.add h.2.1).div_const 2).subtype_mk _)
  continuous_invFun := by
    have h : Continuous fun p : discBundle F E × I ↦ (p.1 : TotalSpace F E) :=
      continuous_subtypeVal.comp continuous_fst
    refine Continuous.subtype_mk (FiberBundle.Prod.continuous_trivial_prod_iff.2 ⟨?_, ?_, h⟩) _
    · exact hproj.comp h
    · exact (continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).sub continuous_const

@[simp]
theorem coe_discBundleTrivialProdHomeomorph_fst (v : discBundle (ℝ × F) (Trivial B ℝ ×ᵇ E)) :
    ((discBundleTrivialProdHomeomorph F E hproj v).1 : TotalSpace F E) =
      ⟨v.val.proj, v.val.snd.2⟩ :=
  (rfl)

@[simp]
theorem coe_discBundleTrivialProdHomeomorph_snd (v : discBundle (ℝ × F) (Trivial B ℝ ×ᵇ E)) :
    ((discBundleTrivialProdHomeomorph F E hproj v).2 : ℝ) = (1 + v.val.snd.1) / 2 :=
  (rfl)

@[simp]
theorem coe_discBundleTrivialProdHomeomorph_symm (p : discBundle F E × I) :
    ((discBundleTrivialProdHomeomorph F E hproj).symm p :
        TotalSpace (ℝ × F) (Trivial B ℝ ×ᵇ E)) =
      ⟨p.1.val.proj, (2 * p.2 - 1 : ℝ), p.1.val.snd⟩ :=
  (rfl)

/-- The unit sphere bundle of `ℝ ⊕ E` corresponds to the subspace `S(E) × I ∪ D(E) × {0, 1}`. -/
theorem mem_sphereBundle_trivial_prod_iff (v : discBundle (ℝ × F) (Trivial B ℝ ×ᵇ E)) :
    (v : TotalSpace (ℝ × F) (Trivial B ℝ ×ᵇ E)) ∈ sphereBundle (ℝ × F) (Trivial B ℝ ×ᵇ E) ↔
      ((discBundleTrivialProdHomeomorph F E hproj v).1 : TotalSpace F E) ∈ sphereBundle F E ∨
        (discBundleTrivialProdHomeomorph F E hproj v).2 = 0 ∨
          (discBundleTrivialProdHomeomorph F E hproj v).2 = 1 := by
  obtain ⟨⟨b, t, v⟩, hv⟩ := v
  have hv' : max |t| ‖v‖ ≤ 1 := mem_discBundle.1 hv
  obtain ⟨ht, hv'⟩ := max_le_iff.1 hv'
  rw [mem_sphereBundle, mem_sphereBundle, Subtype.ext_iff, Subtype.ext_iff,
    coe_discBundleTrivialProdHomeomorph_fst, coe_discBundleTrivialProdHomeomorph_snd]
  -- The norm of the pair `(t, v)` is unfolded.
  change max |t| ‖v‖ = 1 ↔ ‖v‖ = 1 ∨ (1 + t) / 2 = 0 ∨ (1 + t) / 2 = 1
  have h₀ : (1 + t) / 2 = 0 ↔ t = -1 := by constructor <;> intro h <;> linarith
  have h₁ : (1 + t) / 2 = 1 ↔ t = 1 := by constructor <;> intro h <;> linarith
  rw [h₀, h₁, or_comm (a := t = -1), ← abs_eq zero_le_one]
  constructor
  · intro h
    obtain h' | h' := max_choice |t| ‖v‖
    · exact Or.inr (h'.symm.trans h)
    · exact Or.inl (h'.symm.trans h)
  · rintro (h | h)
    · rw [h, max_eq_right ht]
    · rw [h, max_eq_left hv']

variable (F E) in
/-- The map `Σ Th(E) → Th(ℝ ⊕ E)` sending `[([v], s)]` to the class of `(2 s - 1, v)`. -/
private def suspensionToThomSpace :
    C(ReducedSuspension (thomSpace F E) (thomSpaceBasepoint F E),
      thomSpace (ℝ × F) (Trivial B ℝ ×ᵇ E)) :=
  ReducedSuspension.lift
    ⟨fun p ↦ thomSpaceDesc
      (TopCat.ofHom ⟨fun v ↦ thomSpaceπ _ _ ((discBundleTrivialProdHomeomorph F E hproj).symm
        (v, p.2)), (thomSpaceπ _ _).hom.continuous.comp
          ((Homeomorph.continuous _).comp (.prodMk_left _))⟩)
      (thomSpaceBasepoint _ _)
      (fun v hv ↦ thomSpaceπ_apply_of_mem_sphereBundle _ _ _
        ((mem_sphereBundle_trivial_prod_iff hproj _).2 (Or.inl (by simpa using hv)))) p.1, by
      refine continuous_thomSpace_prod_iff.2 ⟨?_, ?_⟩
      · simp only [thomSpaceπ_desc_apply]
        exact (thomSpaceπ _ _).hom.continuous.comp (Homeomorph.continuous _)
      · simp only [thomSpaceDesc_basepoint]
        exact continuous_const⟩
    (thomSpaceBasepoint _ _) (by
      rintro ⟨z, s⟩ h
      obtain ⟨v, rfl⟩ | rfl := exists_thomSpaceπ_or_eq_basepoint F E z
      · refine (thomSpaceπ_desc_apply _ _ _ v).trans
          (thomSpaceπ_apply_of_mem_sphereBundle _ _ _
            ((mem_sphereBundle_trivial_prod_iff hproj _).2 ?_))
        rw [Homeomorph.apply_symm_apply]
        exact (mem_reducedSuspensionLocus.1 h).imp_left (thomSpaceπ_eq_basepoint_iff F E v).1
      · exact thomSpaceDesc_basepoint _ _ _)

private theorem suspensionToThomSpace_mk (v : discBundle F E) (s : I) :
    suspensionToThomSpace F E hproj (.mk (thomSpaceπ F E v, s)) =
      thomSpaceπ _ _ ((discBundleTrivialProdHomeomorph F E hproj).symm (v, s)) :=
  (ReducedSuspension.lift_mk _ _ _ _).trans (thomSpaceπ_desc_apply _ _ _ v)

variable (F E) in
/-- **The Thom space of `ℝ ⊕ E` is the reduced suspension of the Thom space of `E`**, for a bundle
`E` with normed fibres and continuous projection, over any base. The class of `(t, v)` corresponds
to `[([v], (1 + t) / 2)]`. The fibres of `ℝ ⊕ E` carry the maximum norm. -/
def thomSpaceTrivialProdHomeomorph :
    thomSpace (ℝ × F) (Trivial B ℝ ×ᵇ E) ≃ₜ
      ReducedSuspension (thomSpace F E) (thomSpaceBasepoint F E) where
  toFun := thomSpaceDesc (Y := TopCat.of (ReducedSuspension (thomSpace F E) _))
    (TopCat.ofHom ⟨fun v ↦ .mk (thomSpaceπ F E (discBundleTrivialProdHomeomorph F E hproj v).1,
      (discBundleTrivialProdHomeomorph F E hproj v).2), by fun_prop⟩)
    .basepoint fun v hv ↦ ReducedSuspension.mk_eq_basepoint
      (mem_reducedSuspensionLocus.2 (((mem_sphereBundle_trivial_prod_iff hproj v).1 hv).imp_left
        (thomSpaceπ_eq_basepoint_iff F E _).2))
  invFun := suspensionToThomSpace F E hproj
  left_inv z := by
    obtain ⟨v, rfl⟩ | rfl := exists_thomSpaceπ_or_eq_basepoint _ _ z
    · rw [thomSpaceπ_desc_apply]
      exact (suspensionToThomSpace_mk hproj _ _).trans
        (congrArg _ (Homeomorph.symm_apply_apply _ v))
    · rw [thomSpaceDesc_basepoint]
      exact ReducedSuspension.lift_basepoint _ _ _
  right_inv z := by
    obtain ⟨⟨z, s⟩, rfl⟩ := ReducedSuspension.mk_surjective z
    obtain ⟨v, rfl⟩ | rfl := exists_thomSpaceπ_or_eq_basepoint _ _ z
    · rw [suspensionToThomSpace_mk, thomSpaceπ_desc_apply]
      -- Evaluate the continuous map on discs, to see the disc homeomorphism after its inverse.
      change ReducedSuspension.mk _ = _
      rw [Homeomorph.apply_symm_apply]
    · rw [ReducedSuspension.mk_basepoint, suspensionToThomSpace, ReducedSuspension.lift_basepoint,
        thomSpaceDesc_basepoint]
  continuous_toFun := (thomSpaceDesc _ _ _).hom.continuous
  continuous_invFun := (suspensionToThomSpace F E hproj).continuous

@[simp]
theorem thomSpaceTrivialProdHomeomorph_thomSpaceπ
    (v : discBundle (ℝ × F) (Trivial B ℝ ×ᵇ E)) :
    thomSpaceTrivialProdHomeomorph F E hproj (thomSpaceπ _ _ v) =
      .mk (thomSpaceπ F E (discBundleTrivialProdHomeomorph F E hproj v).1,
        (discBundleTrivialProdHomeomorph F E hproj v).2) :=
  thomSpaceπ_desc_apply _ _ _ v

@[simp]
theorem thomSpaceTrivialProdHomeomorph_basepoint :
    thomSpaceTrivialProdHomeomorph F E hproj (thomSpaceBasepoint _ _) = .basepoint :=
  thomSpaceDesc_basepoint _ _ _

@[simp]
theorem thomSpaceTrivialProdHomeomorph_symm_mk (v : discBundle F E) (s : I) :
    (thomSpaceTrivialProdHomeomorph F E hproj).symm (.mk (thomSpaceπ F E v, s)) =
      thomSpaceπ _ _ ((discBundleTrivialProdHomeomorph F E hproj).symm (v, s)) :=
  suspensionToThomSpace_mk hproj v s

@[simp]
theorem thomSpaceTrivialProdHomeomorph_symm_basepoint :
    (thomSpaceTrivialProdHomeomorph F E hproj).symm .basepoint = thomSpaceBasepoint _ _ :=
  ReducedSuspension.lift_basepoint _ _ _

end TrivialProd

section Naturality

variable [TopologicalSpace B] (hproj : Continuous (TotalSpace.proj : TotalSpace F E → B))
  {B' : Type u} [TopologicalSpace B'] {F' : Type*} {E' : B' → Type u}
  [∀ b, NormedAddCommGroup (E' b)] [TopologicalSpace (TotalSpace F' E')]
  (hproj' : Continuous (TotalSpace.proj : TotalSpace F' E' → B'))
  (f : C(TotalSpace F E, TotalSpace F' E'))

/-- The sum `id ⊕ f`, `(t, v) ↦ (t, f v)`, of the identity of the trivial line bundle and a map `f`
of total spaces. -/
def trivialProdMap :
    C(TotalSpace (ℝ × F) (Trivial B ℝ ×ᵇ E), TotalSpace (ℝ × F') (Trivial B' ℝ ×ᵇ E')) where
  toFun v := ⟨(f ⟨v.proj, v.snd.2⟩).proj, v.snd.1, (f ⟨v.proj, v.snd.2⟩).snd⟩
  continuous_toFun := by
    have h := FiberBundle.Prod.continuous_trivial_prod_iff.1
      (continuous_id (X := TotalSpace (ℝ × F) (Trivial B ℝ ×ᵇ E)))
    have h' := f.continuous.comp h.2.2
    exact FiberBundle.Prod.continuous_trivial_prod_iff.2 ⟨hproj'.comp h', h.2.1, h'⟩

omit [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedAddCommGroup (E' b)] in
theorem trivialProdMap_apply (v : TotalSpace (ℝ × F) (Trivial B ℝ ×ᵇ E)) :
    trivialProdMap hproj' f v =
      ⟨(f ⟨v.proj, v.snd.2⟩).proj, v.snd.1, (f ⟨v.proj, v.snd.2⟩).snd⟩ :=
  (rfl)

variable {f}

/-- If `f` preserves norms, then so does `id ⊕ f`, for the maximum norm. -/
theorem norm_trivialProdMap (hf : ∀ v, ‖(f v).snd‖ = ‖v.snd‖)
    (v : TotalSpace (ℝ × F) (Trivial B ℝ ×ᵇ E)) :
    ‖(trivialProdMap hproj' f v).snd‖ = ‖v.snd‖ :=
  congrArg (max ‖v.snd.1‖) (hf ⟨v.proj, v.snd.2⟩)

/-- **Naturality of the suspension homeomorphism** in norm-preserving maps, over any map of the
bases. -/
theorem thomSpaceTrivialProdHomeomorph_naturality (hf : ∀ v, ‖(f v).snd‖ = ‖v.snd‖)
    (z : thomSpace (ℝ × F) (Trivial B ℝ ×ᵇ E)) :
    thomSpaceTrivialProdHomeomorph F' E' hproj'
        (thomSpaceMap (trivialProdMap hproj' f) (norm_trivialProdMap hproj' hf) z) =
      ReducedSuspension.map (thomSpaceMap f hf).hom (thomSpaceMap_basepoint f hf)
        (thomSpaceTrivialProdHomeomorph F E hproj z) := by
  obtain ⟨v, rfl⟩ | rfl := exists_thomSpaceπ_or_eq_basepoint _ _ z
  · rw [thomSpaceMap_thomSpaceπ, thomSpaceTrivialProdHomeomorph_thomSpaceπ,
      thomSpaceTrivialProdHomeomorph_thomSpaceπ, ReducedSuspension.map_mk]
    refine congrArg ReducedSuspension.mk (Prod.ext ?_ ?_)
    · exact (thomSpaceMap_thomSpaceπ f hf (discBundleTrivialProdHomeomorph F E hproj v).1).symm
    · -- The two suspension coordinates are computed from the same number.
      rfl
  · rw [thomSpaceMap_basepoint, thomSpaceTrivialProdHomeomorph_basepoint,
      thomSpaceTrivialProdHomeomorph_basepoint, ReducedSuspension.map_basepoint]

end Naturality

end TauCeti
