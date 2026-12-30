/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Constructions.SmashSpace
public import TauCeti.Topology.VectorBundle.Thom.Space
import TauCeti.Topology.FiberBundle.Prod
import TauCeti.Topology.FiberBundle.Pullback

/-!
# The Thom space of an external direct sum is a smash product

Let `E → B` and `E' → B'` be bundles with normed fibres. The external direct sum `E ⊠ E'` is the
bundle over `B × B'` with fibre `E_b × E'_b'` over `(b, b')`, the fibrewise product of the pullbacks
of `E` and `E'`. With the maximum norm on its fibres, its unit disc bundle is `D(E) × D(E')`, and
its unit sphere bundle is `S(E) × D(E') ∪ D(E) × S(E')`. This gives a homeomorphism

  `Th(E ⊠ E') ≃ₜ Th(E) ∧ Th(E')`,   `[(v, w)] ↦ [[v], [w]]`

(`TauCeti.thomSpaceExternalProdHomeomorph`), so `Th(E ⊠ E')` is the quotient of `Th(E) × Th(E')` by
the wedge.

The map from left to right is always continuous (`TauCeti.thomSpaceExternalProdMap`) and bijective,
and it is natural in norm-preserving maps (`TauCeti.thomSpaceExternalProdMap_naturality`).
For its inverse, the product of the two collapse maps has to be a quotient map, which needs local
compactness; we assume that `Th(E)` and `D(E')` are locally compact. For vector bundles of finite
rank this holds if `B` is compact Hausdorff and `B'` is locally compact: then `Th(E)` is compact
Hausdorff (`TauCeti.compactSpace_thomSpace`, `TauCeti.t2Space_thomSpace`), and `D(E')` is closed in
the total space, which is locally compact.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §18.
* M. F. Atiyah, *Thom complexes*, Proceedings of the London Mathematical Society (3) 11 (1961),
  291–310.
-/

public section

noncomputable section

open Bundle CategoryTheory Set Topology

universe u

namespace TauCeti

variable {B : Type u} [TopologicalSpace B] {F : Type*} {E : B → Type u}
  [∀ b, NormedAddCommGroup (E b)] [TopologicalSpace (TotalSpace F E)]
  {B' : Type u} [TopologicalSpace B'] {F' : Type*} {E' : B' → Type u}
  [∀ b, NormedAddCommGroup (E' b)] [TopologicalSpace (TotalSpace F' E')]

/-- The unit disc bundle of the external direct sum `E ⊠ E'` over `B × B'`, with the maximum norm on
the fibres, is the product of the unit disc bundles. -/
def discBundleExternalProdHomeomorph (hE : Continuous (TotalSpace.proj : TotalSpace F E → B))
    (hE' : Continuous (TotalSpace.proj : TotalSpace F' E' → B')) :
    discBundle (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E')) ≃ₜ
      discBundle F E × discBundle F' E' where
  toFun v := (⟨⟨v.val.proj.1, v.val.snd.1⟩, mem_discBundle.2
      ((norm_fst_le v.val.snd).trans (mem_discBundle.1 v.property))⟩,
    ⟨⟨v.val.proj.2, v.val.snd.2⟩, mem_discBundle.2
      ((norm_snd_le v.val.snd).trans (mem_discBundle.1 v.property))⟩)
  invFun p := ⟨⟨(p.1.val.proj, p.2.val.proj), p.1.val.snd, p.2.val.snd⟩,
    mem_discBundle.2 (max_le (mem_discBundle.1 p.1.property) (mem_discBundle.1 p.2.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h := FiberBundle.Prod.continuous_iff.1 (continuous_subtypeVal
      (p := (· ∈ discBundle (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E')))))
    exact ((Pullback.continuous_iff.1 h.1).2.subtype_mk _).prodMk
      ((Pullback.continuous_iff.1 h.2).2.subtype_mk _)
  continuous_invFun := by
    have h : Continuous fun p : discBundle F E × discBundle F' E' ↦ (p.1 : TotalSpace F E) :=
      continuous_subtypeVal.comp continuous_fst
    have h' : Continuous fun p : discBundle F E × discBundle F' E' ↦ (p.2 : TotalSpace F' E') :=
      continuous_subtypeVal.comp continuous_snd
    have hproj := (hE.comp h).prodMk (hE'.comp h')
    exact (FiberBundle.Prod.continuous_iff.2 ⟨Pullback.continuous_iff.2 ⟨hproj, h⟩,
      Pullback.continuous_iff.2 ⟨hproj, h'⟩⟩).subtype_mk _

section DiscBundle

variable (hE : Continuous (TotalSpace.proj : TotalSpace F E → B))
  (hE' : Continuous (TotalSpace.proj : TotalSpace F' E' → B'))

@[simp]
theorem coe_discBundleExternalProdHomeomorph_fst
    (v : discBundle (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E'))) :
    ((discBundleExternalProdHomeomorph hE hE' v).1 : TotalSpace F E) =
      ⟨v.val.proj.1, v.val.snd.1⟩ :=
  (rfl)

@[simp]
theorem coe_discBundleExternalProdHomeomorph_snd
    (v : discBundle (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E'))) :
    ((discBundleExternalProdHomeomorph hE hE' v).2 : TotalSpace F' E') =
      ⟨v.val.proj.2, v.val.snd.2⟩ :=
  (rfl)

@[simp]
theorem coe_discBundleExternalProdHomeomorph_symm (p : discBundle F E × discBundle F' E') :
    ((discBundleExternalProdHomeomorph hE hE').symm p :
        TotalSpace (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E'))) =
      ⟨(p.1.val.proj, p.2.val.proj), p.1.val.snd, p.2.val.snd⟩ :=
  (rfl)

/-- The unit sphere bundle of the external direct sum corresponds to the subspace
`S(E) × D(E') ∪ D(E) × S(E')`. -/
theorem mem_sphereBundle_externalProd_iff
    (v : discBundle (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E'))) :
    (v : TotalSpace (F × F') _) ∈
        sphereBundle (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E')) ↔
      ((discBundleExternalProdHomeomorph hE hE' v).1 : TotalSpace F E) ∈ sphereBundle F E ∨
        ((discBundleExternalProdHomeomorph hE hE' v).2 : TotalSpace F' E') ∈
          sphereBundle F' E' := by
  obtain ⟨⟨b, v, w⟩, h⟩ := v
  have h' : max ‖v‖ ‖w‖ ≤ 1 := mem_discBundle.1 h
  obtain ⟨hv, hw⟩ := max_le_iff.1 h'
  rw [mem_sphereBundle, mem_sphereBundle, mem_sphereBundle]
  -- The norm of the pair `(v, w)` is unfolded.
  change max ‖v‖ ‖w‖ = 1 ↔ ‖v‖ = 1 ∨ ‖w‖ = 1
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain h' | h' := max_choice ‖v‖ ‖w‖
    · exact Or.inl (h'.symm.trans h)
    · exact Or.inr (h'.symm.trans h)
  · rintro (h | h)
    · rw [h, max_eq_left hw]
    · rw [h, max_eq_right hv]

/-- The comparison map `Th(E ⊠ E') → Th(E) ∧ Th(E')`, `[(v, w)] ↦ [[v], [w]]`. It is a homeomorphism
under a local compactness condition (`TauCeti.thomSpaceExternalProdHomeomorph`). -/
def thomSpaceExternalProdMap :
    thomSpace (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E')) ⟶
      TopCat.of (SmashSpace (thomSpace F E) (thomSpaceBasepoint F E) (thomSpace F' E')
        (thomSpaceBasepoint F' E')) :=
  thomSpaceDesc
    (TopCat.ofHom ⟨fun v ↦ .mk (thomSpaceπ F E (discBundleExternalProdHomeomorph hE hE' v).1,
      thomSpaceπ F' E' (discBundleExternalProdHomeomorph hE hE' v).2), by fun_prop⟩)
    .basepoint fun v hv ↦ SmashSpace.mk_eq_basepoint_iff.2
      (((mem_sphereBundle_externalProd_iff hE hE' v).1 hv).imp
        (thomSpaceπ_eq_basepoint_iff F E _).2 (thomSpaceπ_eq_basepoint_iff F' E' _).2)

@[simp]
theorem thomSpaceExternalProdMap_thomSpaceπ
    (v : discBundle (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E'))) :
    thomSpaceExternalProdMap hE hE' (thomSpaceπ _ _ v) =
      .mk (thomSpaceπ F E (discBundleExternalProdHomeomorph hE hE' v).1,
        thomSpaceπ F' E' (discBundleExternalProdHomeomorph hE hE' v).2) :=
  thomSpaceπ_desc_apply _ _ _ v

@[simp]
theorem thomSpaceExternalProdMap_basepoint :
    thomSpaceExternalProdMap hE hE' (thomSpaceBasepoint _ _) = .basepoint :=
  thomSpaceDesc_basepoint _ _ _

/-- The comparison map `Th(E ⊠ E') → Th(E) ∧ Th(E')` is bijective, with no condition on the
spaces. -/
theorem bijective_thomSpaceExternalProdMap :
    Function.Bijective (thomSpaceExternalProdMap hE hE') := by
  refine ⟨fun z z' h ↦ ?_, fun z ↦ ?_⟩
  · have key (v : discBundle (F × F')
        ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E'))) :
        thomSpaceExternalProdMap hE hE' (thomSpaceπ _ _ v) = .basepoint ↔
          thomSpaceπ _ _ v = thomSpaceBasepoint _ _ := by
      rw [thomSpaceExternalProdMap_thomSpaceπ, SmashSpace.mk_eq_basepoint_iff,
        thomSpaceπ_eq_basepoint_iff, thomSpaceπ_eq_basepoint_iff, thomSpaceπ_eq_basepoint_iff,
        mem_sphereBundle_externalProd_iff hE hE']
    obtain ⟨v, rfl⟩ | rfl := exists_thomSpaceπ_or_eq_basepoint _ _ z
    · obtain ⟨w, rfl⟩ | rfl := exists_thomSpaceπ_or_eq_basepoint _ _ z'
      · by_cases hv : thomSpaceπ _ _ v = thomSpaceBasepoint _ _
        · rw [hv, eq_comm, ← key, ← h, key, hv]
        · have h₁ := mt (key v).1 hv
          rw [thomSpaceExternalProdMap_thomSpaceπ, SmashSpace.mk_eq_basepoint_iff, not_or,
            thomSpaceπ_eq_basepoint_iff, thomSpaceπ_eq_basepoint_iff] at h₁
          rw [thomSpaceExternalProdMap_thomSpaceπ, thomSpaceExternalProdMap_thomSpaceπ,
            SmashSpace.mk_eq_mk_iff, Prod.mk.injEq, thomSpaceπ_eq_iff, thomSpaceπ_eq_iff,
            thomSpaceπ_eq_basepoint_iff, thomSpaceπ_eq_basepoint_iff] at h
          have : discBundleExternalProdHomeomorph hE hE' v =
              discBundleExternalProdHomeomorph hE hE' w := Prod.ext (by tauto) (by tauto)
          rw [(discBundleExternalProdHomeomorph hE hE').injective this]
      · rw [thomSpaceExternalProdMap_basepoint] at h
        exact (key v).1 h
    · obtain ⟨w, rfl⟩ | rfl := exists_thomSpaceπ_or_eq_basepoint _ _ z'
      · rw [thomSpaceExternalProdMap_basepoint] at h
        exact ((key w).1 h.symm).symm
      · rfl
  · obtain ⟨⟨x, y⟩, rfl⟩ := SmashSpace.mk_surjective z
    obtain ⟨v, rfl⟩ | rfl := exists_thomSpaceπ_or_eq_basepoint F E x
    · obtain ⟨w, rfl⟩ | rfl := exists_thomSpaceπ_or_eq_basepoint F' E' y
      · refine ⟨thomSpaceπ _ _ ((discBundleExternalProdHomeomorph hE hE').symm (v, w)), ?_⟩
        rw [thomSpaceExternalProdMap_thomSpaceπ, Homeomorph.apply_symm_apply]
      · exact ⟨thomSpaceBasepoint _ _, (thomSpaceExternalProdMap_basepoint hE hE').trans
          (SmashSpace.mk_basepoint_right _).symm⟩
    · exact ⟨thomSpaceBasepoint _ _, (thomSpaceExternalProdMap_basepoint hE hE').trans
        (SmashSpace.mk_basepoint_left _).symm⟩

/-- **The Thom space of an external direct sum is a smash product.** For bundles `E → B` and
`E' → B'` such that the Thom space of `E` and the unit disc bundle of `E'` are locally compact, the
map `[(v, w)] ↦ [[v], [w]]` is a homeomorphism from the Thom space of the external direct sum over
`B × B'` to the smash product of the Thom spaces. The fibres of the sum carry the maximum norm. -/
def thomSpaceExternalProdHomeomorph [LocallyCompactSpace (thomSpace F E)]
    [LocallyCompactSpace (discBundle F' E')] :
    thomSpace (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E')) ≃ₜ
      SmashSpace (thomSpace F E) (thomSpaceBasepoint F E) (thomSpace F' E')
        (thomSpaceBasepoint F' E') where
  toEquiv := Equiv.ofBijective _ (bijective_thomSpaceExternalProdMap hE hE')
  continuous_toFun := (thomSpaceExternalProdMap hE hE').hom.continuous
  continuous_invFun := by
    let e := Equiv.ofBijective _ (bijective_thomSpaceExternalProdMap hE hE')
    have hb : e.symm .basepoint = thomSpaceBasepoint _ _ :=
      e.symm_apply_eq.2 (thomSpaceExternalProdMap_basepoint hE hE').symm
    refine SmashSpace.continuous_iff.2 (continuous_prod_thomSpace_iff.2 ⟨?_, ?_⟩)
    · refine continuous_thomSpace_prod_iff.2 ⟨?_, ?_⟩
      · refine ((thomSpaceπ _ _).hom.continuous.comp
          (discBundleExternalProdHomeomorph hE hE').symm.continuous).congr fun p ↦ ?_
        refine (e.symm_apply_eq.2 ?_).symm
        exact ((thomSpaceExternalProdMap_thomSpaceπ hE hE' _).trans (by simp)).symm
      · refine (continuous_const (y := thomSpaceBasepoint _ _)).congr fun w ↦ ?_
        exact (hb.symm.trans (congrArg e.symm (SmashSpace.mk_basepoint_left _).symm))
    · refine (continuous_const (y := thomSpaceBasepoint _ _)).congr fun z ↦ ?_
      exact (hb.symm.trans (congrArg e.symm (SmashSpace.mk_basepoint_right _).symm))

@[simp]
theorem coe_thomSpaceExternalProdHomeomorph [LocallyCompactSpace (thomSpace F E)]
    [LocallyCompactSpace (discBundle F' E')] :
    ⇑(thomSpaceExternalProdHomeomorph hE hE') = thomSpaceExternalProdMap hE hE' :=
  (rfl)

end DiscBundle

section Naturality

variable {B₁ : Type u} [TopologicalSpace B₁] {F₁ : Type*} {E₁ : B₁ → Type u}
  [∀ b, NormedAddCommGroup (E₁ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
  {B₁' : Type u} [TopologicalSpace B₁'] {F₁' : Type*} {E₁' : B₁' → Type u}
  [∀ b, NormedAddCommGroup (E₁' b)] [TopologicalSpace (TotalSpace F₁' E₁')]
  (hE₁ : Continuous (TotalSpace.proj : TotalSpace F₁ E₁ → B₁))
  (hE₁' : Continuous (TotalSpace.proj : TotalSpace F₁' E₁' → B₁'))
  (f : C(TotalSpace F E, TotalSpace F₁ E₁)) (g : C(TotalSpace F' E', TotalSpace F₁' E₁'))

/-- The external sum `f ⊠ g`, `(v, w) ↦ (f v, g w)`, of two maps of total spaces. -/
def externalProdMap :
    C(TotalSpace (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E')),
      TotalSpace (F₁ × F₁') ((Prod.fst *ᵖ E₁ : B₁ × B₁' → Type u) ×ᵇ (Prod.snd *ᵖ E₁'))) where
  toFun v := ⟨((f ⟨v.proj.1, v.snd.1⟩).proj, (g ⟨v.proj.2, v.snd.2⟩).proj),
    (f ⟨v.proj.1, v.snd.1⟩).snd, (g ⟨v.proj.2, v.snd.2⟩).snd⟩
  continuous_toFun := by
    have h := FiberBundle.Prod.continuous_iff.1 (continuous_id
      (X := TotalSpace (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E'))))
    have h₁ := f.continuous.comp (Pullback.continuous_iff.1 h.1).2
    have h₂ := g.continuous.comp (Pullback.continuous_iff.1 h.2).2
    have hproj := (hE₁.comp h₁).prodMk (hE₁'.comp h₂)
    exact FiberBundle.Prod.continuous_iff.2
      ⟨Pullback.continuous_iff.2 ⟨hproj, h₁⟩, Pullback.continuous_iff.2 ⟨hproj, h₂⟩⟩

omit [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedAddCommGroup (E' b)]
  [∀ b, NormedAddCommGroup (E₁ b)] [∀ b, NormedAddCommGroup (E₁' b)] in
theorem externalProdMap_apply
    (v : TotalSpace (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E'))) :
    externalProdMap hE₁ hE₁' f g v =
      ⟨((f ⟨v.proj.1, v.snd.1⟩).proj, (g ⟨v.proj.2, v.snd.2⟩).proj),
        (f ⟨v.proj.1, v.snd.1⟩).snd, (g ⟨v.proj.2, v.snd.2⟩).snd⟩ :=
  (rfl)

variable {f g}

/-- The external sum of two norm-preserving maps preserves the maximum norm. -/
theorem norm_externalProdMap (hf : ∀ v, ‖(f v).snd‖ = ‖v.snd‖) (hg : ∀ v, ‖(g v).snd‖ = ‖v.snd‖)
    (v : TotalSpace (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E'))) :
    ‖(externalProdMap hE₁ hE₁' f g v).snd‖ = ‖v.snd‖ :=
  congrArg₂ max (hf ⟨v.proj.1, v.snd.1⟩) (hg ⟨v.proj.2, v.snd.2⟩)

/-- **Naturality of the comparison with the smash product** in norm-preserving maps, over any maps
of the bases. -/
theorem thomSpaceExternalProdMap_naturality (hE : Continuous (TotalSpace.proj : TotalSpace F E → B))
    (hE' : Continuous (TotalSpace.proj : TotalSpace F' E' → B'))
    (hf : ∀ v, ‖(f v).snd‖ = ‖v.snd‖) (hg : ∀ v, ‖(g v).snd‖ = ‖v.snd‖)
    (z : thomSpace (F × F') ((Prod.fst *ᵖ E : B × B' → Type u) ×ᵇ (Prod.snd *ᵖ E'))) :
    thomSpaceExternalProdMap hE₁ hE₁'
        (thomSpaceMap (externalProdMap hE₁ hE₁' f g) (norm_externalProdMap hE₁ hE₁' hf hg) z) =
      SmashSpace.map (thomSpaceMap f hf).hom (thomSpaceMap_basepoint f hf)
        (thomSpaceMap g hg).hom (thomSpaceMap_basepoint g hg)
        (thomSpaceExternalProdMap hE hE' z) := by
  obtain ⟨v, rfl⟩ | rfl := exists_thomSpaceπ_or_eq_basepoint _ _ z
  · rw [thomSpaceMap_thomSpaceπ, thomSpaceExternalProdMap_thomSpaceπ,
      thomSpaceExternalProdMap_thomSpaceπ, SmashSpace.map_mk]
    refine congrArg SmashSpace.mk (Prod.ext ?_ ?_)
    · exact (thomSpaceMap_thomSpaceπ f hf (discBundleExternalProdHomeomorph hE hE' v).1).symm
    · exact (thomSpaceMap_thomSpaceπ g hg (discBundleExternalProdHomeomorph hE hE' v).2).symm
  · rw [thomSpaceMap_basepoint, thomSpaceExternalProdMap_basepoint,
      thomSpaceExternalProdMap_basepoint, SmashSpace.map_basepoint]

end Naturality

end TauCeti
