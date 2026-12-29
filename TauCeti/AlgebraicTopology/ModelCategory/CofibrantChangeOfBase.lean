/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.QuillenEquivalenceClosure

/-!
# Change of base under cofibrant objects

The change-of-base adjunction between under-categories is a Quillen equivalence for a weak
equivalence between cofibrant objects. The proof first checks the adjunct criterion directly for
a trivial cofibration, then uses Brown factorization and two-out-of-three for Quillen equivalences.
No derived adjunction or later gluing theorem is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Functor
open HomotopicalAlgebra

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

namespace CategoryTheory.Adjunction

universe v' u'

variable {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F F' : C ⥤ D} {G : D ⥤ C}

/-- Quillen equivalence is invariant under a natural isomorphism of the left adjoint. -/
theorem IsQuillenEquivalence.ofNatIsoLeft (adj : F ⊣ G) [IsLeftQuillen F]
    (h : adj.IsQuillenEquivalence) (e : F ≅ F') [IsLeftQuillen F'] :
    (adj.ofNatIsoLeft e).IsQuillenEquivalence := by
  rw [Adjunction.isQuillenEquivalence_iff_weakEquivalence_homEquiv] at h ⊢
  intro X Y hX hY f
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply]
  have he : weakEquivalences D (e.hom.app X) := (weakEquivalences D).of_isIso _
  constructor
  · intro hf
    apply (h hX hY (e.hom.app X ≫ f)).1
    rw [weakEquivalence_iff]
    exact (weakEquivalences D).comp_mem _ _ he ((weakEquivalence_iff f).1 hf)
  · intro hf
    have hc := (h hX hY (e.hom.app X ≫ f)).2 hf
    rw [weakEquivalence_iff]
    exact (weakEquivalences D).of_precomp _ _ he ((weakEquivalence_iff _).1 hc)

end CategoryTheory.Adjunction

namespace CategoryTheory.Under

/-- Equal morphisms give naturally isomorphic pushout functors between under-categories. -/
def pushoutCongr {X Y : C} (f g : X ⟶ Y) (h : f = g) :
    pushout f ≅ pushout g :=
  (conjugateIsoEquiv (mapPushoutAdj g) (mapPushoutAdj f)).symm
    (mapCongr g f h.symm)

/-- Pushout along a morphism in a model category is left Quillen on under-categories. -/
instance isLeftQuillen_pushout {X X' : C} (x : X ⟶ X') :
    IsLeftQuillen (Under.pushout x) :=
  Adjunction.IsQuillen.isLeftQuillen (Under.mapPushoutAdj x)

end CategoryTheory.Under

namespace HomotopicalAlgebra

/-- Pushout along a trivial cofibration is a Quillen equivalence on under-categories. -/
theorem isQuillenEquivalence_mapPushoutAdj_of_trivialCofibration
    {X X' : C} (x : X ⟶ X') [Cofibration x] [WeakEquivalence x] :
    (Under.mapPushoutAdj x).IsQuillenEquivalence := by
  rw [Adjunction.isQuillenEquivalence_iff_weakEquivalence_homEquiv]
  intro U V _hU _hV f
  have ht : trivialCofibrations C (pushout.inl U.hom x) :=
    MorphismProperty.of_isPushout (IsPushout.of_hasPushout U.hom x)
      ((mem_trivialCofibrations_iff x).2 ⟨inferInstance, inferInstance⟩)
  have hu : WeakEquivalence (pushout.inl U.hom x) := (weakEquivalence_iff _).2 ht.2
  rw [weakEquivalences_under_iff, weakEquivalences_under_iff,
    Adjunction.homEquiv_apply, Under.comp_right, Under.mapPushoutAdj_unit_app]
  change WeakEquivalence f.right ↔
    WeakEquivalence (pushout.inl U.hom x ≫ f.right)
  rw [weakEquivalence_iff, weakEquivalence_iff]
  convert ((weakEquivalences C).precomp_iff (pushout.inl U.hom x) f.right
    ((weakEquivalence_iff _).1 hu)).symm using 1
  rfl

/-- Change-of-base Quillen equivalences compose. -/
theorem isQuillenEquivalence_mapPushoutAdj_comp {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : (Under.mapPushoutAdj f).IsQuillenEquivalence)
    (hg : (Under.mapPushoutAdj g).IsQuillenEquivalence) :
    (Under.mapPushoutAdj (f ≫ g)).IsQuillenEquivalence := by
  let a := (Under.mapPushoutAdj f).comp (Under.mapPushoutAdj g)
  have hc : a.IsQuillenEquivalence := hf.comp hg
  exact Adjunction.IsQuillenEquivalence.ofNatIsoLeft a hc
    (Under.pushoutComp f g).symm

/-- Cancel a change-of-base Quillen equivalence on the left of a composite. -/
theorem isQuillenEquivalence_mapPushoutAdj_of_comp_left {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : (Under.mapPushoutAdj f).IsQuillenEquivalence)
    (hc : (Under.mapPushoutAdj (f ≫ g)).IsQuillenEquivalence) :
    (Under.mapPushoutAdj g).IsQuillenEquivalence := by
  let a := (Under.mapPushoutAdj f).comp (Under.mapPushoutAdj g)
  have hc' : a.IsQuillenEquivalence :=
    Adjunction.IsQuillenEquivalence.ofNatIsoLeft
      (Under.mapPushoutAdj (f ≫ g)) hc (Under.pushoutComp f g)
  exact hf.of_comp_left hc'

/-- Change of base along a weak equivalence between cofibrant objects is a Quillen equivalence. -/
theorem isQuillenEquivalence_mapPushoutAdj {X X' : C} (x : X ⟶ X')
    [IsCofibrant X] [IsCofibrant X'] [WeakEquivalence x] :
    (Under.mapPushoutAdj x).IsQuillenEquivalence := by
  let h : CofibrantBrownFactorization x := Classical.arbitrary _
  let _ : Cofibration h.i := ⟨h.hi⟩
  have hi := isQuillenEquivalence_mapPushoutAdj_of_trivialCofibration h.i
  have hs := isQuillenEquivalence_mapPushoutAdj_of_trivialCofibration h.s
  have hid : (Under.mapPushoutAdj (h.s ≫ h.p)).IsQuillenEquivalence := by
    exact Adjunction.IsQuillenEquivalence.ofNatIsoLeft
      (Under.mapPushoutAdj (𝟙 X'))
      (isQuillenEquivalence_mapPushoutAdj_of_trivialCofibration (𝟙 X'))
      (Under.pushoutCongr (𝟙 X') (h.s ≫ h.p) h.s_p.symm)
  have hp := isQuillenEquivalence_mapPushoutAdj_of_comp_left h.s h.p hs hid
  have hc := isQuillenEquivalence_mapPushoutAdj_comp h.i h.p hi hp
  exact Adjunction.IsQuillenEquivalence.ofNatIsoLeft
    (Under.mapPushoutAdj (h.i ≫ h.p)) hc (Under.pushoutCongr (h.i ≫ h.p) x h.fac)

/-- An object of an under-category is cofibrant exactly when its structure morphism is a
cofibration. -/
lemma isCofibrant_under_iff {X : C} (U : Under X) :
    IsCofibrant U ↔ Cofibration U.hom := by
  rw [isCofibrant_iff_of_isInitial (Under.mkIdInitial.to U) Under.mkIdInitial,
    cofibrations_under_iff]
  simp

/-- The unit of change of base along a weak equivalence between cofibrant objects is a weak
equivalence at every cofibrant under-object. -/
theorem weakEquivalence_unit_mapPushoutAdj {X X' : C} (x : X ⟶ X')
    [IsCofibrant X] [IsCofibrant X'] [WeakEquivalence x]
    (U : Under X) [IsCofibrant U] : WeakEquivalence (pushout.inl U.hom x) := by
  let V := FibrantObject.HoCat.resolutionObj ((Under.pushout x).obj U)
  let j := FibrantObject.HoCat.iResolutionObj ((Under.pushout x).obj U)
  have hg : WeakEquivalence (((Under.mapPushoutAdj x).homEquiv U V) j) :=
    ((Under.mapPushoutAdj x).isQuillenEquivalence_iff_weakEquivalence_homEquiv.1
      (isQuillenEquivalence_mapPushoutAdj x) (X := U) (Y := V)
      inferInstance inferInstance j).1 inferInstance
  rw [Adjunction.homEquiv_apply, weakEquivalences_under_iff, Under.comp_right,
    Under.mapPushoutAdj_unit_app, Under.map_map_right] at hg
  rw [weakEquivalence_iff]
  exact (weakEquivalences C).of_postcomp _ j.right ((weakEquivalence_iff _).1 inferInstance)
    ((weakEquivalence_iff _).1 hg)

/-- In an arbitrary model category, the pushout of a weak equivalence between cofibrant objects
along a cofibration is a weak equivalence. -/
theorem weakEquivalence_of_isPushout_of_isCofibrant {X X' A B : C}
    {x : X ⟶ X'} {l : X ⟶ A} {r : X' ⟶ B} {b : A ⟶ B}
    (h : IsPushout x l r b) [IsCofibrant X] [IsCofibrant X']
    [WeakEquivalence x] [Cofibration l] : WeakEquivalence b := by
  let U : Under X := Under.mk l
  let _ : IsCofibrant U := (isCofibrant_under_iff U).2 (by
    simpa only [U, CategoryTheory.Under.mk_hom, CategoryTheory.Under.mk_right] using
      (inferInstance : Cofibration l))
  have hu : WeakEquivalence (pushout.inl l x) := weakEquivalence_unit_mapPushoutAdj x U
  let e := h.flip.isoIsPushout _ _ (IsPushout.of_hasPushout l x)
  rw [weakEquivalence_iff]
  apply (weakEquivalences C).of_postcomp b e.hom ((weakEquivalences C).of_isIso _)
  rw [h.flip.inl_isoIsPushout_hom]
  exact (weakEquivalence_iff _).1 hu

end HomotopicalAlgebra
