/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.Model

/-!
# Cofibrant diagrams on a nonempty well order

The relative-latching map out of the initial diagram is the ordinary latching map, up to
isomorphism. Hence a diagram is projectively cofibrant exactly when each canonical latching map
is a cofibration. Brown's lemma then gives the final colimit-invariance statement in terms of
these explicit hypotheses.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

variable {J : Type w} [LinearOrder J] [WellFoundedLT J] [Nonempty J]
  {C : Type u} [Category.{v} C] [ModelCategory C] [HasColimitsOfSize.{w, w} C]

/-- Every object of the initial diagram is initial. -/
noncomputable def initialDiagramObjIsInitial (j : J) :
    IsInitial ((⊥_ (J ⥤ C)).obj j) :=
  initialIsInitial.isInitialObj ((evaluation J C).obj j) (⊥_ (J ⥤ C))

/-- Every strict-prefix latching object of the initial diagram is initial. -/
noncomputable def initialLatchingObjIsInitial (t : J) :
    IsInitial (latchingObj (⊥_ (J ⥤ C)) t) := by
  apply IsInitial.ofUniqueHom
    (fun Y ↦ colimit.desc (restriction (⊥_ (J ⥤ C)) t)
      { pt := Y
        ι :=
          { app := fun s ↦ (initialDiagramObjIsInitial (C := C) s.val).to Y
            naturality := by
              intro s s' f
              exact (initialDiagramObjIsInitial (C := C) s.val).hom_ext _ _ } })
  intro Y m
  apply colimit.hom_ext
  intro s
  exact (initialDiagramObjIsInitial (C := C) s.val).hom_ext _ _

/-- The ordinary latching map presents the relative-latching map out of the initial diagram. -/
noncomputable abbrev initialLatchingData (X : J ⥤ C) (t : J) :
    LatchingData (initial.to X) t where
  P := latchingObj X t
  inl := (initialDiagramObjIsInitial (C := C) t).to _
  inr := 𝟙 _
  isPushout := by
    have hS := initialDiagramObjIsInitial (C := C) t
    have hL := initialLatchingObjIsInitial (C := C) t
    have he : latchingMap (⊥_ (J ⥤ C)) t = (hL.uniqueUpToIso hS).hom :=
      hL.hom_ext _ _
    have : IsIso (latchingMap (⊥_ (J ⥤ C)) t) := by
      rw [he]
      infer_instance
    exact IsPushout.of_horiz_isIso ⟨hL.hom_ext _ _⟩
  corner := latchingMap X t
  inl_corner := by
    exact (initialDiagramObjIsInitial (C := C) t).hom_ext _ _
  inr_corner := by simp

omit [WellFoundedLT J] [Nonempty J] in
/-- For a map out of the initial diagram, relative-latching membership is ordinary latching
membership. -/
lemma relative_initial_iff (I : MorphismProperty C) [I.RespectsIso] (X : J ⥤ C) :
    Relative I (initial.to X) ↔ ∀ t, I (latchingMap X t) := by
  constructor
  · intro h t
    obtain ⟨d, hd⟩ := h t
    simpa only [initialLatchingData] using
      (LatchingData.corner_mem_iff I d (initialLatchingData X t)).1 hd
  · intro h t
    exact ⟨initialLatchingData X t, by simpa only [initialLatchingData] using h t⟩

omit [WellFoundedLT J] [Nonempty J] in
/-- A diagram is projectively cofibrant exactly when every canonical latching map is a
cofibration. -/
lemma isCofibrant_wellOrder_iff (X : J ⥤ C) :
    IsCofibrant X ↔ ∀ t, Cofibration (latchingMap X t) := by
  have h := relative_initial_iff (cofibrations C) X
  constructor
  · intro hX
    have hc : ∀ t, cofibrations C (latchingMap X t) := by
      apply h.1
      rw [← cofibrations_wellOrder_def, ← cofibration_iff]
      exact hX
    exact fun t ↦ (cofibration_iff _).2 (hc t)
  · intro hX
    change Cofibration (initial.to X)
    rw [cofibration_iff, cofibrations_wellOrder_def]
    apply h.2
    exact fun t ↦ (cofibration_iff _).1 (hX t)

/-- A levelwise weak equivalence between diagrams whose canonical latching maps are
cofibrations induces a weak equivalence of colimits. -/
theorem weakEquivalence_colimMap_of_latching {S T : J ⥤ C} (φ : S ⟶ T)
    (hS : ∀ t, Cofibration (latchingMap S t))
    (hT : ∀ t, Cofibration (latchingMap T t))
    (hφ : ∀ j, WeakEquivalence (φ.app j)) : WeakEquivalence (colim.map φ) :=
  weakEquivalence_colimMap_of_isCofibrant φ
    ((isCofibrant_wellOrder_iff S).2 hS) ((isCofibrant_wellOrder_iff T).2 hT) hφ

end HomotopicalAlgebra.Projective.WellOrder
