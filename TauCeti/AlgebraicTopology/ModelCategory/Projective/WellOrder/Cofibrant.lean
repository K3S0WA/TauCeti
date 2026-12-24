/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.Model
public import TauCeti.AlgebraicTopology.ModelCategory.Brown
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal

/-!
# Cofibrant well-ordered diagrams and their colimits

For a diagram `X`, the relative latching map of `⊥_ _ ⟶ X` has a presentation whose corner is
exactly the canonical latching map of `X`. Projective cofibrant objects are therefore precisely
the diagrams whose canonical latching maps are cofibrations. The colimit-constant adjunction is
Quillen, so Brown's lemma proves invariance under levelwise weak equivalences between them.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

noncomputable section

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- Every object of the initial well-ordered diagram is initial. -/
def initialWellOrderObjIsInitial [HasInitial C] (j : J) : IsInitial ((⊥_ (J ⥤ C)).obj j) :=
  initialIsInitial.isInitialObj ((evaluation J C).obj j) (⊥_ (J ⥤ C))

/-- The latching object of the initial diagram is initial. -/
def initialWellOrderLatchingIsInitial [ModelCategory C] [HasColimitsOfSize.{w, w} C]
    (t : J) : IsInitial (latchingObj (⊥_ (J ⥤ C)) t) := by
  apply IsInitial.ofUniqueHom
    (fun Y ↦ colimit.desc _
      { pt := Y
        ι :=
          { app s := (initialWellOrderObjIsInitial (C := C) s.val).to Y
            naturality s s' f := (initialWellOrderObjIsInitial (C := C) s.val).hom_ext _ _ } })
  intro Y m
  apply colimit.hom_ext
  intro s
  exact (initialWellOrderObjIsInitial (C := C) s.val).hom_ext _ _

/-- The canonical latching map presents the relative latching map from the initial diagram. -/
def initialLatchingData [ModelCategory C] [HasColimitsOfSize.{w, w} C]
    (X : J ⥤ C) (t : J) : LatchingData (initial.to X) t where
  P := latchingObj X t
  inl := (initialWellOrderObjIsInitial (C := C) t).to (latchingObj X t)
  inr := 𝟙 _
  isPushout := by
    let h0 := initialWellOrderObjIsInitial (C := C) t
    let hL := initialWellOrderLatchingIsInitial (C := C) t
    let e := hL.uniqueUpToIso h0
    have he : latchingMap (⊥_ (J ⥤ C)) t = e.hom := hL.hom_ext _ _
    let _ : IsIso (latchingMap (⊥_ (J ⥤ C)) t) := by
      rw [he]
      infer_instance
    exact IsPushout.of_horiz_isIso ⟨hL.hom_ext _ _⟩
  corner := latchingMap X t
  inl_corner := (initialWellOrderObjIsInitial (C := C) t).hom_ext _ _
  inr_corner := by simp

@[simp] lemma initialLatchingData_P [ModelCategory C] [HasColimitsOfSize.{w, w} C]
    (X : J ⥤ C) (t : J) : (initialLatchingData X t).P = latchingObj X t := rfl

@[simp] lemma initialLatchingData_corner [ModelCategory C] [HasColimitsOfSize.{w, w} C]
    (X : J ⥤ C) (t : J) : (initialLatchingData X t).corner = latchingMap X t := rfl

/-- A well-ordered diagram is projectively cofibrant exactly when every canonical latching map
from the colimit over the strict initial segment is a cofibration. -/
lemma isCofibrant_wellOrder_iff [ModelCategory C] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] (X : J ⥤ C) :
    IsCofibrant X ↔ ∀ t, Cofibration (latchingMap X t) := by
  constructor
  · intro hX t
    have h : Relative (cofibrations C) (initial.to X) := by
      rw [← cofibrations_wellOrder_def, ← cofibration_iff]
      exact hX
    obtain ⟨d, hd⟩ := h t
    exact (cofibration_iff _).2 (by
      simpa only [initialLatchingData_P, initialLatchingData_corner] using
        (LatchingData.corner_mem_iff (cofibrations C) d (initialLatchingData X t)).1 hd)
  · intro h
    change Cofibration (initial.to X)
    rw [cofibration_iff, cofibrations_wellOrder_def]
    intro t
    exact ⟨initialLatchingData X t, by
      simpa only [initialLatchingData_P, initialLatchingData_corner] using
        (cofibration_iff _).1 (h t)⟩

private theorem colimConstAdj_wellOrder_isQuillen [ModelCategory C]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] [Nonempty J] [WellFoundedLT J] :
    (colimConstAdj (J := J) (C := C)).IsQuillen := by
  let _ : IsRightQuillen (Functor.const J : C ⥤ (J ⥤ C)) := by
    apply IsRightQuillen.of
    · intro X Y f hf
      change fibrations (J ⥤ C) _
      rw [fibrations_wellOrder_def]
      exact fun _ ↦ hf
    · intro X Y f hf
      change trivialFibrations (J ⥤ C) _
      rw [trivialFibrations_wellOrder_eq]
      exact fun _ ↦ hf
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  infer_instance

/-- A levelwise weak equivalence between diagrams whose canonical latching maps are
cofibrations induces a weak equivalence between their colimits. -/
theorem weakEquivalence_colimMap_of_isCofibrant [ModelCategory C]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] [Nonempty J] [WellFoundedLT J]
    {S T : J ⥤ C} (φ : S ⟶ T)
    (hS : ∀ t, Cofibration (latchingMap S t)) (hT : ∀ t, Cofibration (latchingMap T t))
    (hφ : ∀ j, WeakEquivalence (φ.app j)) : WeakEquivalence (colimMap φ) := by
  let _ := colimConstAdj_wellOrder_isQuillen (J := J) (C := C)
  let _ : IsLeftQuillen (colim : (J ⥤ C) ⥤ C) :=
    (colimConstAdj (J := J) (C := C)).isLeftQuillen
  let _ : IsCofibrant S := (isCofibrant_wellOrder_iff S).2 hS
  let _ : IsCofibrant T := (isCofibrant_wellOrder_iff T).2 hT
  let _ : WeakEquivalence φ := (weakEquivalence_wellOrder_iff φ).2 hφ
  exact IsLeftQuillen.map_weakEquivalence_of_isCofibrant (colim : (J ⥤ C) ⥤ C) φ

end

end HomotopicalAlgebra.Projective.WellOrder
