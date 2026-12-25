/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellPresentation

/-!
# Selected-cell subdiagrams of a cell presentation

`SubcellDiagram` is Simpson's alternative description of a cell-complex inclusion, formulated over
one shared well-ordered index. At each selected cell, one square exhibits the subdiagram's
successor step as a pushout of the same generator as the original step, and a second square
exhibits the original step with the compatible attaching maps. At every unselected cell, the
subdiagram's transition is an isomorphism. The diagram is continuous and has a chosen colimit.

The `total` constructor embeds the original presentation with all cells selected. Further work is
needed to reindex a subdiagram by its selected cells, to take filtered colimits of these data, and
to prove the small-subcomplex filtered presentation theorem. In particular, this file does not
claim Corollary 8.7.7.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y}

/-- A selected-cell subdiagram of the cell presentation `h`. -/
structure SubcellDiagram (h : (pushouts I).TransfiniteCompositionOfShape J f) where
  /-- The selected cells. -/
  cells : Set J
  /-- The underlying continuous diagram. -/
  F : J ⥤ C
  /-- The compatible maps to the original diagram. -/
  toOriginal : F ⟶ h.F
  /-- The subdiagram is continuous at limit stages. -/
  isWellOrderContinuous : F.IsWellOrderContinuous
  /-- The target of the subdiagram. -/
  target : C
  /-- The maps from the subdiagram to its target. -/
  incl : F ⟶ (Functor.const J).obj target
  /-- The target is the colimit of the subdiagram. -/
  isColimit : IsColimit (Cocone.mk target incl)
  /-- At a selected cell, the same generator gives both the subdiagram's step and the original
  step with the compatible attaching maps. -/
  cellular : ∀ (j : J) (_hj : ¬IsMax j), j ∈ cells →
    ∃ (A B : C) (p : A ⟶ B) (a : A ⟶ F.obj j) (b : B ⟶ F.obj (Order.succ j)),
      I p ∧ IsPushout a p (F.map (homOfLE (Order.le_succ j))) b ∧
        IsPushout (a ≫ toOriginal.app j) p (h.F.map (homOfLE (Order.le_succ j)))
          (b ≫ toOriginal.app (Order.succ j))
  /-- At an unselected cell, the transition is an isomorphism. -/
  isIso_of_not_mem : ∀ (j : J) (_hj : ¬IsMax j), j ∉ cells →
    IsIso (F.map (homOfLE (Order.le_succ j)))

attribute [instance] SubcellDiagram.isWellOrderContinuous

namespace SubcellDiagram

variable {h : (pushouts I).TransfiniteCompositionOfShape J f}

/-- The underlying arrow from the initial stage to the target of a subdiagram. -/
abbrev arrow (d : SubcellDiagram h) : d.F.obj ⊥ ⟶ d.target := d.incl.app ⊥

/-- The original cell presentation, with every cell selected. -/
@[expose]
def total : SubcellDiagram h where
  cells := Set.univ
  F := h.F
  toOriginal := 𝟙 _
  isWellOrderContinuous := inferInstance
  target := Y
  incl := h.incl
  isColimit := h.isColimit
  cellular j hj _ := by
    obtain ⟨A, B, p, a, b, hp, sq⟩ := h.map_mem j hj
    exact ⟨A, B, p, a, b, hp, sq, by simpa using sq⟩
  isIso_of_not_mem j _ hj := (hj (Set.mem_univ j)).elim

/-- The total subdiagram recovers the original colimit inclusion at the bottom stage. -/
lemma arrow_total : (total (h := h)).arrow = h.incl.app ⊥ := by
  dsimp [SubcellDiagram.arrow, total]

end SubcellDiagram

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape
