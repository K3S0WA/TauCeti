/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Union
public import Mathlib.CategoryTheory.Limits.Comma

/-!
# Bounded selected-cell diagrams and their arrow colimits

A bounded selected-cell diagram has fewer than `κ` selected cells and a `κ`-presentable bottom
object. The arrow functor sends a selected-cell diagram to the arrow from its bottom stage to its
chosen target. Filtered staged unions induce colimit cocones in the arrow category: their two
projections are the existing staged colimit cocones on bottom stages and targets.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wα wJ w v u

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}

section Bounded

/-- The smallness condition on a selected-cell subdiagram. -/
structure Bounded (κ : Cardinal.{w}) [Fact κ.IsRegular] (d : SubcellDiagram h) : Prop where
  /-- The selected cell set has cardinality below `κ`. -/
  cells : HasCardinalLT d.cells κ
  /-- The bottom object is `κ`-presentable. -/
  bottom : IsCardinalPresentable (d.F.obj ⊥) κ

/-- Introduction and elimination for boundedness as an object property. -/
lemma bounded_iff (κ : Cardinal.{w}) [Fact κ.IsRegular] (d : SubcellDiagram h) :
    Bounded κ d ↔ HasCardinalLT d.cells κ ∧ IsCardinalPresentable (d.F.obj ⊥) κ :=
  ⟨fun hd ↦ ⟨hd.cells, hd.bottom⟩, fun hd ↦ ⟨hd.1, hd.2⟩⟩

end Bounded

/-- Identity stages compute by the identity natural transformation. -/
@[simp] lemma id_stages (d : SubcellDiagram h) : ((𝟙 d : Hom d d)).stages = 𝟙 d.F := rfl

/-- Identity targets compute by the identity morphism. -/
@[simp] lemma id_target (d : SubcellDiagram h) : ((𝟙 d : Hom d d)).target = 𝟙 d.target := rfl

/-- Composite stages compute by composition of natural transformations. -/
@[simp] lemma comp_stages {d e g : SubcellDiagram h} (m : d ⟶ e) (n : e ⟶ g) :
    (m ≫ n).stages = m.stages ≫ n.stages := rfl

/-- Composite targets compute by composition. -/
@[simp] lemma comp_target {d e g : SubcellDiagram h} (m : d ⟶ e) (n : e ⟶ g) :
    (m ≫ n).target = m.target ≫ n.target := rfl

/-- The underlying arrow of a selected-cell diagram, functorially in coherent inclusions. -/
@[expose, implicit_reducible]
def arrowFunctor : SubcellDiagram h ⥤ Arrow C where
  obj d := Arrow.mk d.arrow
  map {d e} m := Arrow.homMk' (m.stages.app ⊥) m.target (NatTrans.congr_app m.incl ⊥)
  map_id d := by ext <;> simp
  map_comp m n := by ext <;> simp

/-- Computation of the arrow functor on objects. -/
@[simp] lemma arrowFunctor_obj (d : SubcellDiagram h) :
    (arrowFunctor.obj d) = Arrow.mk d.arrow := rfl

/-- Computation of the left component on morphisms. -/
@[simp] lemma arrowFunctor_map_left {d e : SubcellDiagram h} (m : d ⟶ e) :
    (arrowFunctor.map m).left = m.stages.app ⊥ := rfl

/-- Computation of the right component on morphisms. -/
@[simp] lemma arrowFunctor_map_right {d e : SubcellDiagram h} (m : d ⟶ e) :
    (arrowFunctor.map m).right = m.target := rfl

/-- The map from the target of a subdiagram to the original target. -/
@[expose, implicit_reducible]
noncomputable def targetToOriginal (d : SubcellDiagram h) : d.target ⟶ Y :=
  d.isColimit.desc
    { pt := Y
      ι := d.toOriginal ≫ h.incl }

/-- Computation of a target comparison on a stage. -/
lemma incl_targetToOriginal (d : SubcellDiagram h) (j : J) :
    d.incl.app j ≫ targetToOriginal d = d.toOriginal.app j ≫ h.incl.app j := by
  exact d.isColimit.fac _ j

/-- The canonical coherent inclusion of a subdiagram in the total subdiagram. -/
@[expose, implicit_reducible]
noncomputable def toTotal (d : SubcellDiagram h) : Hom d (total (h := h)) where
  stages := d.toOriginal
  target := targetToOriginal d
  cells := fun _ _ ↦ Set.mem_univ _
  overOriginal := by simp [total]
  incl := by
    ext j
    simpa [total] using (incl_targetToOriginal d j).symm
  cellular j _hj _hc a := by
    simpa [total, Category.assoc] using a.original

/-- Computation of the stage map to the total subdiagram. -/
@[simp] lemma toTotal_stages (d : SubcellDiagram h) :
    (toTotal d).stages = d.toOriginal := rfl

/-- Computation of the target map to the total subdiagram. -/
@[simp] lemma toTotal_target (d : SubcellDiagram h) :
    (toTotal d).target = targetToOriginal d := rfl

variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C]
variable [IsFiltered α]

/-- The arrow cocone over a filtered family, with point given by its staged union. -/
@[expose, implicit_reducible]
noncomputable def unionArrowCocone (D : α ⥤ SubcellDiagram h) : Cocone (D ⋙ arrowFunctor) where
  pt := Arrow.mk (union D).arrow
  ι :=
    { app a := Arrow.homMk'
        (colimit.ι (Staged.stage (stagedData D) ⊥) a)
        (colimit.ι (D ⋙ targets) a) (by
          simp [SubcellDiagram.arrow, union, Staged.incl, Staged.inclApp,
            stagedData, targets, forget])
      naturality a b u := by
        ext
        · simpa [Staged.stage, stagedData, forget] using
            colimit.w (Staged.stage (stagedData D) ⊥) u
        · simpa [targets] using colimit.w (D ⋙ targets) u }

/-- Computation of a left leg of the arrow cocone. -/
@[simp] lemma unionArrowCocone_ι_left (D : α ⥤ SubcellDiagram h) (a : α) :
    ((unionArrowCocone D).ι.app a).left =
      colimit.ι (Staged.stage (stagedData D) ⊥) a := rfl

/-- Computation of a right leg of the arrow cocone. -/
@[simp] lemma unionArrowCocone_ι_right (D : α ⥤ SubcellDiagram h) (a : α) :
    ((unionArrowCocone D).ι.app a).right = colimit.ι (D ⋙ targets) a := rfl

/-- A filtered staged union is the colimit of its member arrows in the arrow category. -/
noncomputable def unionArrowIsColimit (D : α ⥤ SubcellDiagram h) :
    IsColimit (unionArrowCocone D) := by
  apply Comma.fstSndJointlyReflectColimit
  · exact colimit.isColimit (Staged.stage (stagedData D) ⊥)
  · exact colimit.isColimit (D ⋙ targets)

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
