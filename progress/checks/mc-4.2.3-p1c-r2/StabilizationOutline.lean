import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Prefix

open CategoryTheory Limits
namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
universe wJ w v u
variable {C : Type u} [Category.{v} C] {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {G : ∀ (j : J) (_hj : ¬IsMax j), Attachment (I := I)
  (SubcellDiagram.total (h := h)).toOriginal (homOfLE (Order.le_succ j))}

/-- HELP-only outline of the unresolved small-skeleton obligation, not a candidate. -/
example : EssentiallySmall.{wJ} (StrictObjectG h G) := by
  sorry

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
