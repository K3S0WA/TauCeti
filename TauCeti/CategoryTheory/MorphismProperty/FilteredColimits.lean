/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Limits.Comma

/-!
# Filtered-colimit stability in the arrow category

The two standard formulations of stability of a morphism property under colimits are equivalent:
closure of the corresponding object property in the arrow category, and stability under the map
induced on colimits by a natural transformation of diagrams. We package the filtered case at
`Cardinal.aleph0`, where cardinal-filtered categories are exactly ordinary filtered categories.
-/

public section

universe w v u

namespace CategoryTheory.MorphismProperty

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C]
variable {J : Type w} [SmallCategory J]

/-- The diagram of arrows determined by a natural transformation. -/
private def arrowDiagram {X₁ X₂ : J ⥤ C} (f : X₁ ⟶ X₂) : J ⥤ Arrow C where
  obj j := CategoryTheory.Arrow.mk (f.app j)
  map g := CategoryTheory.Arrow.homMk (X₁.map g) (X₂.map g) (f.naturality g)
  map_id j := by apply CategoryTheory.Arrow.hom_ext <;> simp
  map_comp g h := by apply CategoryTheory.Arrow.hom_ext <;> simp

/-- A compatible pair of colimit cocones determines a cocone of arrows. -/
private def arrowCocone {X₁ X₂ : J ⥤ C} (c₁ : Cocone X₁) (c₂ : Cocone X₂)
    (f : X₁ ⟶ X₂) (φ : c₁.pt ⟶ c₂.pt)
    (hφ : ∀ j, c₁.ι.app j ≫ φ = f.app j ≫ c₂.ι.app j) :
    Cocone (arrowDiagram f) where
  pt := CategoryTheory.Arrow.mk φ
  ι.app j := CategoryTheory.Arrow.homMk (c₁.ι.app j) (c₂.ι.app j) (hφ j)
  ι.naturality g := by
    intro Y f
    apply CategoryTheory.Arrow.hom_ext
    · simp [arrowDiagram]
    · simp [arrowDiagram]

/-- Morphism-level colimit stability implies closure of the induced arrow object property. -/
theorem isClosedUnderColimitsOfShape_objectPropertyArrow (W : MorphismProperty C)
    [HasColimitsOfShape J C] [W.IsStableUnderColimitsOfShape J] :
    W.objectPropertyArrow.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    let X₁ := p.diag ⋙ Arrow.leftFunc
    let X₂ := p.diag ⋙ Arrow.rightFunc
    let f : X₁ ⟶ X₂ := {
      app j := (p.diag.obj j).hom
      naturality _ _ g := (p.diag.map g).w }
    exact IsStableUnderColimitsOfShape.condition X₁ X₂
      (Arrow.leftFunc.mapCocone { pt := X, ι := p.ι })
      (Arrow.rightFunc.mapCocone { pt := X, ι := p.ι })
      (isColimitOfPreserves _ p.isColimit) (isColimitOfPreserves _ p.isColimit)
      f (fun j ↦ p.prop_diag_obj j) X.hom (fun j ↦ (p.ι.app j).w)

/-- Closure of the induced arrow object property implies morphism-level colimit stability. -/
theorem isStableUnderColimitsOfShape_of_objectPropertyArrow (W : MorphismProperty C)
    [W.objectPropertyArrow.IsClosedUnderColimitsOfShape J] :
    W.IsStableUnderColimitsOfShape J where
  condition X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ := by
    let c := arrowCocone c₁ c₂ f φ hφ
    have hc : IsColimit c := by
      apply Comma.fstSndJointlyReflectColimit
      · exact h₁
      · exact h₂
    exact W.objectPropertyArrow.prop_of_isColimit hc (fun j ↦ hf j)

/-- At `aleph0`, arrow-object-property closure and morphism-level filtered-colimit stability
are equivalent. -/
theorem isClosedUnderCardinalFilteredColimits_objectPropertyArrow_aleph0_iff
    (W : MorphismProperty C) [HasFilteredColimitsOfSize.{w, w} C] :
    W.objectPropertyArrow.IsClosedUnderCardinalFilteredColimits
      (Cardinal.aleph0 : Cardinal.{w}) ↔ W.IsStableUnderFilteredColimits.{w, w} := by
  constructor
  · intro h
    let _ := h
    refine ⟨fun J _ _ ↦ ?_⟩
    let _ : IsCardinalFiltered J (Cardinal.aleph0 : Cardinal.{w}) :=
      (isCardinalFiltered_aleph0_iff J).2 inferInstance
    let _ : W.objectPropertyArrow.IsClosedUnderColimitsOfShape J :=
      ObjectProperty.IsClosedUnderCardinalFilteredColimits.isCardinalClosedUnderColimitsOfShape'
        W.objectPropertyArrow (Cardinal.aleph0 : Cardinal.{w}) J
    exact isStableUnderColimitsOfShape_of_objectPropertyArrow W
  · intro h
    let _ := h
    refine ⟨fun J _ _ ↦ ?_⟩
    let _ : IsFiltered J := (isCardinalFiltered_aleph0_iff J).1 inferInstance
    exact isClosedUnderColimitsOfShape_objectPropertyArrow W

end CategoryTheory.MorphismProperty
