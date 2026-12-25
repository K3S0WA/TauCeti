/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.FilteredSubsetPresentation
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.Limits.Comma

/-!
# Filtered exhaustion of right-lifting maps

A right-lifting map, presented by presentable arrows over a filtered poset, has a further
filtered presentation whose stages satisfy the same lifting property. The construction chooses
a common stage for all lifting problems against the small generating class, then restricts to
closed filtered subsets. This is Simpson's Lemma 9.9.1, with explicit cardinal and smallness
bounds for the lifting-square index types.
-/

public section

open CategoryTheory Limits Cardinal

universe w v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- A lifting problem from a member of `I` to an arrow `g`. -/
structure LiftingSquare (I : MorphismProperty C) (g : Arrow C) where
  /-- The generating arrow. -/
  i : I.toSet
  /-- The commutative square. -/
  square : Arrow.mk i.val.hom ⟶ g

namespace LiftingSquare

variable {I : MorphismProperty C} {g : Arrow C}

/-- The generating arrow underlying a lifting square. -/
abbrev generator (s : LiftingSquare I g) := s.i.val.hom

/-- Membership of the generating arrow in `I`. -/
lemma generator_mem (s : LiftingSquare I g) : I s.generator := s.i.property

end LiftingSquare

variable {I : MorphismProperty C} {J : Type w} [PartialOrder J]
variable {κ₁ κ₂ : Cardinal.{w}} [Fact κ₁.IsRegular] [Fact κ₂.IsRegular]
variable {X : Arrow C} (p : ColimitPresentation J X)

/-- A stage and diagonal solving a lifting square after refinement. -/
structure LiftRefinement (s : LiftingSquare I (p.diag.obj j)) where
  /-- The refined stage. -/
  stage : J
  /-- The map from the original stage. -/
  map : j ⟶ stage
  /-- The diagonal at the refined stage. -/
  lift : s.i.val.right ⟶ (p.diag.obj stage).left
  /-- The upper-left triangle commutes. -/
  fac_left : s.i.val.hom ≫ lift = s.square.left ≫
    (p.diag ⋙ Arrow.leftFunc).map map
  /-- The lower-right triangle commutes. -/
  fac_right : lift ≫ (p.diag.obj stage).hom = s.square.right ≫
    (p.diag ⋙ Arrow.rightFunc).map map

section

variable [IsCardinalFiltered J κ₂] [HasCardinalFilteredColimits C κ₂]
variable [∀ i : I.toSet, IsCardinalPresentable i.val.left κ₁]
variable [∀ i : I.toSet, IsCardinalPresentable i.val.right κ₁]
variable (h : SharplyLT κ₁ κ₂) (hf : I.rlp X.hom)

include h hf in
/-- Every lifting square has a diagonal at a sufficiently large stage. -/
lemma exists_liftRefinement (s : LiftingSquare I (p.diag.obj j)) :
    Nonempty (LiftRefinement p s) := by
  let _ (i : I.toSet) : IsCardinalPresentable i.val.left κ₂ := isCardinalPresentable_of_le _ h.le
  let _ (i : I.toSet) : IsCardinalPresentable i.val.right κ₂ := isCardinalPresentable_of_le _ h.le
  let _ : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ₂ J
  let X' : ColimitPresentation J (Arrow.leftFunc.obj X) :=
    { diag := p.diag ⋙ Arrow.leftFunc
      ι :=
        { app j := (p.ι.app j).left
          naturality _ _ f := congrArg (fun q ↦ q.left) (p.ι.naturality f) }
      isColimit := (isColimitOfPreserves Arrow.leftFunc p.isColimit).ofIsoColimit
        (Cocone.ext (Iso.refl _) (fun j => by
          dsimp
          apply Category.comp_id)) }
  let Y' : ColimitPresentation J (Arrow.rightFunc.obj X) :=
    { diag := p.diag ⋙ Arrow.rightFunc
      ι :=
        { app j := (p.ι.app j).right
          naturality _ _ f := congrArg (fun q ↦ q.right) (p.ι.naturality f) }
      isColimit := (isColimitOfPreserves Arrow.rightFunc p.isColimit).ofIsoColimit
        (Cocone.ext (Iso.refl _) (fun j => by
          dsimp
          apply Category.comp_id)) }
  let _ : IsCardinalPresentable (Arrow.mk s.generator).left κ₂ :=
    inferInstanceAs (IsCardinalPresentable s.i.val.left κ₂)
  let _ : IsCardinalPresentable (Arrow.mk s.generator).right κ₂ :=
    inferInstanceAs (IsCardinalPresentable s.i.val.right κ₂)
  obtain ⟨l⟩ := (Arrow.hasLiftingProperty_iff _ _).1 (hf _ s.generator_mem)
    (s.square ≫ p.ι.app j)
  obtain ⟨k₀, _a, d, hd⟩ := IsCardinalPresentable.exists_hom_above_of_isColimit κ₂
    X'.isColimit l.l j
  have hd' : d ≫ (p.ι.app k₀).left = l.l := hd
  have hl : s.i.val.hom ≫ l.l = (s.square ≫ p.ι.app j).left := l.fac_left
  have hr : l.l ≫ X.hom = (s.square ≫ p.ι.app j).right := l.fac_right
  have hL : (s.i.val.hom ≫ d) ≫ X'.ι.app k₀ = s.square.left ≫ X'.ι.app j := by
    dsimp [X']
    rw [Category.assoc, hd]
    exact hl
  obtain ⟨k₁, b, c, hL'⟩ := IsCardinalPresentable.exists_eq_of_isColimit κ₂
    X'.isColimit (s.i.val.hom ≫ d) s.square.left hL
  have hb : (p.diag ⋙ Arrow.rightFunc).map b ≫ Y'.ι.app k₁ = Y'.ι.app k₀ := by
    change (p.diag.map b).right ≫ (p.ι.app k₁).right = (p.ι.app k₀).right
    exact (congrArg (fun q ↦ q.right) (p.ι.naturality b)).trans (Category.comp_id _)
  have hc : (p.diag ⋙ Arrow.rightFunc).map c ≫ Y'.ι.app k₁ = Y'.ι.app j := by
    change (p.diag.map c).right ≫ (p.ι.app k₁).right = (p.ι.app j).right
    exact (congrArg (fun q ↦ q.right) (p.ι.naturality c)).trans (Category.comp_id _)
  have hR : (d ≫ (p.diag.obj k₀).hom ≫ (p.diag ⋙ Arrow.rightFunc).map b) ≫ Y'.ι.app k₁ =
      (s.square.right ≫ (p.diag ⋙ Arrow.rightFunc).map c) ≫ Y'.ι.app k₁ := by
    simp only [Category.assoc, hb, hc]
    dsimp [Y']
    rw [← (p.ι.app k₀).w, ← Category.assoc, hd']
    simpa using hr
  obtain ⟨k₂, e, hR'⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ₂
    Y'.isColimit _ _ hR
  have hL'' := congrArg (fun q ↦ q ≫ (p.diag ⋙ Arrow.leftFunc).map e) hL'
  exact ⟨{
    stage := k₂
    map := c ≫ e
    lift := d ≫ (p.diag ⋙ Arrow.leftFunc).map (b ≫ e)
    fac_left := by simpa only [Functor.map_comp, Category.assoc] using hL''
    fac_right := by
      rw [Functor.map_comp, Functor.map_comp]
      cat_disch }⟩

end

end CategoryTheory.MorphismProperty
