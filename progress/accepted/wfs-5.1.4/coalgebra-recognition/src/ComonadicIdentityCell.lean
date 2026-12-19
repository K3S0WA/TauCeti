/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicSourceCells

/-!
# Indexed coalgebra equality from an identity-boundary cell

A compatible coalgebra cell with identity horizontal components identifies both the displayed
ordinary arrow and the complete coalgebra structure.  This is the elimination form used by the
unit and associativity proofs.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type u} (H : Category.{v} C)

/-- An identity-boundary cell identifies the complete indexed first-factor coalgebra. -/
theorem verticalArrow_eq_of_identityCell {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    {K : @FactorizationComonad C H L R G} {X Y : C}
    (a b : FactorizationComonad.VerticalArrow K X Y)
    {φ : @Arrow.mk C H _ _ a.hom ⟶ @Arrow.mk C H _ _ b.hom}
    (α : FactorizationComonad.Cell a.coalgebra b.coalgebra φ)
    (hL : φ.left = Hid H X) (hR : φ.right = Hid H Y) : a = b := by
  have hab : b.hom = a.hom := by
    have h := φ.w
    change φ.left ≫ b.hom = a.hom ≫ φ.right at h
    erw [hL, hR, Category.id_comp, Category.comp_id] at h
    exact h
  cases a with
  | mk ah aa =>
    cases b with
    | mk bh ba =>
      cases hab
      apply verticalArrow_ext H (a := ⟨ah, aa⟩) (b := ⟨ah, ba⟩) rfl
      apply heq_of_eq
      apply coalgebraOn_ext_str H
      have hs : φ = 𝟙 (@Arrow.mk C H _ _ ah) := by
        apply Arrow.hom_ext
        · exact hL
        · exact hR
      have hc := α.h
      erw [hs, K.toComonad.map_id, Category.id_comp, Category.comp_id] at hc
      exact hc

end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
