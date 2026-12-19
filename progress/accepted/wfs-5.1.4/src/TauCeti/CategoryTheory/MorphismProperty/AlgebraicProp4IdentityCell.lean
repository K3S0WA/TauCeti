/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicProp4

/-!
# Equality of indexed full algebras from an identity cell

An identity-boundary cell identifies both displayed ordinary morphisms and the complete full
algebra structures. This is the elimination form used for unit and associativity comparisons in
strict recognition; it uses the cell compatibility equation rather than only carrier equality.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4

open CategoryTheory FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  {F : FunctorialFactorizationData L R} {M : RightMonad F}

namespace VerticalAlgebra

/-- A cell with identity horizontal boundaries identifies the complete indexed full algebras. -/
theorem eq_of_identityCell {X Y : C} (a b : VerticalAlgebra M X Y)
    (α : Cell (𝟙 X) (𝟙 Y) a b) : a = b := by
  have hab : b.hom = a.hom := by
    have h := α.square.w
    change α.square.left ≫ b.hom = a.hom ≫ α.square.right at h
    erw [α.left, α.right, Category.id_comp, Category.comp_id] at h
    exact h
  cases a with | mk ah aa =>
    cases b with | mk bh ba =>
      cases hab
      apply VerticalAlgebra.ext (f := ⟨ah, aa⟩) (g := ⟨ah, ba⟩) rfl
      apply heq_of_eq
      apply AlgebraOn.ext
      have hs : α.square = 𝟙 (Arrow.mk ah) := by
        apply Arrow.hom_ext
        · exact α.left
        · exact α.right
      have hc := α.comm
      erw [hs, Functor.map_id, Category.id_comp, Category.comp_id] at hc
      exact hc.symm


end VerticalAlgebra
end CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4
