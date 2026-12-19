/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicStrictRecognitionNormalizedCells

/-!
# Horizontal cells on normalized identity algebras

The original horizontal identity square is transported through the two identity comparison
isomorphisms. Its underlying square is computed using `identitySquare_underlying`; therefore the
normalized `vId` field has exactly the prescribed `(p,p)` boundary and full algebra compatibility.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition

open CategoryTheory
open TauCeti StrictDoubleCategory DoubleCategoryStruct
open CategoryTheory.Monad

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace Presentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : Presentation (D := D) H V U F)
  {L R : @MorphismProperty C H.toCategoryStruct}
  {G : @FunctorialFactorizationData C H L R}
  (N : @Prop4.RightMonad C H L R G) (e : P.adj.toMonad ≅ N.toMonad)

/-- A horizontal ordinary map as an original full-algebra map between chosen identity algebras. -/
noncomputable def originalIdentityHom {X Y : C} (p : Edge H X Y) :
    P.originalIdentity H V U X ⟶ P.originalIdentity H V U Y :=
  (P.originalIdentityIso H V U X).inv ≫
    (Monad.comparison P.adj).map (identitySquare H V p) ≫
    (P.originalIdentityIso H V U Y).hom

/-- The underlying square of an original identity map is exactly `(p,p)`. -/
theorem originalIdentityHom_f {X Y : C} (p : Edge H X Y) :
    (P.originalIdentityHom H V U p).f = identityArrowMap H p := by
  let _ : Category.{v} C := H
  change (P.identityIso H V U X).inv ≫
    (totalArrowFunctor (D := D) H V U).map (identitySquare H V p) ≫
      (P.identityIso H V U Y).hom = identityArrowMap H p
  rw [P.identitySquare_underlying, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Transport a horizontal identity map to the normalized monad. -/
noncomputable def normalizedIdentityHom {X Y : C} (p : Edge H X Y) :
    transportAlgebra e (P.originalIdentity H V U X) ⟶
      transportAlgebra e (P.originalIdentity H V U Y) :=
  transportHom e (P.originalIdentityHom H V U p)

/-- The transported horizontal identity map retains the exact ordinary square `(p,p)`. -/
theorem normalizedIdentityHom_f {X Y : C} (p : Edge H X Y) :
    (P.normalizedIdentityHom H V U N e p).f = identityArrowMap H p := by
  exact originalIdentityHom_f H V U P p

/-- The normalized `vId` field, with full source-cell compatibility. -/
noncomputable def normalizedIdentityCell {X Y : C} (p : Edge H X Y) :
    Prop4.Cell p p (P.normalizedVerticalIdentity H V U N e X)
      (P.normalizedVerticalIdentity H V U N e Y) where
  square := (P.normalizedIdentityHom H V U N e p).f
  left := by rw [normalizedIdentityHom_f]; rfl
  right := by rw [normalizedIdentityHom_f]; rfl
  comm := (P.normalizedIdentityHom H V U N e p).h

end Presentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition
