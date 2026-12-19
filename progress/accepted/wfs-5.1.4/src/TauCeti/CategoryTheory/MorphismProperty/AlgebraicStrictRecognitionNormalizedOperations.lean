/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicStrictRecognitionVerticalCells
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicProp4IdentityCell
public import MonadTransport

/-!
# Normalized full-algebra operations from strict recognition

The original identity and accepted `compositeAlgebra` are placed on the exact carriers required
by Proposition 4 and then transported, with both EM laws, along a genuine monad isomorphism. The
source comparison isomorphisms are retained explicitly for subsequent unit, associativity and
source-cell proofs.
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

/-- The complete original algebra underlying a normalized exact-arrow full algebra. -/
noncomputable def originalAlgebra {f : CArrow H} (a : @Prop4.AlgebraOn C H L R G N f) :
    P.adj.toMonad.Algebra :=
  untransportAlgebra e a.toMonadAlgebra

/-- The left component of the accepted whole-arrow composite iso is the strict-inverse cast. -/
theorem precompositeIso_hom_left (a b : P.adj.toMonad.Algebra)
    (hab : a.A.right = b.A.left) :
    (P.precompositeIso H V U a b hab).hom.left =
      Hcast H (congrArg Arrow.left (P.inverseCarrier H V U a)) := by
  dsimp only [precompositeIso, CategoryTheory.eqToIso]
  rw [Arrow.eqToHom_left]
  dsimp only [Hcast]
  congr 1

/-- The right component of the accepted whole-arrow composite iso is the strict-inverse cast. -/
theorem precompositeIso_hom_right (a b : P.adj.toMonad.Algebra)
    (hab : a.A.right = b.A.left) :
    (P.precompositeIso H V U a b hab).hom.right =
      Hcast H (congrArg Arrow.right (P.inverseCarrier H V U b)) := by
  dsimp only [precompositeIso, CategoryTheory.eqToIso]
  rw [Arrow.eqToHom_right]
  dsimp only [Hcast]
  congr 1

/-- The inverse left component is the reversed strict-inverse cast. -/
theorem precompositeIso_inv_left (a b : P.adj.toMonad.Algebra)
    (hab : a.A.right = b.A.left) :
    (P.precompositeIso H V U a b hab).inv.left =
      Hcast H (congrArg Arrow.left (P.inverseCarrier H V U a)).symm := by
  dsimp only [precompositeIso, CategoryTheory.eqToIso]
  rw [Arrow.eqToHom_left]
  dsimp only [Hcast]
  congr 1

/-- The inverse right component is the reversed strict-inverse cast. -/
theorem precompositeIso_inv_right (a b : P.adj.toMonad.Algebra)
    (hab : a.A.right = b.A.left) :
    (P.precompositeIso H V U a b hab).inv.right =
      Hcast H (congrArg Arrow.right (P.inverseCarrier H V U b)).symm := by
  dsimp only [precompositeIso, CategoryTheory.eqToIso]
  rw [Arrow.eqToHom_right]
  dsimp only [Hcast]
  congr 1

/-- The chosen original identity algebra. -/
noncomputable def originalIdentity (X : C) : P.adj.toMonad.Algebra :=
  (P.identityAlgebra H V U X).val

/-- The strict comparison comparison algebra is identified with the exact identity algebra. -/
noncomputable def originalIdentityIso (X : C) :
    (Monad.comparison P.adj).obj (VerticalArrow.id X) ≅ P.originalIdentity H V U X :=
  Algebra.isoOfCarrierIso ((Monad.comparison P.adj).obj (VerticalArrow.id X))
    (P.identityIso H V U X)

/-- The chosen normalized identity, with its full unit and associativity laws. -/
noncomputable def normalizedIdentity (X : C) :
    @Prop4.AlgebraOn C H L R G N (identityArrow H X) where
  str := (transportAlgebra e (P.originalIdentity H V U X)).a
  unit := (transportAlgebra e (P.originalIdentity H V U X)).unit
  assoc := (transportAlgebra e (P.originalIdentity H V U X)).assoc

/-- The accepted original vertical composite on the exact ordinary composite carrier. -/
noncomputable def exactCompositeIso {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    CIso H
      (P.compositeArrow H V U (P.originalAlgebra H V U N e a)
      (P.originalAlgebra H V U N e b) rfl)
      (@Arrow.mk C H _ _ (Hcomp H f g)) := by
  let _ : Category.{v} C := H
  exact @Arrow.isoMk C H _ _ (Iso.refl _) (Iso.refl _) (by
    dsimp only [compositeArrow, Hcomp]
    erw [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
    -- Select the ordinary horizontal hom equation remaining after the arrow-iso construction.
    change f ≫ g = f ≫ (g ≫ 𝟙 Z)
    exact congrArg (fun k => f ≫ k) (Category.comp_id g).symm)

@[simp] lemma exactCompositeIso_hom_left {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    (P.exactCompositeIso H V U N e a b).hom.left = Hid H X := rfl

@[simp] lemma exactCompositeIso_hom_right {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    (P.exactCompositeIso H V U N e a b).hom.right = Hid H Z := rfl

@[simp] lemma exactCompositeIso_inv_left {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    (P.exactCompositeIso H V U N e a b).inv.left = Hid H X := rfl

@[simp] lemma exactCompositeIso_inv_right {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    (P.exactCompositeIso H V U N e a b).inv.right = Hid H Z := rfl

/-- The original full algebra on the exact ordinary composite, built through the accepted
`compositeAlgebra` and its full carrier transport. -/
noncomputable def originalComposite {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    P.adj.toMonad.Algebra :=
  Algebra.ofCarrierIso
    (P.compositeAlgebra H V U (P.originalAlgebra H V U N e a)
      (P.originalAlgebra H V U N e b) rfl).val
    (P.exactCompositeIso H V U N e a b)

/-- The normalized binary operation, with full EM unit and associativity. -/
noncomputable def normalizedComposite {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ (Hcomp H f g)) where
  str := (transportAlgebra e (P.originalComposite H V U N e a b)).a
  unit := (transportAlgebra e (P.originalComposite H V U N e a b)).unit
  assoc := (transportAlgebra e (P.originalComposite H V U N e a b)).assoc

/-- Identify the strict comparison of the original pasting with the exact original composite. -/
noncomputable def originalCompositeIso {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    (Monad.comparison P.adj).obj
      (P.precomposite H V U (P.originalAlgebra H V U N e a)
      (P.originalAlgebra H V U N e b) rfl) ≅
        P.originalComposite H V U N e a b :=
  Algebra.isoOfCarrierIso
    ((Monad.comparison P.adj).obj
      (P.precomposite H V U (P.originalAlgebra H V U N e a)
      (P.originalAlgebra H V U N e b) rfl))
    (P.precompositeIso H V U (P.originalAlgebra H V U N e a)
      (P.originalAlgebra H V U N e b) rfl) ≪≫
  Algebra.isoOfCarrierIso
    (P.compositeAlgebra H V U (P.originalAlgebra H V U N e a)
      (P.originalAlgebra H V U N e b) rfl).val
    (P.exactCompositeIso H V U N e a b)

theorem originalCompositeIso_hom_left {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    (P.originalCompositeIso H V U N e a b).hom.f.left =
      Hcast H (congrArg Arrow.left (P.inverseCarrier H V U (P.originalAlgebra H V U N e a))) := by
  let _ : Category.{v} C := H
  change ((P.precompositeIso H V U _ _ rfl).hom ≫
    (P.exactCompositeIso H V U N e a b).hom).left = _
  erw [Arrow.comp_left, precompositeIso_hom_left, exactCompositeIso_hom_left,
    Category.comp_id]

theorem originalCompositeIso_hom_right {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    (P.originalCompositeIso H V U N e a b).hom.f.right =
      Hcast H (congrArg Arrow.right (P.inverseCarrier H V U (P.originalAlgebra H V U N e b))) := by
  let _ : Category.{v} C := H
  change ((P.precompositeIso H V U _ _ rfl).hom ≫
    (P.exactCompositeIso H V U N e a b).hom).right = _
  erw [Arrow.comp_right, precompositeIso_hom_right, exactCompositeIso_hom_right,
    Category.comp_id]

theorem originalCompositeIso_inv_left {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    (P.originalCompositeIso H V U N e a b).inv.f.left =
      Hcast H (congrArg Arrow.left
        (P.inverseCarrier H V U (P.originalAlgebra H V U N e a))).symm := by
  let _ : Category.{v} C := H
  change ((P.exactCompositeIso H V U N e a b).inv ≫
    (P.precompositeIso H V U _ _ rfl).inv).left = _
  erw [Arrow.comp_left, precompositeIso_inv_left, exactCompositeIso_inv_left,
    Category.id_comp]

theorem originalCompositeIso_inv_right {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    (P.originalCompositeIso H V U N e a b).inv.f.right =
      Hcast H (congrArg Arrow.right
        (P.inverseCarrier H V U (P.originalAlgebra H V U N e b))).symm := by
  let _ : Category.{v} C := H
  change ((P.exactCompositeIso H V U N e a b).inv ≫
    (P.precompositeIso H V U _ _ rfl).inv).right = _
  erw [Arrow.comp_right, precompositeIso_inv_right, exactCompositeIso_inv_right,
    Category.id_comp]

@[simp] theorem originalAlgebra_normalizedIdentity (X : C) :
    P.originalAlgebra H V U N e (P.normalizedIdentity H V U N e X) =
      P.originalIdentity H V U X := by with_unfolding_all
  change untransportAlgebra e (transportAlgebra e (P.originalIdentity H V U X)) = _
  apply untransport_transport

/-- The strict-inverse representative of a normalized composite recovers its original composite. -/
@[simp] theorem originalAlgebra_normalizedComposite {X Y Z : C}
    {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    P.originalAlgebra H V U N e (P.normalizedComposite H V U N e a b) =
      P.originalComposite H V U N e a b := by with_unfolding_all
  change untransportAlgebra e (transportAlgebra e (P.originalComposite H V U N e a b)) = _
  apply untransport_transport

/-- The normalized indexed vertical identity. -/
noncomputable def normalizedVerticalIdentity (X : C) : Prop4.VerticalAlgebra N X X where
  hom := Hid H X
  algebra := P.normalizedIdentity H V U N e X

/-- The normalized indexed vertical composite. -/
noncomputable def normalizedVerticalComposite {X Y Z : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z) :
    Prop4.VerticalAlgebra N X Z where
  hom := Hcomp H f.hom g.hom
  algebra := P.normalizedComposite H V U N e f.algebra g.algebra

/-- The strict-inverse square from a normalized-composite representative to the actual original
vertical pasting. -/
noncomputable def originalCompositeSquare {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    Square D (P.inverse.inverse.obj (P.originalComposite H V U N e a b))
      (P.precomposite H V U (P.originalAlgebra H V U N e a)
      (P.originalAlgebra H V U N e b) rfl) :=
  P.strictInverseSquareOfIso H V U _ _ (P.originalCompositeIso H V U N e a b)

/-- The reverse comparison square from the actual original vertical pasting. -/
noncomputable def originalCompositeSquareSymm {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H L R G N (@Arrow.mk C H _ _ g)) :
    Square D (P.precomposite H V U (P.originalAlgebra H V U N e a)
      (P.originalAlgebra H V U N e b) rfl)
      (P.inverse.inverse.obj (P.originalComposite H V U N e a b)) :=
  P.strictInverseSquareOfIsoSymm H V U _ _ (P.originalCompositeIso H V U N e a b)

/-- The strict-inverse square comparison for the normalized identity operation. -/
noncomputable def originalIdentitySquare (X : C) :
    Square D (P.inverse.inverse.obj (P.originalIdentity H V U X)) (VerticalArrow.id X) :=
  P.strictInverseSquareOfIso H V U _ _ (P.originalIdentityIso H V U X)

end Presentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition
