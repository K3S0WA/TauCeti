/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicVerticalCells
public import ComonadTransport

/-!
# Normalized full-coalgebra operations from strict recognition

The original identity and accepted `compositeCoalgebra` are placed on the exact carriers required
by Proposition 4 and then transported, with both EM laws, along a genuine comonad isomorphism. The
source comparison isomorphisms are retained explicitly for subsequent unit, associativity and
source-cell proofs.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open TauCeti StrictDoubleCategory DoubleCategoryStruct
open CategoryTheory.Comonad
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

/-- A full first-factor coalgebra indexed by its complete ordinary-arrow carrier. -/
abbrev ExactArrowCoalgebra (H : Category.{v} C)
    {L R : @MorphismProperty C H.toCategoryStruct}
    (G : @FunctorialFactorizationData C H L R)
    (K : @FactorizationComonad C H L R G) (f : CArrow H) :=
  @FactorizationComonad.CoalgebraOn C H L R G K f.left f.right f.hom

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)
  {L R : @MorphismProperty C H.toCategoryStruct}
  {G : @FunctorialFactorizationData C H L R}
  (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)

/-- The complete original coalgebra underlying a normalized exact-arrow full coalgebra. -/
noncomputable def originalCoalgebra {X Y : C} {f : Edge H X Y}
    (a : @FactorizationComonad.CoalgebraOn C H L R G K X Y f) :
    P.adj.toComonad.Coalgebra :=
  untransportCoalgebra e a.toCoalgebra

/-- The left component of the accepted whole-arrow composite iso is the strict-inverse cast. -/
theorem precompositeIso_hom_left (a b : P.adj.toComonad.Coalgebra)
    (hab : a.A.right = b.A.left) :
    (P.precompositeIso H V U a b hab).hom.left =
      Hcast H (congrArg Arrow.left (P.inverseCarrier H V U a)) := by
  dsimp only [precompositeIso, CategoryTheory.eqToIso]
  rw [Arrow.eqToHom_left]
  dsimp only [Hcast]
  congr 1

/-- The right component of the accepted whole-arrow composite iso is the strict-inverse cast. -/
theorem precompositeIso_hom_right (a b : P.adj.toComonad.Coalgebra)
    (hab : a.A.right = b.A.left) :
    (P.precompositeIso H V U a b hab).hom.right =
      Hcast H (congrArg Arrow.right (P.inverseCarrier H V U b)) := by
  dsimp only [precompositeIso, CategoryTheory.eqToIso]
  rw [Arrow.eqToHom_right]
  dsimp only [Hcast]
  congr 1

/-- The inverse left component is the reversed strict-inverse cast. -/
theorem precompositeIso_inv_left (a b : P.adj.toComonad.Coalgebra)
    (hab : a.A.right = b.A.left) :
    (P.precompositeIso H V U a b hab).inv.left =
      Hcast H (congrArg Arrow.left (P.inverseCarrier H V U a)).symm := by
  dsimp only [precompositeIso, CategoryTheory.eqToIso]
  rw [Arrow.eqToHom_left]
  dsimp only [Hcast]
  congr 1

/-- The inverse right component is the reversed strict-inverse cast. -/
theorem precompositeIso_inv_right (a b : P.adj.toComonad.Coalgebra)
    (hab : a.A.right = b.A.left) :
    (P.precompositeIso H V U a b hab).inv.right =
      Hcast H (congrArg Arrow.right (P.inverseCarrier H V U b)).symm := by
  dsimp only [precompositeIso, CategoryTheory.eqToIso]
  rw [Arrow.eqToHom_right]
  dsimp only [Hcast]
  congr 1

/-- The chosen original identity coalgebra. -/
noncomputable def originalIdentity (X : C) : P.adj.toComonad.Coalgebra :=
  (P.identityCoalgebra H V U X).val

/-- The strict comparison coalgebra is identified with the exact identity coalgebra. -/
noncomputable def originalIdentityIso (X : C) :
    (Comonad.comparison P.adj).obj (VerticalArrow.id X) ≅ P.originalIdentity H V U X :=
  Coalgebra.isoOfCarrierIso ((Comonad.comparison P.adj).obj (VerticalArrow.id X))
    (P.identityIso H V U X)

/-- The chosen normalized identity, with its full counit and coassociativity laws. -/
noncomputable def normalizedIdentity (X : C) :
    ExactArrowCoalgebra H G K (identityArrow H X) where
  str := (transportCoalgebra e (P.originalIdentity H V U X)).a
  counit := (transportCoalgebra e (P.originalIdentity H V U X)).counit
  coassoc := (transportCoalgebra e (P.originalIdentity H V U X)).coassoc

/-- The accepted original vertical composite on the exact ordinary composite carrier. -/
noncomputable def exactCompositeIso {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    CIso H
      (P.compositeArrow H V U (P.originalCoalgebra H V U K e a)
      (P.originalCoalgebra H V U K e b) rfl)
      (@Arrow.mk C H _ _ (Hcomp H f g)) := by
  let _ : Category.{v} C := H
  exact @Arrow.isoMk C H _ _ (Iso.refl _) (Iso.refl _) (by
    dsimp only [compositeArrow, Hcomp]
    erw [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
    -- Select the ordinary horizontal hom equation remaining after the arrow-iso construction.
    change f ≫ g = f ≫ (g ≫ 𝟙 Z)
    exact congrArg (fun k => f ≫ k) (Category.comp_id g).symm)

@[simp] lemma exactCompositeIso_hom_left {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    (P.exactCompositeIso H V U K e a b).hom.left = Hid H X := rfl

@[simp] lemma exactCompositeIso_hom_right {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    (P.exactCompositeIso H V U K e a b).hom.right = Hid H Z := rfl

@[simp] lemma exactCompositeIso_inv_left {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    (P.exactCompositeIso H V U K e a b).inv.left = Hid H X := rfl

@[simp] lemma exactCompositeIso_inv_right {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    (P.exactCompositeIso H V U K e a b).inv.right = Hid H Z := rfl

/-- The original full coalgebra on the exact ordinary composite, built through the accepted
`compositeCoalgebra` and its full carrier transport. -/
noncomputable def originalComposite {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    P.adj.toComonad.Coalgebra :=
  Coalgebra.ofCarrierIso
    (P.compositeCoalgebra H V U (P.originalCoalgebra H V U K e a)
      (P.originalCoalgebra H V U K e b) rfl).val
    (P.exactCompositeIso H V U K e a b)

/-- The normalized binary operation, with full EM counit and coassociativity. -/
noncomputable def normalizedComposite {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ (Hcomp H f g)) where
  str := (transportCoalgebra e (P.originalComposite H V U K e a b)).a
  counit := (transportCoalgebra e (P.originalComposite H V U K e a b)).counit
  coassoc := (transportCoalgebra e (P.originalComposite H V U K e a b)).coassoc

/-- Identify the strict comparison of the original pasting with the exact original composite. -/
noncomputable def originalCompositeIso {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    (Comonad.comparison P.adj).obj
      (P.precomposite H V U (P.originalCoalgebra H V U K e a)
      (P.originalCoalgebra H V U K e b) rfl) ≅
        P.originalComposite H V U K e a b :=
  Coalgebra.isoOfCarrierIso
    ((Comonad.comparison P.adj).obj
      (P.precomposite H V U (P.originalCoalgebra H V U K e a)
      (P.originalCoalgebra H V U K e b) rfl))
    (P.precompositeIso H V U (P.originalCoalgebra H V U K e a)
      (P.originalCoalgebra H V U K e b) rfl) ≪≫
  Coalgebra.isoOfCarrierIso
    (P.compositeCoalgebra H V U (P.originalCoalgebra H V U K e a)
      (P.originalCoalgebra H V U K e b) rfl).val
    (P.exactCompositeIso H V U K e a b)

theorem originalCompositeIso_hom_left {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    (P.originalCompositeIso H V U K e a b).hom.f.left =
      Hcast H (congrArg Arrow.left (P.inverseCarrier H V U (P.originalCoalgebra H V U K e a))) := by
  let _ : Category.{v} C := H
  change ((P.precompositeIso H V U _ _ rfl).hom ≫
    (P.exactCompositeIso H V U K e a b).hom).left = _
  erw [Arrow.comp_left, precompositeIso_hom_left, exactCompositeIso_hom_left,
    Category.comp_id]

theorem originalCompositeIso_hom_right {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    (P.originalCompositeIso H V U K e a b).hom.f.right =
      Hcast H (congrArg Arrow.right
        (P.inverseCarrier H V U (P.originalCoalgebra H V U K e b))) := by
  let _ : Category.{v} C := H
  change ((P.precompositeIso H V U _ _ rfl).hom ≫
    (P.exactCompositeIso H V U K e a b).hom).right = _
  erw [Arrow.comp_right, precompositeIso_hom_right, exactCompositeIso_hom_right,
    Category.comp_id]

theorem originalCompositeIso_inv_left {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    (P.originalCompositeIso H V U K e a b).inv.f.left =
      Hcast H (congrArg Arrow.left
        (P.inverseCarrier H V U (P.originalCoalgebra H V U K e a))).symm := by
  let _ : Category.{v} C := H
  change ((P.exactCompositeIso H V U K e a b).inv ≫
    (P.precompositeIso H V U _ _ rfl).inv).left = _
  erw [Arrow.comp_left, precompositeIso_inv_left, exactCompositeIso_inv_left,
    Category.id_comp]

theorem originalCompositeIso_inv_right {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    (P.originalCompositeIso H V U K e a b).inv.f.right =
      Hcast H (congrArg Arrow.right
        (P.inverseCarrier H V U (P.originalCoalgebra H V U K e b))).symm := by
  let _ : Category.{v} C := H
  change ((P.exactCompositeIso H V U K e a b).inv ≫
    (P.precompositeIso H V U _ _ rfl).inv).right = _
  erw [Arrow.comp_right, precompositeIso_inv_right, exactCompositeIso_inv_right,
    Category.id_comp]

@[simp] theorem originalCoalgebra_normalizedIdentity (X : C) :
    P.originalCoalgebra H V U K e (P.normalizedIdentity H V U K e X) =
      P.originalIdentity H V U X := by with_unfolding_all
  change untransportCoalgebra e (transportCoalgebra e (P.originalIdentity H V U X)) = _
  apply untransport_transport

/-- The strict-inverse representative of a normalized composite recovers its original composite. -/
@[simp] theorem originalCoalgebra_normalizedComposite {X Y Z : C}
    {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e a b) =
      P.originalComposite H V U K e a b := by with_unfolding_all
  change untransportCoalgebra e (transportCoalgebra e (P.originalComposite H V U K e a b)) = _
  apply untransport_transport

/-- The normalized indexed vertical identity. -/
noncomputable def normalizedVerticalIdentity (X : C) :
    FactorizationComonad.VerticalArrow K X X where
  hom := Hid H X
  coalgebra := P.normalizedIdentity H V U K e X

/-- The normalized indexed vertical composite. -/
noncomputable def normalizedVerticalComposite {X Y Z : C}
    (f : FactorizationComonad.VerticalArrow K X Y)
    (g : FactorizationComonad.VerticalArrow K Y Z) :
    FactorizationComonad.VerticalArrow K X Z where
  hom := Hcomp H f.hom g.hom
  coalgebra := P.normalizedComposite H V U K e f.coalgebra g.coalgebra

/-- The strict-inverse square from a normalized-composite representative to the actual original
vertical pasting. -/
noncomputable def originalCompositeSquare {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    Square D (P.inverse.inverse.obj (P.originalComposite H V U K e a b))
      (P.precomposite H V U (P.originalCoalgebra H V U K e a)
      (P.originalCoalgebra H V U K e b) rfl) :=
  P.strictInverseSquareOfIso H V U _ _ (P.originalCompositeIso H V U K e a b)

/-- The reverse comparison square from the actual original vertical pasting. -/
noncomputable def originalCompositeSquareSymm {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f))
    (b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)) :
    Square D (P.precomposite H V U (P.originalCoalgebra H V U K e a)
      (P.originalCoalgebra H V U K e b) rfl)
      (P.inverse.inverse.obj (P.originalComposite H V U K e a b)) :=
  P.strictInverseSquareOfIsoSymm H V U _ _ (P.originalCompositeIso H V U K e a b)

/-- The strict-inverse square comparison for the normalized identity operation. -/
noncomputable def originalIdentitySquare (X : C) :
    Square D (P.inverse.inverse.obj (P.originalIdentity H V U X)) (VerticalArrow.id X) :=
  P.strictInverseSquareOfIso H V U _ _ (P.originalIdentityIso H V U X)

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
