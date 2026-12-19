/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicStrictRecognitionCells
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicStrictRecognitionFactorization

/-!
# Exact-arrow algebra composition from a strict double-category presentation

A strict EM inverse supplies actual carrier equalities, not merely object-level essential
surjectivity.  This file uses those equalities to compose the original structured vertical arrows,
then transports the comparison algebra to the exact ordinary composite carrier.  No input AWFS or
new recognition premise is introduced.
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

/-- The category of ordinary arrows induced by the explicit horizontal category value. -/
abbrev ArrowCategory (_ : Category.{v} C) : Category.{v} (CArrow ‹Category.{v} C›) :=
  letI : Category.{v} C := ‹Category.{v} C›
  inferInstance

/-- An ordinary-arrow isomorphism, with its category instance pinned. -/
abbrev CIso (H : Category.{v} C) (f g : CArrow H) := @Iso (CArrow H) (ArrowCategory H) f g

/-- An EM algebra whose carrier is exactly the displayed ordinary arrow. -/
abbrev ExactAlgebra (_ : Category.{v} C)
    (T : Monad (@Arrow C ‹Category.{v} C›)) (f : @Arrow C ‹Category.{v} C›) :=
  {a : T.Algebra // a.A = f}

namespace Presentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : Presentation (D := D) H V U F)

/-- The strict comparison followed by its inverse gives an actual carrier equality. -/
lemma inverseCarrier (a : P.adj.toMonad.Algebra) :
    (totalArrowFunctor (D := D) H V U).obj (P.inverse.inverse.obj a) = a.A := by
  exact congrArg (fun b : P.adj.toMonad.Algebra => b.A)
    (P.inverse.comparison_inverse_obj P.adj a)

/-- A transport of `eqToHom` used inside the original vertical category. -/
abbrev Vcast {X Y : C} (h : X = Y) : Edge V X Y :=
  @eqToHom C V.toCategoryStruct X Y h

/-- Compose original vertical arrows with an equality between their middle objects. -/
theorem precompose (a b : P.adj.toMonad.Algebra)
    (hab : a.A.right = b.A.left) :
    (P.inverse.inverse.obj a).tgt = (P.inverse.inverse.obj b).src :=
  (P.obj_eq (P.inverse.inverse.obj a).tgt).symm.trans <|
    (congrArg Arrow.right (@inverseCarrier C H V D U F P a)).trans <|
      hab.trans <| (congrArg Arrow.left (@inverseCarrier C H V D U F P b)).symm.trans <|
        P.obj_eq (P.inverse.inverse.obj b).src

/-- The original vertical arrow representing the composite of two structured arrows. -/
def precomposite (a b : P.adj.toMonad.Algebra)
    (hab : a.A.right = b.A.left) : VerticalArrow D where
  src := (P.inverse.inverse.obj a).src
  tgt := (P.inverse.inverse.obj b).tgt
  hom := edgeComp V (edgeComp V (P.inverse.inverse.obj a).hom
    (Vcast V (@precompose C H V D U F P a b hab))) (P.inverse.inverse.obj b).hom

/-- The ordinary arrow carried by two composable algebras. -/
def compositeArrow (a b : P.adj.toMonad.Algebra)
    (hab : a.A.right = b.A.left) : CArrow H :=
  @Arrow.mk C H _ _
    (Hcomp H
      (Hcomp H a.A.hom
        (@eqToHom C H.toCategoryStruct _ _ hab)) b.A.hom)

/-- The source object is exactly the source of the ordinary composite. -/
lemma precomposite_left (a b : P.adj.toMonad.Algebra) (hab : a.A.right = b.A.left) :
    ((totalArrowFunctor (D := D) H V U).obj
      (@precomposite C H V D U F P a b hab)).left =
      (@compositeArrow C H V D U F P a b hab).left := by
  let hca := @inverseCarrier C H V D U F P a
  have h := congrArg (fun q : CArrow H => q.left) hca
  simpa only [precomposite, totalArrowFunctor, compositeArrow, Arrow.mk_left] using h

/-- The target object is exactly the target of the ordinary composite. -/
lemma precomposite_right (a b : P.adj.toMonad.Algebra) (hab : a.A.right = b.A.left) :
    ((totalArrowFunctor (D := D) H V U).obj
      (@precomposite C H V D U F P a b hab)).right =
      (@compositeArrow C H V D U F P a b hab).right := by
  let hcb := @inverseCarrier C H V D U F P b
  have h := congrArg (fun q : CArrow H => q.right) hcb
  simpa only [precomposite, totalArrowFunctor, compositeArrow, Arrow.mk_right] using h

/-! Deliberate recovery outline: the only proof hole is `precompositeIso`. -/
def precompositeIso (a b : P.adj.toMonad.Algebra) (hab : a.A.right = b.A.left) :
    CIso H ((totalArrowFunctor (D := D) H V U).obj
      (@precomposite C H V D U F P a b hab))
      (@compositeArrow C H V D U F P a b hab) := by
  sorry

/-- The identity full algebra supplied by the original vertical identity. -/
def identityAlgebra (X : C) : ExactAlgebra H P.adj.toMonad
    (identityArrow H X) :=
  ⟨Algebra.ofCarrierIso ((Monad.comparison P.adj).obj (VerticalArrow.id X))
    (identityIso (D := D) H V U P X), rfl⟩

/-- The composite full algebra supplied by original vertical composition. -/
def compositeAlgebra (a b : P.adj.toMonad.Algebra) (hab : a.A.right = b.A.left) :
    ExactAlgebra H P.adj.toMonad (@compositeArrow C H V D U F P a b hab) :=
  ⟨Algebra.ofCarrierIso ((Monad.comparison P.adj).obj (@precomposite C H V D U F P a b hab))
    (@precompositeIso C H V D U F P a b hab), rfl⟩

end Presentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition
