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

/-- A strict double functor preserves a vertical equality transport. -/
lemma vMap_cast {X Y : C} (h : X = Y) :
    U.vMap (Vcast V h) = Hcast H (congrArg U.obj h) := by
  cases h
  simpa only [Vcast, Hcast, eqToHom_refl] using U.vMap_id X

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

/-- The original structured pasting is isomorphic to the exact ordinary composite. -/
def precompositeIso (a b : P.adj.toMonad.Algebra) (hab : a.A.right = b.A.left) :
    CIso H ((totalArrowFunctor (D := D) H V U).obj
      (@precomposite C H V D U F P a b hab))
      (@compositeArrow C H V D U F P a b hab) := by
  letI : Category.{v} C := H
  let hca := @inverseCarrier C H V D U F P a
  let hcb := @inverseCarrier C H V D U F P b
  let haL := congrArg (fun q : CArrow H => q.left) hca
  let haR := congrArg (fun q : CArrow H => q.right) hca
  let hbL := congrArg (fun q : CArrow H => q.left) hcb
  let hbR := congrArg (fun q : CArrow H => q.right) hcb
  let ea : CIso H ((totalArrowFunctor (D := D) H V U).obj
      (P.inverse.inverse.obj a)) a.A := @CategoryTheory.eqToIso _ _ _ _ hca
  let eb : CIso H ((totalArrowFunctor (D := D) H V U).obj
      (P.inverse.inverse.obj b)) b.A := @CategoryTheory.eqToIso _ _ _ _ hcb
  have ha : Hcomp H (Hcast H haL) a.A.hom =
      Hcomp H (U.vMap (P.inverse.inverse.obj a).hom) (Hcast H haR) := by
    simpa only [ea, totalArrowFunctor, Arrow.mk_hom, CategoryTheory.eqToIso,
      Arrow.eqToHom_left, Arrow.eqToHom_right] using Arrow.w ea.hom
  have hb : Hcomp H (Hcast H hbL) b.A.hom =
      Hcomp H (U.vMap (P.inverse.inverse.obj b).hom) (Hcast H hbR) := by
    simpa only [eb, totalArrowFunctor, Arrow.mk_hom, CategoryTheory.eqToIso,
      Arrow.eqToHom_left, Arrow.eqToHom_right] using Arrow.w eb.hom
  have hm : congrArg U.obj (@precompose C H V D U F P a b hab) =
      haR.trans (hab.trans hbL.symm) := Subsingleton.elim _ _
  have hmid : Hcomp H (Hcast H haR) (Hcast H hab) =
      Hcomp H (Hcast H (congrArg U.obj (@precompose C H V D U F P a b hab)))
        (Hcast H hbL) := by
    dsimp only [Hcomp, Hcast]
    rw [hm]
    simp only [eqToHom_trans]
  dsimp only [Hcomp, Hcast] at ha hb hmid
  refine @Arrow.isoMk C H _ _ (@CategoryTheory.eqToIso C H _ _ haL)
    (@CategoryTheory.eqToIso C H _ _ hbR) ?_
  dsimp only [precomposite, totalArrowFunctor, compositeArrow]
  rw [U.vMap_comp, U.vMap_comp, vMap_cast]
  dsimp only [Hcomp, Hcast, CategoryTheory.eqToIso, Arrow.mk_hom, edgeComp]
  rw [Category.assoc (self := H) a.A.hom (eqToHom hab) b.A.hom]
  rw [← Category.assoc (self := H) (eqToHom haL) a.A.hom
    (eqToHom hab ≫ b.A.hom)]
  rw [ha]
  rw [Category.assoc (self := H) (U.vMap (P.inverse.inverse.obj a).hom)
    (eqToHom haR) (eqToHom hab ≫ b.A.hom)]
  rw [← Category.assoc (self := H) (eqToHom haR) (eqToHom hab) b.A.hom]
  rw [hmid]
  rw [Category.assoc (self := H)
    (eqToHom (congrArg U.obj (@precompose C H V D U F P a b hab)))
    (eqToHom hbL) b.A.hom]
  rw [hb]
  simp only [Category.assoc]

/-- The identity full algebra supplied by the original vertical identity. -/
def identityAlgebra (X : C) : ExactAlgebra H P.adj.toMonad
    (identityArrow H X) :=
  ⟨Algebra.ofCarrierIso ((Monad.comparison P.adj).obj (VerticalArrow.id X))
    (identityIso (D := D) H V U P X), rfl⟩

/-- The composite full algebra supplied by original vertical composition. -/
def compositeAlgebra (a b : P.adj.toMonad.Algebra) (hab : a.A.right = b.A.left) :
    ExactAlgebra H P.adj.toMonad (@compositeArrow C H V D U F P a b hab) :=
  ⟨Algebra.ofCarrierIso ((Monad.comparison P.adj).obj
      (@precomposite C H V D U F P a b hab))
    (@precompositeIso C H V D U F P a b hab), rfl⟩

/-!

This closes the carrier-isomorphism and exact-carrier algebra stage.  Transport of Prop4's full
composition, formation of an AWFS, and comparison with the original strict double category are
not claimed here.
-/

end Presentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition
