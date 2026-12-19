/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicRecovery
public import ComonadTransport

/-!
# Exact-arrow coalgebra composition from the original presentation

The strict co-Eilenberg--Moore inverse supplies actual carrier equalities.  We compose the
original structured vertical arrows, retain the midpoint equality, and transport the comparison
coalgebra to the exact ordinary composite carrier.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open CategoryTheory.Comonad
open CategoryTheory.MorphismProperty.FunctorialFactorizationData
open TauCeti StrictDoubleCategory DoubleCategoryStruct

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

/-- The category of ordinary arrows induced by the explicit horizontal category value. -/
abbrev ArrowCategory (_ : Category.{v} C) : Category.{v} (CArrow ‹Category.{v} C›) :=
  letI : Category.{v} C := ‹Category.{v} C›
  inferInstance

/-- An ordinary-arrow isomorphism, with its category instance pinned. -/
abbrev CIso (H : Category.{v} C) (f g : CArrow H) :=
  @Iso (CArrow H) (ArrowCategory H) f g

/-- An EM coalgebra whose carrier is exactly the displayed ordinary arrow. -/
abbrev ExactCoalgebra (_ : Category.{v} C)
    (G : Comonad (@Arrow C ‹Category.{v} C›)) (f : @Arrow C ‹Category.{v} C›) :=
  {a : G.Coalgebra // a.A = f}

/-- Equality of exact-arrow coalgebras is determined by their structure squares. -/
theorem coalgebraOn_ext_str {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    {K : @FactorizationComonad C H L R G} {X Y : C} {f : Edge H X Y}
    {a b : FactorizationComonad.CoalgebraOn K f} (h : a.str = b.str) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Equality of indexed coalgebras from arrow equality and heterogeneous coalgebra equality. -/
theorem verticalArrow_ext {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    {K : @FactorizationComonad C H L R G} {X Y : C}
    {a b : FactorizationComonad.VerticalArrow K X Y} (hhom : a.hom = b.hom)
    (hcoalgebra : a.coalgebra ≍ b.coalgebra) : a = b := by
  cases a
  cases b
  cases hhom
  cases eq_of_heq hcoalgebra
  rfl

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)

/-- The strict comparison followed by its inverse gives an actual carrier equality. -/
lemma inverseCarrier (a : P.adj.toComonad.Coalgebra) :
    (totalArrowFunctor (D := D) H V U).obj (P.inverse.inverse.obj a) = a.A := by
  exact congrArg (fun b : P.adj.toComonad.Coalgebra => b.A)
    (P.inverse.comparison_inverse_obj P.adj a)

/-- A transport of `eqToHom` used inside the original vertical category. -/
abbrev Vcast {X Y : C} (h : X = Y) : Edge V X Y :=
  @eqToHom C V.toCategoryStruct X Y h

/-- A strict double functor maps an equality cast to the corresponding equality cast. -/
lemma vMap_cast {X Y : C} (h : X = Y) :
    U.vMap (Vcast V h) =
      @eqToHom C H.toCategoryStruct _ _ (congrArg U.obj h) := by
  cases h
  exact U.vMap_id X

/-- Compose original vertical arrows with an equality between their middle objects. -/
theorem precompose (a b : P.adj.toComonad.Coalgebra)
    (hab : a.A.right = b.A.left) :
    (P.inverse.inverse.obj a).tgt = (P.inverse.inverse.obj b).src :=
  (P.obj_eq (P.inverse.inverse.obj a).tgt).symm.trans <|
    (congrArg Arrow.right (@inverseCarrier C H V D U F P a)).trans <|
      hab.trans <| (congrArg Arrow.left (@inverseCarrier C H V D U F P b)).symm.trans <|
        P.obj_eq (P.inverse.inverse.obj b).src

/-- The original vertical arrow representing the composite of two structured arrows. -/
def precomposite (a b : P.adj.toComonad.Coalgebra)
    (hab : a.A.right = b.A.left) : VerticalArrow D where
  src := (P.inverse.inverse.obj a).src
  tgt := (P.inverse.inverse.obj b).tgt
  hom := edgeComp V (edgeComp V (P.inverse.inverse.obj a).hom
    (Vcast V (@precompose C H V D U F P a b hab))) (P.inverse.inverse.obj b).hom

/-- The ordinary arrow carried by two composable coalgebras. -/
def compositeArrow (a b : P.adj.toComonad.Coalgebra)
    (hab : a.A.right = b.A.left) : CArrow H :=
  @Arrow.mk C H _ _
    (Hcomp H (Hcomp H a.A.hom
      (@eqToHom C H.toCategoryStruct _ _ hab)) b.A.hom)

/-- The source object is exactly the source of the ordinary composite. -/
lemma precomposite_left (a b : P.adj.toComonad.Coalgebra)
    (hab : a.A.right = b.A.left) :
    ((totalArrowFunctor (D := D) H V U).obj
      (@precomposite C H V D U F P a b hab)).left =
      (@compositeArrow C H V D U F P a b hab).left := by
  let hca := @inverseCarrier C H V D U F P a
  have h := congrArg (fun q : CArrow H => q.left) hca
  simpa only [precomposite, totalArrowFunctor, compositeArrow, Arrow.mk_left] using h

/-- The target object is exactly the target of the ordinary composite. -/
lemma precomposite_right (a b : P.adj.toComonad.Coalgebra)
    (hab : a.A.right = b.A.left) :
    ((totalArrowFunctor (D := D) H V U).obj
      (@precomposite C H V D U F P a b hab)).right =
      (@compositeArrow C H V D U F P a b hab).right := by
  let hcb := @inverseCarrier C H V D U F P b
  have h := congrArg (fun q : CArrow H => q.right) hcb
  simpa only [precomposite, totalArrowFunctor, compositeArrow, Arrow.mk_right] using h

/-- The original identity coalgebra, with both coalgebra laws retained. -/
def identityCoalgebra (X : C) : ExactCoalgebra H P.adj.toComonad
    (identityArrow H X) :=
  ⟨Coalgebra.ofCarrierIso ((Comonad.comparison P.adj).obj (VerticalArrow.id X))
    (P.identityIso H V U X), rfl⟩

/-- The ordinary composite with its midpoint equality retained as data. -/
def rawComposite {f g : CArrow H} (h : f.right = g.left) : CArrow H :=
  @Arrow.mk C H _ _
    (Hcomp H (Hcomp H f.hom (@eqToHom C H.toCategoryStruct _ _ h)) g.hom)

/-- Equality of both input arrows gives equality of their raw composites. -/
lemma rawComposite_congr {f f' g g' : CArrow H} (hf : f = f') (hg : g = g')
    (h : f.right = g.left) (h' : f'.right = g'.left) :
    rawComposite H h = rawComposite H h' := by
  cases hf
  cases hg
  rfl

/-- The original vertical pasting has the ordinary raw composite as its carrier. -/
lemma total_precomposite_raw (a b : P.adj.toComonad.Coalgebra)
    (hab : a.A.right = b.A.left) :
    (totalArrowFunctor (D := D) H V U).obj
      (@precomposite C H V D U F P a b hab) =
      rawComposite H
        (f := (totalArrowFunctor (D := D) H V U).obj (P.inverse.inverse.obj a))
        (g := (totalArrowFunctor (D := D) H V U).obj (P.inverse.inverse.obj b))
        (congrArg U.obj (@precompose C H V D U F P a b hab)) := by
  have hmid : U.vMap (Vcast V (@precompose C H V D U F P a b hab)) =
      @eqToHom C H.toCategoryStruct _ _
        (congrArg U.obj (@precompose C H V D U F P a b hab)) :=
    vMap_cast H V U (@precompose C H V D U F P a b hab)
  dsimp only [rawComposite, precomposite, totalArrowFunctor, Hcomp, Hcast]
  rw [U.vMap_comp, U.vMap_comp, hmid]
  rfl

/-- The comparison of the original composite is isomorphic to the exact composite. -/
def precompositeIso (a b : P.adj.toComonad.Coalgebra)
    (hab : a.A.right = b.A.left) :
    CIso H ((totalArrowFunctor (D := D) H V U).obj
      (@precomposite C H V D U F P a b hab))
      (@compositeArrow C H V D U F P a b hab) := by
  let hca := @inverseCarrier C H V D U F P a
  let hcb := @inverseCarrier C H V D U F P b
  let hmid : ((totalArrowFunctor (D := D) H V U).obj
      (P.inverse.inverse.obj a)).right =
      ((totalArrowFunctor (D := D) H V U).obj
        (P.inverse.inverse.obj b)).left :=
    congrArg U.obj (@precompose C H V D U F P a b hab)
  have hraw : rawComposite H hmid =
      @compositeArrow C H V D U F P a b hab :=
    rawComposite_congr H hca hcb hmid hab
  exact @CategoryTheory.eqToIso (CArrow H) (ArrowCategory H) _ _
    ((total_precomposite_raw H V U P a b hab).trans hraw)

/-- The composite full coalgebra supplied by original vertical composition. -/
def compositeCoalgebra (a b : P.adj.toComonad.Coalgebra)
    (hab : a.A.right = b.A.left) :
    ExactCoalgebra H P.adj.toComonad (@compositeArrow C H V D U F P a b hab) :=
  ⟨Coalgebra.ofCarrierIso ((Comonad.comparison P.adj).obj
    (@precomposite C H V D U F P a b hab))
    (@precompositeIso C H V D U F P a b hab), rfl⟩

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
