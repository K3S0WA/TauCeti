/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicStrictRecognitionComposition
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicProp4RoundTrip
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraDoubleForgetful
public import MonadTransport

/-!
# The forward concrete algebra comparison

Strict comparison and normalized algebras give a concrete strict double functor.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition

open CategoryTheory
open CategoryTheory.Monad
open TauCeti StrictDoubleCategory DoubleCategoryStruct

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace Presentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : Presentation (D := D) H V U F)

/-- Bundle a vertical edge as an object of the total vertical-arrow category. -/
abbrev edgeArrow {X Y : C} (f : Edge V X Y) : VerticalArrow D where
  src := X
  tgt := Y
  hom := f

/-- The strict EM comparison algebra on the actual concrete carrier. -/
abbrev comparisonAlgebra (f : VerticalArrow D) : P.adj.toMonad.Algebra :=
  (Monad.comparison P.adj).obj f

/-- Transport that complete algebra to the codomain-normalized monad. -/
noncomputable def normalizedComparisonAlgebra (f : VerticalArrow D) :
    P.identityConnectedData.normalizedMonad.Algebra :=
  transportAlgebra P.identityConnectedData.isoNormalizedMonad (P.comparisonAlgebra H V U f)

/-- Transport the complete normalized algebra back to the raw Prop4 monad along its monad iso. -/
noncomputable def rightMonadComparisonAlgebra (f : VerticalArrow D) :
    P.identityConnectedData.topRightMonad.toMonad.Algebra :=
  untransportAlgebra P.identityConnectedData.topRightMonadIsoNormalizedMonad
    (P.normalizedComparisonAlgebra H V U f)

@[simp] lemma rightMonadComparisonAlgebra_A (f : VerticalArrow D) :
    (P.rightMonadComparisonAlgebra H V U f).A = (P.comparisonAlgebra H V U f).A := rfl

/-- The comparison algebra as an exact-arrow algebra for the raw Prop4 monad. -/
noncomputable def comparisonVertical (f : VerticalArrow D) :
    Prop4.VerticalAlgebra P.identityConnectedData.topRightMonad
      (U.obj f.src) (U.obj f.tgt) where
  hom := U.vMap f.hom
  algebra := {
    str := (P.rightMonadComparisonAlgebra H V U f).a
    unit := (P.rightMonadComparisonAlgebra H V U f).unit
    assoc := (P.rightMonadComparisonAlgebra H V U f).assoc }

@[simp] lemma comparisonVertical_hom (f : VerticalArrow D) :
    (P.comparisonVertical H V U f).hom = U.vMap f.hom := rfl

/-- Convert the comparison algebra to the AWFS reconstructed from a composition law. -/
noncomputable def forwardVertical (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    (f : VerticalArrow D) : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS
      (U.obj f.src) (U.obj f.tgt) :=
  Prop4.RoundTrip.toReconstructedVertical Q (P.comparisonVertical H V U f)

@[simp] lemma forwardVertical_hom
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad) (f : VerticalArrow D) :
    (P.forwardVertical H V U Q f).hom = U.vMap f.hom := rfl

/-- Map an original structured cell to the compatible algebra square for the reconstructed AWFS. -/
noncomputable def forwardCell (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : Edge V a c} {r : Edge V b d} (α : D.Cell p q l r) :
    AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS (U.hMap p) (U.hMap q)
      (P.forwardVertical H V U Q (edgeArrow H V l))
      (P.forwardVertical H V U Q (edgeArrow H V r)) where
  square := (totalArrowFunctor (D := D) H V U).map
    ({ top := p, bottom := q, cell := α } : Square D
      (edgeArrow H V l) (edgeArrow H V r))
  left := rfl
  right := rfl
  comm := by
    exact (untransportHom P.identityConnectedData.topRightMonadIsoNormalizedMonad
      (transportHom P.identityConnectedData.isoNormalizedMonad
        ((Monad.comparison P.adj).map
          ({ top := p, bottom := q, cell := α } : Square D
            (edgeArrow H V l) (edgeArrow H V r))))).h

/-- The reconstructed identity is the transport of the input identity. -/
theorem toReconstructedVertical_identity
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad) (X : C) :
    Prop4.RoundTrip.toReconstructedVertical Q (Q.id X) =
      Prop4.RoundTrip.inducedVerticalIdentity Q X := by
  refine AlgebraicWFS.VerticalAlgebra.ext
    (f := Prop4.RoundTrip.toReconstructedVertical Q (Q.id X))
    (g := Prop4.RoundTrip.inducedVerticalIdentity Q X) rfl ?_
  have h := congrArg (fun a => Prop4.RoundTrip.toReconstructedAlgebra Q a)
    (Prop4.RoundTrip.inducedCompositionOps_identity Q X)
  -- Expose the identity component of the reconstructed operation package.
  change Prop4.RoundTrip.toReconstructedAlgebra Q
    (Prop4.RoundTrip.ofReconstructedAlgebra Q
      (Prop4.RoundTrip.inducedVerticalIdentity Q X).algebra) = _ at h
  rw [Prop4.RoundTrip.toReconstructedAlgebra_of] at h
  exact h.symm

/-- Upgrade a raw identity comparison to the reconstructed identity comparison. -/
theorem forwardVertical_id_of_comparison
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad) (X : C)
    (h : P.comparisonVertical H V U (VerticalArrow.id X) = Q.id (U.obj X)) :
    P.forwardVertical H V U Q (VerticalArrow.id X) =
      CoalgebraLiftOperation.identityVerticalAlgebra
        (A := Q.toAlgebraicWFS) (U.obj X) := by
  -- Expose the exact-arrow adapter around the identity comparison algebra.
  change Prop4.RoundTrip.toReconstructedVertical Q
    (P.comparisonVertical H V U (VerticalArrow.id X)) = _
  rw [h]
  exact P.toReconstructedVertical_identity H V U Q (U.obj X)

/-- Upgrade a raw binary comparison to the reconstructed vertical composition comparison. -/
theorem forwardVertical_comp_of_comparison
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z)
    (h : P.comparisonVertical H V U (edgeArrow H V (edgeComp V f g)) =
      Q.vcomp (P.comparisonVertical H V U (edgeArrow H V f))
        (P.comparisonVertical H V U (edgeArrow H V g))) :
    P.forwardVertical H V U Q (edgeArrow H V (edgeComp V f g)) =
      (P.forwardVertical H V U Q (edgeArrow H V f)).comp
        (P.forwardVertical H V U Q (edgeArrow H V g)) := by
  -- Expose the exact-arrow adapter around the binary comparison algebra.
  change Prop4.RoundTrip.toReconstructedVertical Q
    (P.comparisonVertical H V U (edgeArrow H V (edgeComp V f g))) = _
  rw [h]
  exact Prop4.RoundTrip.toReconstructedVertical_comp Q
    (P.comparisonVertical H V U (edgeArrow H V f))
    (P.comparisonVertical H V U (edgeArrow H V g))

/-- Assemble the forward concrete strict double functor once its vertical identity and composition
comparisons have been proved. All horizontal and cell laws are retained. -/
noncomputable def forwardOfVerticalLaws
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    (hid : ∀ X, P.forwardVertical H V U Q (VerticalArrow.id X) =
      CoalgebraLiftOperation.identityVerticalAlgebra
        (A := Q.toAlgebraicWFS) (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U Q (edgeArrow H V (edgeComp V f g)) =
        (P.forwardVertical H V U Q (edgeArrow H V f)).comp
          (P.forwardVertical H V U Q (edgeArrow H V g))) :
    StrictDoubleFunctor D (AlgebraicWFS.doubleCategory Q.toAlgebraicWFS) where
  obj := U.obj
  hMap := U.hMap
  hMap_id := U.hMap_id
  hMap_comp := U.hMap_comp
  vMap f := P.forwardVertical H V U Q (edgeArrow H V f)
  vMap_id := hid
  vMap_comp := hcomp
  map α := P.forwardCell H V U Q α
  map_hId _ := @Subsingleton.elim _
    (AlgebraicWFS.AlgebraCell.instSubsingleton Q.toAlgebraicWFS) _ _
  map_vId _ := @Subsingleton.elim _
    (AlgebraicWFS.AlgebraCell.instSubsingleton Q.toAlgebraicWFS) _ _
  map_hComp _ _ := @Subsingleton.elim _
    (AlgebraicWFS.AlgebraCell.instSubsingleton Q.toAlgebraicWFS) _ _
  map_vComp _ _ := @Subsingleton.elim _
    (AlgebraicWFS.AlgebraCell.instSubsingleton Q.toAlgebraicWFS) _ _

/-- The assembled comparison is a strict double functor over the original concrete squares. -/
theorem forwardOfVerticalLaws_comp_forgetful
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    (hid : ∀ X, P.forwardVertical H V U Q (VerticalArrow.id X) =
      CoalgebraLiftOperation.identityVerticalAlgebra
        (A := Q.toAlgebraicWFS) (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U Q (edgeArrow H V (edgeComp V f g)) =
        (P.forwardVertical H V U Q (edgeArrow H V f)).comp
          (P.forwardVertical H V U Q (edgeArrow H V g))) :
    (P.forwardOfVerticalLaws H V U Q hid hcomp).comp
      (AlgebraicWFS.forgetful Q.toAlgebraicWFS) = U := by
  refine StrictDoubleFunctor.hext
    (F := (P.forwardOfVerticalLaws H V U Q hid hcomp).comp
      (AlgebraicWFS.forgetful Q.toAlgebraicWFS)) (G := U)
    (fun _ => rfl) (fun _ => .rfl) (fun _ => .rfl) ?_
  intro a b c d p q l r α
  apply heq_of_eq
  apply Subsingleton.elim

end Presentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition
