/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import InverseComparison

/-!
# The original strict double-category comparison

Forward and inverse comparisons assemble into a strict double isomorphism over concrete squares.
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

/-- Transporting a horizontal edge along equal endpoints is heterogeneously itself. -/
theorem horizontalTransport_heq {X Y X' Y' : C} (hX : X' = X)
    (hY : Y' = Y) (f : Edge H X Y) :
    Hcomp H (Hcomp H (Hcast H hX) f) (Hcast H hY.symm) ≍ f := by
  cases hX
  cases hY
  simp [Hcomp, Hcast]

include P in
/-- The concrete horizontal map is heterogeneously the original horizontal edge. -/
theorem hMap_self_heq {X Y : C} (f : Edge H X Y) : U.hMap f ≍ f := by
  exact (heq_of_eq (P.hMap_eq f)).trans
    (horizontalTransport_heq H (P.obj_eq X) (P.obj_eq Y) f)

/-- Cells of an AWFS are heterogeneously equal as soon as their boundaries are equal. -/
theorem algebraCell_heq {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {a b c d a' b' c' d' : C}
    {p : Edge H a b} {q : Edge H c d} {p' : Edge H a' b'} {q' : Edge H c' d'}
    {l : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b d}
    {l' : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a' c'}
    {r' : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b' d'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (hp : p ≍ p') (hq : q ≍ q') (hl : l ≍ l') (hr : r ≍ r')
    (α : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p q l r)
    (β : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p' q' l' r') : α ≍ β := by
  cases ha
  cases hb
  cases hc
  cases hd
  cases eq_of_heq hp
  cases eq_of_heq hq
  cases eq_of_heq hl
  cases eq_of_heq hr
  apply heq_of_eq
  apply Subsingleton.elim

/-- The inverse preserves vertical identities, by cancellation against the forward identity. -/
theorem inverseVertical_id (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    (hid : ∀ X, P.forwardVertical H V U Q (VerticalArrow.id X) =
      CoalgebraLiftOperation.identityVerticalAlgebra
        (A := Q.toAlgebraicWFS) (U.obj X)) (X : C) :
    P.inverseVertical H V U
      (CoalgebraLiftOperation.identityVerticalAlgebra (A := Q.toAlgebraicWFS) X) =
      edgeId V X := by
  apply P.forwardVertical_injective H V U Q
  let hrt := P.forwardVertical_inverseVertical H V U
    (CoalgebraLiftOperation.identityVerticalAlgebra (A := Q.toAlgebraicWFS) X)
  let hi := congr_arg_heq
    (fun Z : C => CoalgebraLiftOperation.identityVerticalAlgebra
      (A := Q.toAlgebraicWFS) Z) (P.obj_eq X)
  exact eq_of_heq ((hrt.trans hi.symm).trans (heq_of_eq (hid X)).symm)

/-- The inverse preserves vertical composition, by cancellation against forward composition. -/
theorem inverseVertical_comp (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U Q (edgeArrow H V (edgeComp V f g)) =
        (P.forwardVertical H V U Q (edgeArrow H V f)).comp
          (P.forwardVertical H V U Q (edgeArrow H V g)))
    {X Y Z : C} (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y)
    (g : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS Y Z) :
    P.inverseVertical H V U (f.comp g) =
      edgeComp V (P.inverseVertical H V U f) (P.inverseVertical H V U g) := by
  apply P.forwardVertical_injective H V U Q
  let hrt := P.forwardVertical_inverseVertical H V U (f.comp g)
  let hf := P.forwardVertical_inverseVertical H V U f
  let hg := P.forwardVertical_inverseVertical H V U g
  let hc := @CategoryTheory.heq_comp C (AlgebraicWFS.verticalCategory Q.toAlgebraicWFS)
    (U.obj X) (U.obj Y) (U.obj Z) X Y Z
    (P.forwardVertical H V U Q (P.inverseVerticalArrow H V U f))
    (P.forwardVertical H V U Q (P.inverseVerticalArrow H V U g)) f g
    (P.obj_eq X) (P.obj_eq Y) (P.obj_eq Z) hf hg
  exact eq_of_heq ((hrt.trans hc.symm).trans
    (heq_of_eq (hcomp (P.inverseVertical H V U f) (P.inverseVertical H V U g))).symm)

/-- A strict EM inverse also inverts comparison on morphisms, heterogeneously. -/
theorem inverse_comparison_map_heq {a b : P.adj.toMonad.Algebra} (φ : a ⟶ b) :
    (Monad.comparison P.adj).map (P.inverse.inverse.map φ) ≍ φ := by
  exact Functor.hcongr_hom P.inverse.inverse_comparison φ

/-- The presentation's other strict inverse law on morphisms. -/
theorem comparison_inverse_map {x y : VerticalArrow D} (φ : x ⟶ y) :
    P.inverse.inverse.map ((Monad.comparison P.adj).map φ) ≍ φ := by
  exact Functor.hcongr_hom P.comparison_inverse φ

/-- The complete raw-monad algebra morphism represented by a reconstructed cell. -/
noncomputable def reconstructedCellHom
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b d}
    (α : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p q l r) :
    reconstructedMonadAlgebra H V U P l ⟶ reconstructedMonadAlgebra H V U P r :=
  (Prop4.RoundTrip.ofReconstructedCell Q α).toMonadHom

@[simp] lemma reconstructedCellHom_f
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b d}
    (α : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p q l r) :
    (P.reconstructedCellHom H V U α).f = α.square := rfl

/-- Transport a reconstructed cell back to the original monad. -/
noncomputable def originalCellHom
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b d}
    (α : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p q l r) :
    P.originalMonadAlgebra H V U l ⟶ P.originalMonadAlgebra H V U r :=
  untransportHom P.identityConnectedData.isoNormalizedMonad
    (transportHom P.identityConnectedData.topRightMonadIsoNormalizedMonad
      (P.reconstructedCellHom H V U α))

@[simp] lemma originalCellHom_f
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b d}
    (α : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p q l r) :
    (P.originalCellHom H V U α).f = α.square := rfl

/-- The strict-inverse square before its horizontal and vertical boundaries are reindexed. -/
noncomputable def inverseRawSquare
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b d}
    (α : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p q l r) :=
  P.inverse.inverse.map (P.originalCellHom H V U α)

/-- The raw inverse square has the required upper horizontal boundary. -/
lemma inverseRawSquare_top_heq
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b d}
    (α : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p q l r) :
    (P.inverseRawSquare H V U α).top ≍ p := by
  let _ : Category.{v} C := H
  let hL := P.inverse.comparison_inverse_obj P.adj (P.originalMonadAlgebra H V U l)
  let hR := P.inverse.comparison_inverse_obj P.adj (P.originalMonadAlgebra H V U r)
  have hf : ((Monad.comparison P.adj).map (P.inverseRawSquare H V U α)).f ≍
      (P.originalCellHom H V U α).f := by
    exact Functor.postcomp_map_heq
      (F := P.inverse.inverse ⋙ Monad.comparison P.adj)
      (G := 𝟭 P.adj.toMonad.Algebra) (f := P.originalCellHom H V U α)
      P.adj.toMonad.forget hL hR
      (P.inverse_comparison_map_heq H V U (P.originalCellHom H V U α))
  have hLA := congrArg (fun x : P.adj.toMonad.Algebra => x.A) hL
  have hRA := congrArg (fun x : P.adj.toMonad.Algebra => x.A) hR
  have ht := Prefunctor.map_congr_heq (@Arrow.leftFunc C H).toPrefunctor hLA hRA hf
  exact (P.hMap_self_heq H V U (P.inverseRawSquare H V U α).top).symm.trans
    (ht.trans (heq_of_eq α.left))

/-- The raw inverse square has the required lower horizontal boundary. -/
lemma inverseRawSquare_bottom_heq
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b d}
    (α : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p q l r) :
    (P.inverseRawSquare H V U α).bottom ≍ q := by
  let _ : Category.{v} C := H
  let hL := P.inverse.comparison_inverse_obj P.adj (P.originalMonadAlgebra H V U l)
  let hR := P.inverse.comparison_inverse_obj P.adj (P.originalMonadAlgebra H V U r)
  have hf : ((Monad.comparison P.adj).map (P.inverseRawSquare H V U α)).f ≍
      (P.originalCellHom H V U α).f := by
    exact Functor.postcomp_map_heq
      (F := P.inverse.inverse ⋙ Monad.comparison P.adj)
      (G := 𝟭 P.adj.toMonad.Algebra) (f := P.originalCellHom H V U α)
      P.adj.toMonad.forget hL hR
      (P.inverse_comparison_map_heq H V U (P.originalCellHom H V U α))
  have hLA := congrArg (fun x : P.adj.toMonad.Algebra => x.A) hL
  have hRA := congrArg (fun x : P.adj.toMonad.Algebra => x.A) hR
  have ht := Prefunctor.map_congr_heq (@Arrow.rightFunc C H).toPrefunctor hLA hRA hf
  exact (P.hMap_self_heq H V U (P.inverseRawSquare H V U α).bottom).symm.trans
    (ht.trans (heq_of_eq α.right))

/-- Reindex the strict-inverse square to the exact boundaries of the input cell. -/
noncomputable def inverseSquare
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b d}
    (α : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p q l r) :
    Square D (P.inverseVerticalArrow H V U l) (P.inverseVerticalArrow H V U r) :=
  Square.reindex H V
    (VerticalArrow.reendpoint_eq H V (P.inverseRaw H V U l)
      (P.inverseRaw_src H V U l) (P.inverseRaw_tgt H V U l)).symm
    (VerticalArrow.reendpoint_eq H V (P.inverseRaw H V U r)
      (P.inverseRaw_src H V U r) (P.inverseRaw_tgt H V U r)).symm
    (P.inverseRawSquare H V U α)
    (P.inverseRawSquare_top_heq H V U α)
    (P.inverseRawSquare_bottom_heq H V U α)

@[simp] lemma inverseSquare_top
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b d}
    (α : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p q l r) :
    (P.inverseSquare H V U α).top = p := by
  apply Square.reindex_top

@[simp] lemma inverseSquare_bottom
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b d}
    (α : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p q l r) :
    (P.inverseSquare H V U α).bottom = q := by
  apply Square.reindex_bottom

/-- The inverse map on structured cells, with exact displayed horizontal boundaries. -/
noncomputable def inverseCell
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b d}
    (α : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p q l r) :
    D.Cell p q (P.inverseVertical H V U l) (P.inverseVertical H V U r) :=
  DoubleCategoryStruct.Cell.cast (P.inverseSquare_top H V U α)
    (P.inverseSquare_bottom H V U α) rfl rfl (P.inverseSquare H V U α).cell

/-- Forward comparison after inverse comparison is the input AWFS cell. -/
theorem forwardCell_inverseCell
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS b d}
    (α : AlgebraicWFS.AlgebraCell Q.toAlgebraicWFS p q l r) :
    P.forwardCell H V U Q (P.inverseCell H V U α) ≍ α := by
  apply algebraCell_heq H V U P (P.obj_eq a) (P.obj_eq b) (P.obj_eq c) (P.obj_eq d)
  · exact P.hMap_self_heq H V U p
  · exact P.hMap_self_heq H V U q
  · exact P.forwardVertical_inverseVertical H V U l
  · exact P.forwardVertical_inverseVertical H V U r

include P in
/-- Original structured cells with fixed boundaries are equal by strict EM faithfulness. -/
theorem cell_eq {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : Edge V a c} {r : Edge V b d} (α β : D.Cell p q l r) : α = β := by
  let x : VerticalArrow D := edgeArrow H V l
  let y : VerticalArrow D := edgeArrow H V r
  let αs : Square D x y := { top := p, bottom := q, cell := α }
  let βs : Square D x y := { top := p, bottom := q, cell := β }
  have hm : (totalArrowFunctor (D := D) H V U).map αs =
      (totalArrowFunctor (D := D) H V U).map βs := by
    apply Arrow.hom_ext <;> rfl
  have hk : (Monad.comparison P.adj).map αs = (Monad.comparison P.adj).map βs := by
    apply Monad.Algebra.Hom.ext' _ _ _ _ hm
  have hi := congrArg
    (fun φ : (Monad.comparison P.adj).obj x ⟶ (Monad.comparison P.adj).obj y =>
      P.inverse.inverse.map φ) hk
  have hα := Functor.hcongr_hom P.comparison_inverse αs
  have hβ := Functor.hcongr_hom P.comparison_inverse βs
  have hs : αs = βs := eq_of_heq (hα.symm.trans ((heq_of_eq hi).trans hβ))
  have hc : αs.cell ≍ βs.cell := by rw [hs]
  exact eq_of_heq hc

include P in
/-- Original structured cells are heterogeneously equal whenever all boundaries agree. -/
theorem cell_heq {a b c d a' b' c' d' : C}
    {p : Edge H a b} {q : Edge H c d} {p' : Edge H a' b'} {q' : Edge H c' d'}
    {l : Edge V a c} {r : Edge V b d} {l' : Edge V a' c'} {r' : Edge V b' d'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (hp : p ≍ p') (hq : q ≍ q') (hl : l ≍ l') (hr : r ≍ r')
    (α : D.Cell p q l r) (β : D.Cell p' q' l' r') : α ≍ β := by
  cases ha
  cases hb
  cases hc
  cases hd
  cases eq_of_heq hp
  cases eq_of_heq hq
  cases eq_of_heq hl
  cases eq_of_heq hr
  exact heq_of_eq (P.cell_eq H V U α β)

/-- Assemble the inverse concrete strict double functor from the two forward comparisons. -/
noncomputable def inverseOfVerticalLaws
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    (hid : ∀ X, P.forwardVertical H V U Q (VerticalArrow.id X) =
      CoalgebraLiftOperation.identityVerticalAlgebra
        (A := Q.toAlgebraicWFS) (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U Q (edgeArrow H V (edgeComp V f g)) =
        (P.forwardVertical H V U Q (edgeArrow H V f)).comp
          (P.forwardVertical H V U Q (edgeArrow H V g))) :
    StrictDoubleFunctor (AlgebraicWFS.doubleCategory Q.toAlgebraicWFS) D where
  obj a := a
  hMap f := f
  hMap_id _ := rfl
  hMap_comp _ _ := rfl
  vMap f := P.inverseVertical H V U f
  vMap_id := P.inverseVertical_id H V U Q hid
  vMap_comp := P.inverseVertical_comp H V U Q hcomp
  map α := P.inverseCell H V U α
  map_hId _ := P.cell_eq H V U _ _
  map_vId _ := P.cell_eq H V U _ _
  map_hComp _ _ := P.cell_eq H V U _ _
  map_vComp _ _ := P.cell_eq H V U _ _

/-- The original presentation is strictly double-isomorphic to the reconstructed algebra double
category once its vertical identity and composition comparisons are established. -/
noncomputable def strictDoubleIsoOfVerticalLaws
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    (hid : ∀ X, P.forwardVertical H V U Q (VerticalArrow.id X) =
      CoalgebraLiftOperation.identityVerticalAlgebra
        (A := Q.toAlgebraicWFS) (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U Q (edgeArrow H V (edgeComp V f g)) =
        (P.forwardVertical H V U Q (edgeArrow H V f)).comp
          (P.forwardVertical H V U Q (edgeArrow H V g))) :
    StrictDoubleIso D (AlgebraicWFS.doubleCategory Q.toAlgebraicWFS) where
  hom := P.forwardOfVerticalLaws H V U Q hid hcomp
  inv := P.inverseOfVerticalLaws H V U Q hid hcomp
  hom_inv_id := by
    apply StrictDoubleFunctor.hext
    · exact P.obj_eq
    · intro a b f
      exact P.hMap_self_heq H V U f
    · intro a b f
      exact P.inverseVertical_forward H V U Q f
    · intro a b c d p q l r α
      apply P.cell_heq H V U (P.obj_eq a) (P.obj_eq b) (P.obj_eq c) (P.obj_eq d)
      · exact P.hMap_self_heq H V U p
      · exact P.hMap_self_heq H V U q
      · exact P.inverseVertical_forward H V U Q l
      · exact P.inverseVertical_forward H V U Q r
  inv_hom_id := by
    apply StrictDoubleFunctor.hext
    · exact P.obj_eq
    · intro a b f
      exact P.hMap_self_heq H V U f
    · intro a b f
      exact P.forwardVertical_inverseVertical H V U f
    · intro a b c d p q l r α
      exact P.forwardCell_inverseCell H V U α

/-- The forward half of the strict double isomorphism recovers the original concrete functor. -/
theorem strictDoubleIsoOfVerticalLaws_hom_comp_forgetful
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    (hid : ∀ X, P.forwardVertical H V U Q (VerticalArrow.id X) =
      CoalgebraLiftOperation.identityVerticalAlgebra
        (A := Q.toAlgebraicWFS) (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U Q (edgeArrow H V (edgeComp V f g)) =
        (P.forwardVertical H V U Q (edgeArrow H V f)).comp
          (P.forwardVertical H V U Q (edgeArrow H V g))) :
    (P.strictDoubleIsoOfVerticalLaws H V U Q hid hcomp).hom.comp
      (AlgebraicWFS.forgetful Q.toAlgebraicWFS) = U :=
  P.forwardOfVerticalLaws_comp_forgetful H V U Q hid hcomp

/-- The forward comparison is identity on objects up to the presentation's recorded equality. -/
theorem strictDoubleIsoOfVerticalLaws_hom_obj
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    (hid : ∀ X, P.forwardVertical H V U Q (VerticalArrow.id X) =
      CoalgebraLiftOperation.identityVerticalAlgebra
        (A := Q.toAlgebraicWFS) (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U Q (edgeArrow H V (edgeComp V f g)) =
        (P.forwardVertical H V U Q (edgeArrow H V f)).comp
          (P.forwardVertical H V U Q (edgeArrow H V g))) (a : C) :
    (P.strictDoubleIsoOfVerticalLaws H V U Q hid hcomp).hom.obj a = a :=
  P.obj_eq a

end Presentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition
