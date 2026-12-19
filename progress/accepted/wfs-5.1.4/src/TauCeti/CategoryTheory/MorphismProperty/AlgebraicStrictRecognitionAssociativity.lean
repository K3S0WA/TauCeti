/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicStrictRecognitionRightUnit

/-!
# Associativity for normalized strict-recognition composition

Inner normalized composites are compared to the original vertical pasting, reindexed through their
exact algebra round trips. The original associator then compares the two parenthesizations before
transporting back to the exact Prop4 operations. Full normalized algebra compatibility and both
identity boundaries are retained explicitly.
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

/-- The normalized inner composite compared to the actual original vertical paste. -/
noncomputable def originalNormalizedCompositeSquare {X Y Z : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z) :
    Square D (P.inverse.inverse.obj
      (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e f.algebra g.algebra)))
      (P.precomposite H V U (P.originalAlgebra H V U N e f.algebra)
        (P.originalAlgebra H V U N e g.algebra) rfl) :=
  reindexSquareLeft H V
    (congrArg (fun a : P.adj.toMonad.Algebra => P.inverse.inverse.obj a)
      (P.originalAlgebra_normalizedComposite H V U N e f.algebra g.algebra).symm)
    (P.originalCompositeSquare H V U N e f.algebra g.algebra)

/-- The reverse comparison from the actual original vertical paste. -/
noncomputable def originalNormalizedCompositeSquareSymm {X Y Z : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z) :
    Square D (P.precomposite H V U (P.originalAlgebra H V U N e f.algebra)
      (P.originalAlgebra H V U N e g.algebra) rfl)
      (P.inverse.inverse.obj
        (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e f.algebra g.algebra))) :=
  reindexSquareRight H V
    (congrArg (fun a : P.adj.toMonad.Algebra => P.inverse.inverse.obj a)
      (P.originalAlgebra_normalizedComposite H V U N e f.algebra g.algebra).symm)
    (P.originalCompositeSquareSymm H V U N e f.algebra g.algebra)

/-- The normalized composite comparison has identity upper boundary at the displayed source. -/
theorem originalNormalizedCompositeSquare_top_heq_id {X Y Z : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z) :
    (P.originalNormalizedCompositeSquare H V U N e f g).top ≍ Hid H X := by
  let _ : Category.{v} C := H
  exact (reindexSquareLeft_top_heq H V _ _).trans
    ((P.strictInverseSquareOfIso_top_heq H V U _ _
      (P.originalCompositeIso H V U N e f.algebra g.algebra)).trans
      ((heq_of_eq (P.originalCompositeIso_inv_left H V U N e f.algebra g.algebra)).trans
        (eqToHom_heq_id_dom X _ (congrArg Arrow.left
          (P.inverseCarrier H V U (P.originalAlgebra H V U N e f.algebra))).symm)))

/-- The normalized composite comparison has identity lower boundary at the displayed target. -/
theorem originalNormalizedCompositeSquare_bottom_heq_id {X Y Z : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z) :
    (P.originalNormalizedCompositeSquare H V U N e f g).bottom ≍ Hid H Z := by
  let _ : Category.{v} C := H
  exact (reindexSquareLeft_bottom_heq H V _ _).trans
    ((P.strictInverseSquareOfIso_bottom_heq H V U _ _
      (P.originalCompositeIso H V U N e f.algebra g.algebra)).trans
      ((heq_of_eq (P.originalCompositeIso_inv_right H V U N e f.algebra g.algebra)).trans
        (eqToHom_heq_id_dom Z _ (congrArg Arrow.right
          (P.inverseCarrier H V U (P.originalAlgebra H V U N e g.algebra))).symm)))

/-- The reverse composite comparison has identity upper boundary at the displayed source. -/
theorem originalNormalizedCompositeSquareSymm_top_heq_id {X Y Z : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z) :
    (P.originalNormalizedCompositeSquareSymm H V U N e f g).top ≍ Hid H X := by
  let _ : Category.{v} C := H
  exact (reindexSquareRight_top_heq H V _ _).trans
    ((P.strictInverseSquareOfIsoSymm_top_heq H V U _ _
      (P.originalCompositeIso H V U N e f.algebra g.algebra)).trans
      ((heq_of_eq (P.originalCompositeIso_hom_left H V U N e f.algebra g.algebra)).trans
        ((eqToHom_heq_id_dom _ _ (congrArg Arrow.left
          (P.inverseCarrier H V U (P.originalAlgebra H V U N e f.algebra)))).trans
          (congr_arg_heq (fun A : C => Hid H A) (congrArg Arrow.left
            (P.inverseCarrier H V U (P.originalAlgebra H V U N e f.algebra)))))))

/-- The reverse composite comparison has identity lower boundary at the displayed target. -/
theorem originalNormalizedCompositeSquareSymm_bottom_heq_id {X Y Z : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z) :
    (P.originalNormalizedCompositeSquareSymm H V U N e f g).bottom ≍ Hid H Z := by
  let _ : Category.{v} C := H
  exact (reindexSquareRight_bottom_heq H V _ _).trans
    ((P.strictInverseSquareOfIsoSymm_bottom_heq H V U _ _
      (P.originalCompositeIso H V U N e f.algebra g.algebra)).trans
      ((heq_of_eq (P.originalCompositeIso_hom_right H V U N e f.algebra g.algebra)).trans
        ((eqToHom_heq_id_dom _ _ (congrArg Arrow.right
          (P.inverseCarrier H V U (P.originalAlgebra H V U N e g.algebra)))).trans
          (congr_arg_heq (fun A : C => Hid H A) (congrArg Arrow.right
            (P.inverseCarrier H V U (P.originalAlgebra H V U N e g.algebra)))))))

/-- Replace the normalized inner composite on the left by its actual original vertical paste. -/
noncomputable def originalAssocLeftCell {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    Square D
      (P.precomposite H V U
        (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e f.algebra g.algebra))
        (P.originalAlgebra H V U N e h.algebra) rfl)
      (verticalPaste H V
        (P.precomposite H V U (P.originalAlgebra H V U N e f.algebra)
          (P.originalAlgebra H V U N e g.algebra) rfl)
        (P.inverse.inverse.obj (P.originalAlgebra H V U N e h.algebra))
        (P.precompose H V U (P.originalAlgebra H V U N e g.algebra)
          (P.originalAlgebra H V U N e h.algebra) rfl)) :=
  verticalPasteCell H V (x' := P.precomposite H V U
    (P.originalAlgebra H V U N e f.algebra) (P.originalAlgebra H V U N e g.algebra) rfl)
    _ (P.precompose H V U (P.originalAlgebra H V U N e g.algebra)
      (P.originalAlgebra H V U N e h.algebra) rfl)
    (P.originalNormalizedCompositeSquare H V U N e f g)
    (Square.id (P.inverse.inverse.obj (P.originalAlgebra H V U N e h.algebra)))
    ((P.originalNormalizedCompositeSquare_bottom_heq_id H V U N e f g).trans
      (congr_arg_heq (fun A : C => Hid H A) (P.originalSourceEquality H V U N e h)))

/-- Replace the right-inner actual vertical paste by its normalized composite. -/
noncomputable def originalAssocRightCell {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    Square D
      (verticalPaste H V (P.inverse.inverse.obj (P.originalAlgebra H V U N e f.algebra))
        (P.precomposite H V U (P.originalAlgebra H V U N e g.algebra)
          (P.originalAlgebra H V U N e h.algebra) rfl)
        (P.precompose H V U (P.originalAlgebra H V U N e f.algebra)
          (P.originalAlgebra H V U N e g.algebra) rfl))
      (P.precomposite H V U (P.originalAlgebra H V U N e f.algebra)
        (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e g.algebra h.algebra)) rfl) :=
  verticalPasteCell H V
    (x := P.inverse.inverse.obj (P.originalAlgebra H V U N e f.algebra))
    (x' := P.inverse.inverse.obj (P.originalAlgebra H V U N e f.algebra))
    (y := P.precomposite H V U (P.originalAlgebra H V U N e g.algebra)
      (P.originalAlgebra H V U N e h.algebra) rfl)
    (y' := P.inverse.inverse.obj
      (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e g.algebra h.algebra)))
    _ _ (Square.id (P.inverse.inverse.obj (P.originalAlgebra H V U N e f.algebra)))
    (P.originalNormalizedCompositeSquareSymm H V U N e g h)
    ((congr_arg_heq (fun A : C => Hid H A) (P.originalTargetEquality H V U N e f)).trans
      (P.originalNormalizedCompositeSquareSymm_top_heq_id H V U N e g h).symm)

@[simp] theorem originalAssocLeftCell_top {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    (P.originalAssocLeftCell H V U N e f g h).top =
      (P.originalNormalizedCompositeSquare H V U N e f g).top := by
  apply verticalPasteCell_top

@[simp] theorem originalAssocLeftCell_bottom {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    (P.originalAssocLeftCell H V U N e f g h).bottom =
      (Square.id (P.inverse.inverse.obj (P.originalAlgebra H V U N e h.algebra))).bottom := by
  apply verticalPasteCell_bottom

@[simp] theorem originalAssocRightCell_top {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    (P.originalAssocRightCell H V U N e f g h).top =
      (Square.id (P.inverse.inverse.obj (P.originalAlgebra H V U N e f.algebra))).top := by
  apply verticalPasteCell_top

@[simp] theorem originalAssocRightCell_bottom {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    (P.originalAssocRightCell H V U N e f g h).bottom =
      (P.originalNormalizedCompositeSquareSymm H V U N e g h).bottom := by
  apply verticalPasteCell_bottom

/-- The triple structured comparison supplied by the strict original associator. -/
noncomputable def originalAssocSquare {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    Square D
      (P.precomposite H V U
        (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e f.algebra g.algebra))
        (P.originalAlgebra H V U N e h.algebra) rfl)
      (P.precomposite H V U (P.originalAlgebra H V U N e f.algebra)
        (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e g.algebra h.algebra)) rfl) :=
  Square.comp
    (Square.comp (P.originalAssocLeftCell H V U N e f g h)
      (verticalPasteAssocSquare H V
        (P.precompose H V U (P.originalAlgebra H V U N e f.algebra)
          (P.originalAlgebra H V U N e g.algebra) rfl)
        (P.precompose H V U (P.originalAlgebra H V U N e g.algebra)
          (P.originalAlgebra H V U N e h.algebra) rfl)
        (P.precompose H V U (P.originalAlgebra H V U N e f.algebra)
          (P.originalAlgebra H V U N e g.algebra) rfl)
        (P.precompose H V U (P.originalAlgebra H V U N e g.algebra)
          (P.originalAlgebra H V U N e h.algebra) rfl)))
    (P.originalAssocRightCell H V U N e f g h)

/-- The normalized triple comparison has identity upper boundary up to transport. -/
theorem originalAssocSquare_top_hMap_heq {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    U.hMap (P.originalAssocSquare H V U N e f g h).top ≍ Hid H X := by with_unfolding_all
  let _ : Category.{v} C := H
  let xy := P.precompose H V U (P.originalAlgebra H V U N e f.algebra)
    (P.originalAlgebra H V U N e g.algebra) rfl
  let yz := P.precompose H V U (P.originalAlgebra H V U N e g.algebra)
    (P.originalAlgebra H V U N e h.algebra) rfl
  have hfirst : U.hMap (P.originalNormalizedCompositeSquare H V U N e f g).top ≍ Hid H X :=
    (P.hMap_self_heq H V U _).trans
      (P.originalNormalizedCompositeSquare_top_heq_id H V U N e f g)
  have hsecond : U.hMap (verticalPasteAssocSquare H V xy yz xy yz).top ≍ Hid H X :=
    (P.hMap_self_heq H V U _).trans ((verticalPasteAssocSquare_top_heq H V xy yz xy yz).trans
      (congr_arg_heq (fun A : C => Hid H A) (P.originalSourceEquality H V U N e f).symm))
  have hthird : U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalAlgebra H V U N e f.algebra))).top ≍ Hid H X :=
    (P.hMap_self_heq H V U _).trans
      (congr_arg_heq (fun A : C => Hid H A) (P.originalSourceEquality H V U N e f).symm)
  change U.hMap (((P.originalAssocLeftCell H V U N e f g h).top ≫
    (verticalPasteAssocSquare H V xy yz xy yz).top) ≫
      (P.originalAssocRightCell H V U N e f g h).top) ≍ Hid H X
  erw [U.hMap_comp, U.hMap_comp, originalAssocLeftCell_top, originalAssocRightCell_top]
  have hc1 := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj
      (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e f.algebra g.algebra))).src)
    (U.obj (P.inverse.inverse.obj (P.originalAlgebra H V U N e f.algebra)).src)
    (U.obj (P.inverse.inverse.obj (P.originalAlgebra H V U N e f.algebra)).src) X X X
    (U.hMap (P.originalNormalizedCompositeSquare H V U N e f g).top)
    (U.hMap (verticalPasteAssocSquare H V xy yz xy yz).top) (Hid H X) (Hid H X)
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e f.algebra g.algebra))))
    (congrArg Arrow.left (P.inverseCarrier H V U (P.originalAlgebra H V U N e f.algebra)))
    (congrArg Arrow.left (P.inverseCarrier H V U (P.originalAlgebra H V U N e f.algebra)))
    hfirst hsecond
  have hfirst2 := hc1.trans (heq_of_eq (Category.id_comp (Hid H X)))
  have hc2 := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj
      (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e f.algebra g.algebra))).src)
    (U.obj (P.inverse.inverse.obj (P.originalAlgebra H V U N e f.algebra)).src)
    (U.obj (P.inverse.inverse.obj (P.originalAlgebra H V U N e f.algebra)).src) X X X
    (U.hMap (P.originalNormalizedCompositeSquare H V U N e f g).top ≫
      U.hMap (verticalPasteAssocSquare H V xy yz xy yz).top)
    (U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalAlgebra H V U N e f.algebra))).top) (Hid H X) (Hid H X)
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e f.algebra g.algebra))))
    (congrArg Arrow.left (P.inverseCarrier H V U (P.originalAlgebra H V U N e f.algebra)))
    (congrArg Arrow.left (P.inverseCarrier H V U (P.originalAlgebra H V U N e f.algebra)))
    hfirst2 hthird
  exact hc2.trans (heq_of_eq (Category.id_comp (Hid H X)))

/-- The normalized triple comparison has identity lower boundary up to transport. -/
theorem originalAssocSquare_bottom_hMap_heq {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    U.hMap (P.originalAssocSquare H V U N e f g h).bottom ≍ Hid H W := by with_unfolding_all
  let _ : Category.{v} C := H
  let xy := P.precompose H V U (P.originalAlgebra H V U N e f.algebra)
    (P.originalAlgebra H V U N e g.algebra) rfl
  let yz := P.precompose H V U (P.originalAlgebra H V U N e g.algebra)
    (P.originalAlgebra H V U N e h.algebra) rfl
  have hfirst : U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalAlgebra H V U N e h.algebra))).bottom ≍ Hid H W :=
    (P.hMap_self_heq H V U _).trans
      (congr_arg_heq (fun A : C => Hid H A) (P.originalTargetEquality H V U N e h))
  have hsecond : U.hMap (verticalPasteAssocSquare H V xy yz xy yz).bottom ≍ Hid H W :=
    (P.hMap_self_heq H V U _).trans ((verticalPasteAssocSquare_bottom_heq H V xy yz xy yz).trans
      (congr_arg_heq (fun A : C => Hid H A) (P.originalTargetEquality H V U N e h)))
  have hthird : U.hMap (P.originalNormalizedCompositeSquareSymm H V U N e g h).bottom ≍
      Hid H W :=
    (P.hMap_self_heq H V U _).trans
      (P.originalNormalizedCompositeSquareSymm_bottom_heq_id H V U N e g h)
  change U.hMap (((P.originalAssocLeftCell H V U N e f g h).bottom ≫
    (verticalPasteAssocSquare H V xy yz xy yz).bottom) ≫
      (P.originalAssocRightCell H V U N e f g h).bottom) ≍ Hid H W
  erw [U.hMap_comp, U.hMap_comp, originalAssocLeftCell_bottom, originalAssocRightCell_bottom]
  have hc1 := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj (P.originalAlgebra H V U N e h.algebra)).tgt)
    (U.obj (P.inverse.inverse.obj (P.originalAlgebra H V U N e h.algebra)).tgt)
    (U.obj (P.inverse.inverse.obj (P.originalAlgebra H V U N e h.algebra)).tgt) W W W
    (U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalAlgebra H V U N e h.algebra))).bottom)
    (U.hMap (verticalPasteAssocSquare H V xy yz xy yz).bottom)
    (Hid H W) (Hid H W)
    (congrArg Arrow.right (P.inverseCarrier H V U (P.originalAlgebra H V U N e h.algebra)))
    (congrArg Arrow.right (P.inverseCarrier H V U (P.originalAlgebra H V U N e h.algebra)))
    (congrArg Arrow.right (P.inverseCarrier H V U (P.originalAlgebra H V U N e h.algebra)))
    hfirst hsecond
  have hfirst2 := hc1.trans (heq_of_eq (Category.id_comp (Hid H W)))
  have hc2 := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj (P.originalAlgebra H V U N e h.algebra)).tgt)
    (U.obj (P.inverse.inverse.obj (P.originalAlgebra H V U N e h.algebra)).tgt)
    (U.obj (P.inverse.inverse.obj
      (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e g.algebra h.algebra))).tgt)
    W W W
    (U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalAlgebra H V U N e h.algebra))).bottom ≫
      U.hMap (verticalPasteAssocSquare H V xy yz xy yz).bottom)
    (U.hMap (P.originalNormalizedCompositeSquareSymm H V U N e g h).bottom)
    (Hid H W) (Hid H W)
    (congrArg Arrow.right (P.inverseCarrier H V U (P.originalAlgebra H V U N e h.algebra)))
    (congrArg Arrow.right (P.inverseCarrier H V U (P.originalAlgebra H V U N e h.algebra)))
    (congrArg Arrow.right (P.inverseCarrier H V U
      (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e g.algebra h.algebra))))
    hfirst2 hthird
  exact hc2.trans (heq_of_eq (Category.id_comp (Hid H W)))

/-- The original full-algebra associator between the two exact parenthesizations. -/
noncomputable def originalAssocHom {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    P.originalComposite H V U N e (P.normalizedComposite H V U N e f.algebra g.algebra)
        h.algebra ⟶
      P.originalComposite H V U N e f.algebra
        (P.normalizedComposite H V U N e g.algebra h.algebra) :=
  (P.originalCompositeIso H V U N e (P.normalizedComposite H V U N e f.algebra g.algebra)
    h.algebra).inv ≫
    (Monad.comparison P.adj).map (P.originalAssocSquare H V U N e f g h) ≫
    (P.originalCompositeIso H V U N e f.algebra
      (P.normalizedComposite H V U N e g.algebra h.algebra)).hom

/-- The normalized full-algebra associator. -/
noncomputable def normalizedAssocHom {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    transportAlgebra e (P.originalComposite H V U N e
      (P.normalizedComposite H V U N e f.algebra g.algebra) h.algebra) ⟶
      transportAlgebra e (P.originalComposite H V U N e f.algebra
        (P.normalizedComposite H V U N e g.algebra h.algebra)) :=
  transportHom e (P.originalAssocHom H V U N e f g h)

/-- The normalized associator has identity left component. -/
theorem normalizedAssocHom_f_left {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    (P.normalizedAssocHom H V U N e f g h).f.left = Hid H X := by
  let _ : Category.{v} C := H
  change ((P.originalCompositeIso H V U N e
    (P.normalizedComposite H V U N e f.algebra g.algebra) h.algebra).inv.f ≫
    (totalArrowFunctor (D := D) H V U).map (P.originalAssocSquare H V U N e f g h) ≫
      (P.originalCompositeIso H V U N e f.algebra
        (P.normalizedComposite H V U N e g.algebra h.algebra)).hom.f).left = Hid H X
  have hproj : ((P.originalCompositeIso H V U N e
      (P.normalizedComposite H V U N e f.algebra g.algebra) h.algebra).inv.f ≫
      (totalArrowFunctor (D := D) H V U).map (P.originalAssocSquare H V U N e f g h) ≫
        (P.originalCompositeIso H V U N e f.algebra
          (P.normalizedComposite H V U N e g.algebra h.algebra)).hom.f).left =
      (P.originalCompositeIso H V U N e
        (P.normalizedComposite H V U N e f.algebra g.algebra) h.algebra).inv.f.left ≫
        U.hMap (P.originalAssocSquare H V U N e f g h).top ≫
        (P.originalCompositeIso H V U N e f.algebra
          (P.normalizedComposite H V U N e g.algebra h.algebra)).hom.f.left := rfl
  erw [hproj, originalCompositeIso_inv_left, originalCompositeIso_hom_left]
  symm
  apply (conj_eqToHom_iff_heq (Hid H X) (U.hMap (P.originalAssocSquare H V U N e f g h).top)
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e f.algebra g.algebra)))).symm
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalAlgebra H V U N e f.algebra))).symm).2
  exact (P.originalAssocSquare_top_hMap_heq H V U N e f g h).symm

/-- The normalized associator has identity right component. -/
theorem normalizedAssocHom_f_right {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    (P.normalizedAssocHom H V U N e f g h).f.right = Hid H W := by
  let _ : Category.{v} C := H
  change ((P.originalCompositeIso H V U N e
    (P.normalizedComposite H V U N e f.algebra g.algebra) h.algebra).inv.f ≫
    (totalArrowFunctor (D := D) H V U).map (P.originalAssocSquare H V U N e f g h) ≫
      (P.originalCompositeIso H V U N e f.algebra
        (P.normalizedComposite H V U N e g.algebra h.algebra)).hom.f).right = Hid H W
  have hproj : ((P.originalCompositeIso H V U N e
      (P.normalizedComposite H V U N e f.algebra g.algebra) h.algebra).inv.f ≫
      (totalArrowFunctor (D := D) H V U).map (P.originalAssocSquare H V U N e f g h) ≫
        (P.originalCompositeIso H V U N e f.algebra
          (P.normalizedComposite H V U N e g.algebra h.algebra)).hom.f).right =
      (P.originalCompositeIso H V U N e
        (P.normalizedComposite H V U N e f.algebra g.algebra) h.algebra).inv.f.right ≫
        U.hMap (P.originalAssocSquare H V U N e f g h).bottom ≫
        (P.originalCompositeIso H V U N e f.algebra
          (P.normalizedComposite H V U N e g.algebra h.algebra)).hom.f.right := rfl
  erw [hproj, originalCompositeIso_inv_right, originalCompositeIso_hom_right]
  symm
  apply (conj_eqToHom_iff_heq (Hid H W) (U.hMap (P.originalAssocSquare H V U N e f g h).bottom)
    (congrArg Arrow.right (P.inverseCarrier H V U
      (P.originalAlgebra H V U N e h.algebra))).symm
    (congrArg Arrow.right (P.inverseCarrier H V U
      (P.originalAlgebra H V U N e (P.normalizedComposite H V U N e g.algebra h.algebra)))).symm).2
  exact (P.originalAssocSquare_bottom_hMap_heq H V U N e f g h).symm

/-- The normalized identity-boundary cell proving exact associativity. -/
noncomputable def normalizedAssocCell {X Y Z W : C}
    (f : Prop4.VerticalAlgebra N X Y) (g : Prop4.VerticalAlgebra N Y Z)
    (h : Prop4.VerticalAlgebra N Z W) :
    Prop4.Cell (Hid H X) (Hid H W)
      (P.normalizedVerticalComposite H V U N e
        (P.normalizedVerticalComposite H V U N e f g) h)
      (P.normalizedVerticalComposite H V U N e f
        (P.normalizedVerticalComposite H V U N e g h)) where
  square := (P.normalizedAssocHom H V U N e f g h).f
  left := P.normalizedAssocHom_f_left H V U N e f g h
  right := P.normalizedAssocHom_f_right H V U N e f g h
  comm := (P.normalizedAssocHom H V U N e f g h).h

end Presentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition
