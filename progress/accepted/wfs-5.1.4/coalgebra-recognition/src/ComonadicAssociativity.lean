/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicRightUnit

/-!
# Associativity for normalized strict-recognition composition

Inner normalized composites are compared to the original vertical pasting, reindexed through their
exact coalgebra round trips. The original associator then compares the two parenthesizations before
transporting back to the exact Prop4 operations. Full normalized coalgebra compatibility and both
identity boundaries are retained explicitly.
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

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)
  {L R : @MorphismProperty C H.toCategoryStruct}
  {G : @FunctorialFactorizationData C H L R}
  (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)

/-- The normalized inner composite compared to the actual original vertical paste. -/
noncomputable def originalNormalizedCompositeSquare {X Y Z : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z) :
    Square D (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e f.coalgebra g.coalgebra)))
      (P.precomposite H V U (P.originalCoalgebra H V U K e f.coalgebra)
        (P.originalCoalgebra H V U K e g.coalgebra) rfl) :=
  reindexSquareLeft H V
    (congrArg (fun a : P.adj.toComonad.Coalgebra => P.inverse.inverse.obj a)
      (P.originalCoalgebra_normalizedComposite H V U K e f.coalgebra g.coalgebra).symm)
    (P.originalCompositeSquare H V U K e f.coalgebra g.coalgebra)

/-- The reverse comparison from the actual original vertical paste. -/
noncomputable def originalNormalizedCompositeSquareSymm {X Y Z : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z) :
    Square D (P.precomposite H V U (P.originalCoalgebra H V U K e f.coalgebra)
      (P.originalCoalgebra H V U K e g.coalgebra) rfl)
      (P.inverse.inverse.obj
        (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e
          f.coalgebra g.coalgebra))) :=
  reindexSquareRight H V
    (congrArg (fun a : P.adj.toComonad.Coalgebra => P.inverse.inverse.obj a)
      (P.originalCoalgebra_normalizedComposite H V U K e f.coalgebra g.coalgebra).symm)
    (P.originalCompositeSquareSymm H V U K e f.coalgebra g.coalgebra)

/-- The normalized composite comparison has identity upper boundary at the displayed source. -/
theorem originalNormalizedCompositeSquare_top_heq_id {X Y Z : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z) :
    (P.originalNormalizedCompositeSquare H V U K e f g).top ≍ Hid H X := by
  let _ : Category.{v} C := H
  exact (reindexSquareLeft_top_heq H V _ _).trans
    ((P.strictInverseSquareOfIso_top_heq H V U _ _
      (P.originalCompositeIso H V U K e f.coalgebra g.coalgebra)).trans
      ((heq_of_eq (P.originalCompositeIso_inv_left H V U K e f.coalgebra g.coalgebra)).trans
        (eqToHom_heq_id_dom X _ (congrArg Arrow.left
          (P.inverseCarrier H V U (P.originalCoalgebra H V U K e f.coalgebra))).symm)))

/-- The normalized composite comparison has identity lower boundary at the displayed target. -/
theorem originalNormalizedCompositeSquare_bottom_heq_id {X Y Z : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z) :
    (P.originalNormalizedCompositeSquare H V U K e f g).bottom ≍ Hid H Z := by
  let _ : Category.{v} C := H
  exact (reindexSquareLeft_bottom_heq H V _ _).trans
    ((P.strictInverseSquareOfIso_bottom_heq H V U _ _
      (P.originalCompositeIso H V U K e f.coalgebra g.coalgebra)).trans
      ((heq_of_eq (P.originalCompositeIso_inv_right H V U K e f.coalgebra g.coalgebra)).trans
        (eqToHom_heq_id_dom Z _ (congrArg Arrow.right
          (P.inverseCarrier H V U (P.originalCoalgebra H V U K e g.coalgebra))).symm)))

/-- The reverse composite comparison has identity upper boundary at the displayed source. -/
theorem originalNormalizedCompositeSquareSymm_top_heq_id {X Y Z : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z) :
    (P.originalNormalizedCompositeSquareSymm H V U K e f g).top ≍ Hid H X := by
  let _ : Category.{v} C := H
  exact (reindexSquareRight_top_heq H V _ _).trans
    ((P.strictInverseSquareOfIsoSymm_top_heq H V U _ _
      (P.originalCompositeIso H V U K e f.coalgebra g.coalgebra)).trans
      ((heq_of_eq (P.originalCompositeIso_hom_left H V U K e f.coalgebra g.coalgebra)).trans
        ((eqToHom_heq_id_dom _ _ (congrArg Arrow.left
          (P.inverseCarrier H V U (P.originalCoalgebra H V U K e f.coalgebra)))).trans
          (congr_arg_heq (fun A : C => Hid H A) (congrArg Arrow.left
            (P.inverseCarrier H V U (P.originalCoalgebra H V U K e f.coalgebra)))))))

/-- The reverse composite comparison has identity lower boundary at the displayed target. -/
theorem originalNormalizedCompositeSquareSymm_bottom_heq_id {X Y Z : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z) :
    (P.originalNormalizedCompositeSquareSymm H V U K e f g).bottom ≍ Hid H Z := by
  let _ : Category.{v} C := H
  exact (reindexSquareRight_bottom_heq H V _ _).trans
    ((P.strictInverseSquareOfIsoSymm_bottom_heq H V U _ _
      (P.originalCompositeIso H V U K e f.coalgebra g.coalgebra)).trans
      ((heq_of_eq (P.originalCompositeIso_hom_right H V U K e f.coalgebra g.coalgebra)).trans
        ((eqToHom_heq_id_dom _ _ (congrArg Arrow.right
          (P.inverseCarrier H V U (P.originalCoalgebra H V U K e g.coalgebra)))).trans
          (congr_arg_heq (fun A : C => Hid H A) (congrArg Arrow.right
            (P.inverseCarrier H V U (P.originalCoalgebra H V U K e g.coalgebra)))))))

/-- Replace the normalized inner composite on the left by its actual original vertical paste. -/
noncomputable def originalAssocLeftCell {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    Square D
      (P.precomposite H V U
        (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e f.coalgebra g.coalgebra))
        (P.originalCoalgebra H V U K e h.coalgebra) rfl)
      (verticalPaste H V
        (P.precomposite H V U (P.originalCoalgebra H V U K e f.coalgebra)
          (P.originalCoalgebra H V U K e g.coalgebra) rfl)
        (P.inverse.inverse.obj (P.originalCoalgebra H V U K e h.coalgebra))
        (P.precompose H V U (P.originalCoalgebra H V U K e g.coalgebra)
          (P.originalCoalgebra H V U K e h.coalgebra) rfl)) :=
  verticalPasteCell H V (x' := P.precomposite H V U
    (P.originalCoalgebra H V U K e f.coalgebra) (P.originalCoalgebra H V U K e g.coalgebra) rfl)
    _ (P.precompose H V U (P.originalCoalgebra H V U K e g.coalgebra)
      (P.originalCoalgebra H V U K e h.coalgebra) rfl)
    (P.originalNormalizedCompositeSquare H V U K e f g)
    (Square.id (P.inverse.inverse.obj (P.originalCoalgebra H V U K e h.coalgebra)))
    ((P.originalNormalizedCompositeSquare_bottom_heq_id H V U K e f g).trans
      (congr_arg_heq (fun A : C => Hid H A) (P.originalSourceEquality H V U K e h)))

/-- Replace the right-inner actual vertical paste by its normalized composite. -/
noncomputable def originalAssocRightCell {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    Square D
      (verticalPaste H V (P.inverse.inverse.obj (P.originalCoalgebra H V U K e f.coalgebra))
        (P.precomposite H V U (P.originalCoalgebra H V U K e g.coalgebra)
          (P.originalCoalgebra H V U K e h.coalgebra) rfl)
        (P.precompose H V U (P.originalCoalgebra H V U K e f.coalgebra)
          (P.originalCoalgebra H V U K e g.coalgebra) rfl))
      (P.precomposite H V U (P.originalCoalgebra H V U K e f.coalgebra)
        (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e
          g.coalgebra h.coalgebra)) rfl) :=
  verticalPasteCell H V
    (x := P.inverse.inverse.obj (P.originalCoalgebra H V U K e f.coalgebra))
    (x' := P.inverse.inverse.obj (P.originalCoalgebra H V U K e f.coalgebra))
    (y := P.precomposite H V U (P.originalCoalgebra H V U K e g.coalgebra)
      (P.originalCoalgebra H V U K e h.coalgebra) rfl)
    (y' := P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e g.coalgebra h.coalgebra)))
    _ _ (Square.id (P.inverse.inverse.obj (P.originalCoalgebra H V U K e f.coalgebra)))
    (P.originalNormalizedCompositeSquareSymm H V U K e g h)
    ((congr_arg_heq (fun A : C => Hid H A) (P.originalTargetEquality H V U K e f)).trans
      (P.originalNormalizedCompositeSquareSymm_top_heq_id H V U K e g h).symm)

@[simp] theorem originalAssocLeftCell_top {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    (P.originalAssocLeftCell H V U K e f g h).top =
      (P.originalNormalizedCompositeSquare H V U K e f g).top := by
  apply verticalPasteCell_top

@[simp] theorem originalAssocLeftCell_bottom {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    (P.originalAssocLeftCell H V U K e f g h).bottom =
      (Square.id (P.inverse.inverse.obj (P.originalCoalgebra H V U K e h.coalgebra))).bottom := by
  apply verticalPasteCell_bottom

@[simp] theorem originalAssocRightCell_top {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    (P.originalAssocRightCell H V U K e f g h).top =
      (Square.id (P.inverse.inverse.obj (P.originalCoalgebra H V U K e f.coalgebra))).top := by
  apply verticalPasteCell_top

@[simp] theorem originalAssocRightCell_bottom {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    (P.originalAssocRightCell H V U K e f g h).bottom =
      (P.originalNormalizedCompositeSquareSymm H V U K e g h).bottom := by
  apply verticalPasteCell_bottom

/-- The triple structured comparison supplied by the strict original associator. -/
noncomputable def originalAssocSquare {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    Square D
      (P.precomposite H V U
        (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e f.coalgebra g.coalgebra))
        (P.originalCoalgebra H V U K e h.coalgebra) rfl)
      (P.precomposite H V U (P.originalCoalgebra H V U K e f.coalgebra)
        (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e
          g.coalgebra h.coalgebra)) rfl) :=
  Square.comp
    (Square.comp (P.originalAssocLeftCell H V U K e f g h)
      (verticalPasteAssocSquare H V
        (P.precompose H V U (P.originalCoalgebra H V U K e f.coalgebra)
          (P.originalCoalgebra H V U K e g.coalgebra) rfl)
        (P.precompose H V U (P.originalCoalgebra H V U K e g.coalgebra)
          (P.originalCoalgebra H V U K e h.coalgebra) rfl)
        (P.precompose H V U (P.originalCoalgebra H V U K e f.coalgebra)
          (P.originalCoalgebra H V U K e g.coalgebra) rfl)
        (P.precompose H V U (P.originalCoalgebra H V U K e g.coalgebra)
          (P.originalCoalgebra H V U K e h.coalgebra) rfl)))
    (P.originalAssocRightCell H V U K e f g h)

/-- The normalized triple comparison has identity upper boundary up to transport. -/
theorem originalAssocSquare_top_hMap_heq {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    U.hMap (P.originalAssocSquare H V U K e f g h).top ≍ Hid H X := by with_unfolding_all
  let _ : Category.{v} C := H
  let xy := P.precompose H V U (P.originalCoalgebra H V U K e f.coalgebra)
    (P.originalCoalgebra H V U K e g.coalgebra) rfl
  let yz := P.precompose H V U (P.originalCoalgebra H V U K e g.coalgebra)
    (P.originalCoalgebra H V U K e h.coalgebra) rfl
  have hfirst : U.hMap (P.originalNormalizedCompositeSquare H V U K e f g).top ≍ Hid H X :=
    (P.hMap_self_heq H V U _).trans
      (P.originalNormalizedCompositeSquare_top_heq_id H V U K e f g)
  have hsecond : U.hMap (verticalPasteAssocSquare H V xy yz xy yz).top ≍ Hid H X :=
    (P.hMap_self_heq H V U _).trans ((verticalPasteAssocSquare_top_heq H V xy yz xy yz).trans
      (congr_arg_heq (fun A : C => Hid H A) (P.originalSourceEquality H V U K e f).symm))
  have hthird : U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e f.coalgebra))).top ≍ Hid H X :=
    (P.hMap_self_heq H V U _).trans
      (congr_arg_heq (fun A : C => Hid H A) (P.originalSourceEquality H V U K e f).symm)
  change U.hMap (((P.originalAssocLeftCell H V U K e f g h).top ≫
    (verticalPasteAssocSquare H V xy yz xy yz).top) ≫
      (P.originalAssocRightCell H V U K e f g h).top) ≍ Hid H X
  erw [U.hMap_comp, U.hMap_comp, originalAssocLeftCell_top, originalAssocRightCell_top]
  have hc1 := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e
        f.coalgebra g.coalgebra))).src)
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e f.coalgebra)).src)
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e f.coalgebra)).src) X X X
    (U.hMap (P.originalNormalizedCompositeSquare H V U K e f g).top)
    (U.hMap (verticalPasteAssocSquare H V xy yz xy yz).top) (Hid H X) (Hid H X)
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e f.coalgebra g.coalgebra))))
    (congrArg Arrow.left (P.inverseCarrier H V U (P.originalCoalgebra H V U K e f.coalgebra)))
    (congrArg Arrow.left (P.inverseCarrier H V U (P.originalCoalgebra H V U K e f.coalgebra)))
    hfirst hsecond
  have hfirst2 := hc1.trans (heq_of_eq (Category.id_comp (Hid H X)))
  have hc2 := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e
        f.coalgebra g.coalgebra))).src)
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e f.coalgebra)).src)
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e f.coalgebra)).src) X X X
    (U.hMap (P.originalNormalizedCompositeSquare H V U K e f g).top ≫
      U.hMap (verticalPasteAssocSquare H V xy yz xy yz).top)
    (U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e f.coalgebra))).top) (Hid H X) (Hid H X)
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e f.coalgebra g.coalgebra))))
    (congrArg Arrow.left (P.inverseCarrier H V U (P.originalCoalgebra H V U K e f.coalgebra)))
    (congrArg Arrow.left (P.inverseCarrier H V U (P.originalCoalgebra H V U K e f.coalgebra)))
    hfirst2 hthird
  exact hc2.trans (heq_of_eq (Category.id_comp (Hid H X)))

/-- The normalized triple comparison has identity lower boundary up to transport. -/
theorem originalAssocSquare_bottom_hMap_heq {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    U.hMap (P.originalAssocSquare H V U K e f g h).bottom ≍ Hid H W := by with_unfolding_all
  let _ : Category.{v} C := H
  let xy := P.precompose H V U (P.originalCoalgebra H V U K e f.coalgebra)
    (P.originalCoalgebra H V U K e g.coalgebra) rfl
  let yz := P.precompose H V U (P.originalCoalgebra H V U K e g.coalgebra)
    (P.originalCoalgebra H V U K e h.coalgebra) rfl
  have hfirst : U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e h.coalgebra))).bottom ≍ Hid H W :=
    (P.hMap_self_heq H V U _).trans
      (congr_arg_heq (fun A : C => Hid H A) (P.originalTargetEquality H V U K e h))
  have hsecond : U.hMap (verticalPasteAssocSquare H V xy yz xy yz).bottom ≍ Hid H W :=
    (P.hMap_self_heq H V U _).trans ((verticalPasteAssocSquare_bottom_heq H V xy yz xy yz).trans
      (congr_arg_heq (fun A : C => Hid H A) (P.originalTargetEquality H V U K e h)))
  have hthird : U.hMap (P.originalNormalizedCompositeSquareSymm H V U K e g h).bottom ≍
      Hid H W :=
    (P.hMap_self_heq H V U _).trans
      (P.originalNormalizedCompositeSquareSymm_bottom_heq_id H V U K e g h)
  change U.hMap (((P.originalAssocLeftCell H V U K e f g h).bottom ≫
    (verticalPasteAssocSquare H V xy yz xy yz).bottom) ≫
      (P.originalAssocRightCell H V U K e f g h).bottom) ≍ Hid H W
  erw [U.hMap_comp, U.hMap_comp, originalAssocLeftCell_bottom, originalAssocRightCell_bottom]
  have hc1 := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e h.coalgebra)).tgt)
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e h.coalgebra)).tgt)
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e h.coalgebra)).tgt) W W W
    (U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e h.coalgebra))).bottom)
    (U.hMap (verticalPasteAssocSquare H V xy yz xy yz).bottom)
    (Hid H W) (Hid H W)
    (congrArg Arrow.right (P.inverseCarrier H V U (P.originalCoalgebra H V U K e h.coalgebra)))
    (congrArg Arrow.right (P.inverseCarrier H V U (P.originalCoalgebra H V U K e h.coalgebra)))
    (congrArg Arrow.right (P.inverseCarrier H V U (P.originalCoalgebra H V U K e h.coalgebra)))
    hfirst hsecond
  have hfirst2 := hc1.trans (heq_of_eq (Category.id_comp (Hid H W)))
  have hc2 := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e h.coalgebra)).tgt)
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e h.coalgebra)).tgt)
    (U.obj (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e
        g.coalgebra h.coalgebra))).tgt)
    W W W
    (U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e h.coalgebra))).bottom ≫
      U.hMap (verticalPasteAssocSquare H V xy yz xy yz).bottom)
    (U.hMap (P.originalNormalizedCompositeSquareSymm H V U K e g h).bottom)
    (Hid H W) (Hid H W)
    (congrArg Arrow.right (P.inverseCarrier H V U (P.originalCoalgebra H V U K e h.coalgebra)))
    (congrArg Arrow.right (P.inverseCarrier H V U (P.originalCoalgebra H V U K e h.coalgebra)))
    (congrArg Arrow.right (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e g.coalgebra h.coalgebra))))
    hfirst2 hthird
  exact hc2.trans (heq_of_eq (Category.id_comp (Hid H W)))

/-- The original full-coalgebra associator between the two exact parenthesizations. -/
noncomputable def originalAssocHom {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    P.originalComposite H V U K e (P.normalizedComposite H V U K e f.coalgebra g.coalgebra)
        h.coalgebra ⟶
      P.originalComposite H V U K e f.coalgebra
        (P.normalizedComposite H V U K e g.coalgebra h.coalgebra) :=
  (P.originalCompositeIso H V U K e (P.normalizedComposite H V U K e f.coalgebra g.coalgebra)
    h.coalgebra).inv ≫
    (Comonad.comparison P.adj).map (P.originalAssocSquare H V U K e f g h) ≫
    (P.originalCompositeIso H V U K e f.coalgebra
      (P.normalizedComposite H V U K e g.coalgebra h.coalgebra)).hom

/-- The normalized full-coalgebra associator. -/
noncomputable def normalizedAssocHom {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    transportCoalgebra e (P.originalComposite H V U K e
      (P.normalizedComposite H V U K e f.coalgebra g.coalgebra) h.coalgebra) ⟶
      transportCoalgebra e (P.originalComposite H V U K e f.coalgebra
        (P.normalizedComposite H V U K e g.coalgebra h.coalgebra)) :=
  transportHom e (P.originalAssocHom H V U K e f g h)

/-- The normalized associator has identity left component. -/
theorem normalizedAssocHom_f_left {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    (P.normalizedAssocHom H V U K e f g h).f.left = Hid H X := by
  let _ : Category.{v} C := H
  change ((P.originalCompositeIso H V U K e
    (P.normalizedComposite H V U K e f.coalgebra g.coalgebra) h.coalgebra).inv.f ≫
    (totalArrowFunctor (D := D) H V U).map (P.originalAssocSquare H V U K e f g h) ≫
      (P.originalCompositeIso H V U K e f.coalgebra
        (P.normalizedComposite H V U K e g.coalgebra h.coalgebra)).hom.f).left = Hid H X
  have hproj : ((P.originalCompositeIso H V U K e
      (P.normalizedComposite H V U K e f.coalgebra g.coalgebra) h.coalgebra).inv.f ≫
      (totalArrowFunctor (D := D) H V U).map (P.originalAssocSquare H V U K e f g h) ≫
        (P.originalCompositeIso H V U K e f.coalgebra
          (P.normalizedComposite H V U K e g.coalgebra h.coalgebra)).hom.f).left =
      (P.originalCompositeIso H V U K e
        (P.normalizedComposite H V U K e f.coalgebra g.coalgebra) h.coalgebra).inv.f.left ≫
        U.hMap (P.originalAssocSquare H V U K e f g h).top ≫
        (P.originalCompositeIso H V U K e f.coalgebra
          (P.normalizedComposite H V U K e g.coalgebra h.coalgebra)).hom.f.left := rfl
  erw [hproj, originalCompositeIso_inv_left, originalCompositeIso_hom_left]
  symm
  apply (conj_eqToHom_iff_heq (Hid H X) (U.hMap (P.originalAssocSquare H V U K e f g h).top)
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e
        f.coalgebra g.coalgebra)))).symm
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e f.coalgebra))).symm).2
  exact (P.originalAssocSquare_top_hMap_heq H V U K e f g h).symm

/-- The normalized associator has identity right component. -/
theorem normalizedAssocHom_f_right {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    (P.normalizedAssocHom H V U K e f g h).f.right = Hid H W := by
  let _ : Category.{v} C := H
  change ((P.originalCompositeIso H V U K e
    (P.normalizedComposite H V U K e f.coalgebra g.coalgebra) h.coalgebra).inv.f ≫
    (totalArrowFunctor (D := D) H V U).map (P.originalAssocSquare H V U K e f g h) ≫
      (P.originalCompositeIso H V U K e f.coalgebra
        (P.normalizedComposite H V U K e g.coalgebra h.coalgebra)).hom.f).right = Hid H W
  have hproj : ((P.originalCompositeIso H V U K e
      (P.normalizedComposite H V U K e f.coalgebra g.coalgebra) h.coalgebra).inv.f ≫
      (totalArrowFunctor (D := D) H V U).map (P.originalAssocSquare H V U K e f g h) ≫
        (P.originalCompositeIso H V U K e f.coalgebra
          (P.normalizedComposite H V U K e g.coalgebra h.coalgebra)).hom.f).right =
      (P.originalCompositeIso H V U K e
        (P.normalizedComposite H V U K e f.coalgebra g.coalgebra) h.coalgebra).inv.f.right ≫
        U.hMap (P.originalAssocSquare H V U K e f g h).bottom ≫
        (P.originalCompositeIso H V U K e f.coalgebra
          (P.normalizedComposite H V U K e g.coalgebra h.coalgebra)).hom.f.right := rfl
  erw [hproj, originalCompositeIso_inv_right, originalCompositeIso_hom_right]
  symm
  apply (conj_eqToHom_iff_heq (Hid H W) (U.hMap (P.originalAssocSquare H V U K e f g h).bottom)
    (congrArg Arrow.right (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e h.coalgebra))).symm
    (congrArg Arrow.right (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e
        g.coalgebra h.coalgebra)))).symm).2
  exact (P.originalAssocSquare_bottom_hMap_heq H V U K e f g h).symm

/-- The normalized identity-boundary cell proves exact associativity. -/
theorem normalizedAssoc {X Y Z W : C}
    (f : FactorizationComonad.VerticalArrow K X Y) (g : FactorizationComonad.VerticalArrow K Y Z)
    (h : FactorizationComonad.VerticalArrow K Z W) :
    P.normalizedVerticalComposite H V U K e
      (P.normalizedVerticalComposite H V U K e f g) h =
    P.normalizedVerticalComposite H V U K e f
      (P.normalizedVerticalComposite H V U K e g h) := by
  apply verticalArrow_eq_of_identityCell H _ _
    { h := (P.normalizedAssocHom H V U K e f g h).h }
  · exact P.normalizedAssocHom_f_left H V U K e f g h
  · exact P.normalizedAssocHom_f_right H V U K e f g h

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
