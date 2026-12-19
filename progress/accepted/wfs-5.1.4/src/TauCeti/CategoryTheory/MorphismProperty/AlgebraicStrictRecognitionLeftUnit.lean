/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicStrictRecognitionIdentityCells

/-!
# The left unit for normalized strict-recognition composition

The chosen identity algebra is compared to the original vertical identity, pasted with the strict
inverse of the input, and mapped through the original left-unit cell. The resulting normalized
identity-boundary cell proves equality of complete indexed full algebras.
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

@[simp] theorem originalIdentityIso_hom_left (X : C) :
    (P.originalIdentityIso H V U X).hom.f.left = Hcast H (P.obj_eq X) := rfl

@[simp] theorem originalIdentityIso_hom_right (X : C) :
    (P.originalIdentityIso H V U X).hom.f.right = Hcast H (P.obj_eq X) := rfl

@[simp] theorem originalIdentityIso_inv_left (X : C) :
    (P.originalIdentityIso H V U X).inv.f.left = Hcast H (P.obj_eq X).symm := rfl

@[simp] theorem originalIdentityIso_inv_right (X : C) :
    (P.originalIdentityIso H V U X).inv.f.right = Hcast H (P.obj_eq X).symm := rfl

/-- A normalized algebra's strict-inverse source, identified with its displayed source object. -/
theorem originalSourceEquality {X Y : C}
    (a : Prop4.VerticalAlgebra N X Y) :
    X = (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).src :=
  ((P.obj_eq (P.inverse.inverse.obj
    (P.originalAlgebra H V U N e a.algebra)).src).symm.trans (congrArg Arrow.left
    (P.inverseCarrier H V U (P.originalAlgebra H V U N e a.algebra)))).symm

/-- A normalized algebra's strict-inverse target, identified with its displayed target object. -/
theorem originalTargetEquality {X Y : C}
    (a : Prop4.VerticalAlgebra N X Y) :
    (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt = Y :=
  (P.obj_eq (P.inverse.inverse.obj
    (P.originalAlgebra H V U N e a.algebra)).tgt).symm.trans (congrArg Arrow.right
    (P.inverseCarrier H V U (P.originalAlgebra H V U N e a.algebra)))

/-- The normalized identity comparison's upper boundary is the identity up to transport. -/
theorem originalIdentitySquare_top_heq_id (X : C) :
    (P.originalIdentitySquare H V U X).top ≍ Hid H X := by
  let _ : Category.{v} C := H
  exact (P.strictInverseSquareOfIso_top_heq H V U _ _
    (P.originalIdentityIso H V U X)).trans
      ((heq_of_eq (P.originalIdentityIso_inv_left H V U X)).trans
        (eqToHom_heq_id_dom X (U.obj X) (P.obj_eq X).symm))

/-- The normalized identity comparison's lower boundary is the identity up to transport. -/
theorem originalIdentitySquare_bottom_heq_id (X : C) :
    (P.originalIdentitySquare H V U X).bottom ≍ Hid H X := by
  let _ : Category.{v} C := H
  exact (P.strictInverseSquareOfIso_bottom_heq H V U _ _
    (P.originalIdentityIso H V U X)).trans
      ((heq_of_eq (P.originalIdentityIso_inv_right H V U X)).trans
        (eqToHom_heq_id_dom X (U.obj X) (P.obj_eq X).symm))

/-- The identity comparison reindexed to the normalized identity operation's representative. -/
noncomputable def originalNormalizedIdentitySquare (X : C) :
    Square D (P.inverse.inverse.obj
      (P.originalAlgebra H V U N e (P.normalizedIdentity H V U N e X))) (VerticalArrow.id X) :=
  reindexSquareLeft H V
    (congrArg (fun a : P.adj.toMonad.Algebra => P.inverse.inverse.obj a)
      (P.originalAlgebra_normalizedIdentity H V U N e X).symm)
    (P.originalIdentitySquare H V U X)

/-- The reindexed normalized identity comparison has identity upper boundary. -/
theorem originalNormalizedIdentitySquare_top_heq_id (X : C) :
    (P.originalNormalizedIdentitySquare H V U N e X).top ≍ Hid H X := by
  exact (reindexSquareLeft_top_heq H V _ _).trans
    (P.originalIdentitySquare_top_heq_id H V U X)

/-- The reindexed normalized identity comparison has identity lower boundary. -/
theorem originalNormalizedIdentitySquare_bottom_heq_id (X : C) :
    (P.originalNormalizedIdentitySquare H V U N e X).bottom ≍ Hid H X := by
  exact (reindexSquareLeft_bottom_heq H V _ _).trans
    (P.originalIdentitySquare_bottom_heq_id H V U X)

/-- The original structured cell from the exact left-unit composite to the input representative. -/
noncomputable def originalLeftUnitSquare {X Y : C} (a : Prop4.VerticalAlgebra N X Y) :
    Square D
      (P.precomposite H V U (P.originalAlgebra H V U N e (P.normalizedIdentity H V U N e X))
        (P.originalAlgebra H V U N e a.algebra) rfl)
      (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)) := by
  let hX := P.originalSourceEquality H V U N e a
  have hmid : (P.originalNormalizedIdentitySquare H V U N e X).bottom ≍
      (Square.id (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra))).top :=
    (P.originalNormalizedIdentitySquare_bottom_heq_id H V U N e X).trans
      (congr_arg_heq (fun Z : C => Hid H Z) hX)
  exact Square.comp
    (verticalPasteCell H V _ hX (P.originalNormalizedIdentitySquare H V U N e X)
      (Square.id (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra))) hmid)
    (verticalPasteLeftIdSquare H V _ hX)

/-- The underlying top of the original left-unit comparison is the identity up to transport. -/
theorem originalLeftUnitSquare_top_hMap_heq {X Y : C}
    (a : Prop4.VerticalAlgebra N X Y) :
    U.hMap (P.originalLeftUnitSquare H V U N e a).top ≍ Hid H X := by with_unfolding_all
  let _ : Category.{v} C := H
  let hX := P.originalSourceEquality H V U N e a
  have hmid : (P.originalNormalizedIdentitySquare H V U N e X).bottom ≍
      (Square.id (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra))).top :=
    (P.originalNormalizedIdentitySquare_bottom_heq_id H V U N e X).trans
      (congr_arg_heq (fun Z : C => Hid H Z) hX)
  have hfirst : U.hMap (P.originalNormalizedIdentitySquare H V U N e X).top ≍ Hid H X :=
    (P.hMap_self_heq H V U _).trans (P.originalNormalizedIdentitySquare_top_heq_id H V U N e X)
  have hsecond : U.hMap (verticalPasteLeftIdSquare H V
      (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)) hX).top ≍ Hid H X :=
    (P.hMap_self_heq H V U _).trans (verticalPasteLeftIdSquare_top_heq H V _ hX)
  change U.hMap ((verticalPasteCell H V _ hX (P.originalNormalizedIdentitySquare H V U N e X)
    (Square.id (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra))) hmid).top ≫
      (verticalPasteLeftIdSquare H V _ hX).top) ≍ Hid H X
  erw [verticalPasteCell_top, U.hMap_comp]
  have hc := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj
      (P.originalAlgebra H V U N e (P.normalizedIdentity H V U N e X))).src)
    (U.obj X)
    (U.obj (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).src) X X X
    (U.hMap (P.originalNormalizedIdentitySquare H V U N e X).top)
    (U.hMap (verticalPasteLeftIdSquare H V _ hX).top) (Hid H X) (Hid H X)
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalAlgebra H V U N e (P.normalizedIdentity H V U N e X))))
    (P.obj_eq X)
    (congrArg Arrow.left (P.inverseCarrier H V U (P.originalAlgebra H V U N e a.algebra)))
    hfirst hsecond
  exact hc.trans (heq_of_eq (Category.id_comp (Hid H X)))

/-- The underlying bottom of the original left-unit comparison is the identity up to transport. -/
theorem originalLeftUnitSquare_bottom_hMap_heq {X Y : C}
    (a : Prop4.VerticalAlgebra N X Y) :
    U.hMap (P.originalLeftUnitSquare H V U N e a).bottom ≍ Hid H Y := by with_unfolding_all
  let _ : Category.{v} C := H
  let hX := P.originalSourceEquality H V U N e a
  have hmid : (P.originalNormalizedIdentitySquare H V U N e X).bottom ≍
      (Square.id (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra))).top :=
    (P.originalNormalizedIdentitySquare_bottom_heq_id H V U N e X).trans
      (congr_arg_heq (fun Z : C => Hid H Z) hX)
  have hfirst : U.hMap (Square.id
      (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra))).bottom ≍
      Hid H (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt := by
    apply P.hMap_self_heq
  have hsecond : U.hMap (verticalPasteLeftIdSquare H V _ hX).bottom ≍
      Hid H (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt :=
    (P.hMap_self_heq H V U _).trans (verticalPasteLeftIdSquare_bottom_heq H V _ hX)
  change U.hMap ((verticalPasteCell H V _ hX (P.originalNormalizedIdentitySquare H V U N e X)
    (Square.id (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra))) hmid).bottom ≫
      (verticalPasteLeftIdSquare H V _ hX).bottom) ≍ Hid H Y
  erw [verticalPasteCell_bottom, U.hMap_comp]
  have hc := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt)
    (U.obj (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt)
    (U.obj (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt)
    (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt
    (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt
    (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt
    (U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalAlgebra H V U N e a.algebra))).bottom)
    (U.hMap (verticalPasteLeftIdSquare H V _ hX).bottom)
    (Hid H (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt)
    (Hid H (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt)
    (P.obj_eq (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt)
    (P.obj_eq (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt)
    (P.obj_eq (P.inverse.inverse.obj (P.originalAlgebra H V U N e a.algebra)).tgt)
    hfirst hsecond
  exact hc.trans (heq_of_eq (Category.id_comp _)) |>.trans
    (congr_arg_heq (fun Z : C => Hid H Z) (P.originalTargetEquality H V U N e a))

/-- The original full-algebra left-unit comparison. -/
noncomputable def originalLeftUnitHom {X Y : C} (a : Prop4.VerticalAlgebra N X Y) :
    P.originalComposite H V U N e (P.normalizedIdentity H V U N e X) a.algebra ⟶
      P.originalAlgebra H V U N e a.algebra :=
  (P.originalCompositeIso H V U N e (P.normalizedIdentity H V U N e X) a.algebra).inv ≫
    (Monad.comparison P.adj).map (P.originalLeftUnitSquare H V U N e a) ≫
    (eqToIso (P.inverse.comparison_inverse_obj P.adj
      (P.originalAlgebra H V U N e a.algebra))).hom

/-- The normalized vertical algebra obtained by transporting its original representative back. -/
noncomputable def normalizedRoundTripVertical {X Y : C} (a : Prop4.VerticalAlgebra N X Y) :
    Prop4.VerticalAlgebra N X Y where
  hom := a.hom
  algebra := {
    str := (transportAlgebra e (P.originalAlgebra H V U N e a.algebra)).a
    unit := (transportAlgebra e (P.originalAlgebra H V U N e a.algebra)).unit
    assoc := (transportAlgebra e (P.originalAlgebra H V U N e a.algebra)).assoc }

/-- The normalized original round trip is the input complete indexed algebra. -/
theorem normalizedRoundTripVertical_eq {X Y : C} (a : Prop4.VerticalAlgebra N X Y) :
    P.normalizedRoundTripVertical H V U N e a = a := by
  apply Prop4.VerticalAlgebra.ext (f := P.normalizedRoundTripVertical H V U N e a) (g := a) rfl
  apply heq_of_eq
  apply Prop4.AlgebraOn.ext
  change (transportAlgebra e (untransportAlgebra e a.algebra.toMonadAlgebra)).a =
    a.algebra.str
  exact eq_of_heq (congr_arg_heq (fun z : N.toMonad.Algebra => z.a)
    (transport_untransport e a.algebra.toMonadAlgebra))

/-- The normalized left-unit comparison with its target round trip made explicit. -/
noncomputable def normalizedLeftUnitHom {X Y : C} (a : Prop4.VerticalAlgebra N X Y) :
    transportAlgebra e
      (P.originalComposite H V U N e (P.normalizedIdentity H V U N e X) a.algebra) ⟶
      transportAlgebra e (P.originalAlgebra H V U N e a.algebra) :=
  transportHom e (P.originalLeftUnitHom H V U N e a)

/-- The normalized left-unit comparison has identity left component. -/
theorem normalizedLeftUnitHom_f_left {X Y : C} (a : Prop4.VerticalAlgebra N X Y) :
    (P.normalizedLeftUnitHom H V U N e a).f.left = Hid H X := by
  let _ : Category.{v} C := H
  change ((P.originalCompositeIso H V U N e
    (P.normalizedIdentity H V U N e X) a.algebra).inv.f ≫
    (totalArrowFunctor (D := D) H V U).map (P.originalLeftUnitSquare H V U N e a) ≫
      (eqToIso (P.inverse.comparison_inverse_obj P.adj
        (P.originalAlgebra H V U N e a.algebra))).hom.f).left = Hid H X
  have hproj : ((P.originalCompositeIso H V U N e
      (P.normalizedIdentity H V U N e X) a.algebra).inv.f ≫
      (totalArrowFunctor (D := D) H V U).map (P.originalLeftUnitSquare H V U N e a) ≫
        (eqToIso (P.inverse.comparison_inverse_obj P.adj
          (P.originalAlgebra H V U N e a.algebra))).hom.f).left =
      (P.originalCompositeIso H V U N e
        (P.normalizedIdentity H V U N e X) a.algebra).inv.f.left ≫
        U.hMap (P.originalLeftUnitSquare H V U N e a).top ≫
        (eqToIso (P.inverse.comparison_inverse_obj P.adj
          (P.originalAlgebra H V U N e a.algebra))).hom.f.left := rfl
  erw [hproj, originalCompositeIso_inv_left]
  have hca : (eqToIso (P.inverse.comparison_inverse_obj P.adj
      (P.originalAlgebra H V U N e a.algebra))).hom.f.left =
      Hcast H (congrArg Arrow.left (P.inverseCarrier H V U
        (P.originalAlgebra H V U N e a.algebra))) := by
    change (P.adj.toMonad.forget.map (eqToHom _)).left = _
    rw [eqToHom_map, Arrow.eqToHom_left]
    dsimp only [Hcast]
    congr 1
  rw [hca]
  symm
  apply (conj_eqToHom_iff_heq (Hid H X)
    (U.hMap (P.originalLeftUnitSquare H V U N e a).top)
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalAlgebra H V U N e (P.normalizedIdentity H V U N e X)))).symm
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalAlgebra H V U N e a.algebra))).symm).2
  exact (P.originalLeftUnitSquare_top_hMap_heq H V U N e a).symm

/-- The normalized left-unit comparison has identity right component. -/
theorem normalizedLeftUnitHom_f_right {X Y : C} (a : Prop4.VerticalAlgebra N X Y) :
    (P.normalizedLeftUnitHom H V U N e a).f.right = Hid H Y := by
  let _ : Category.{v} C := H
  change ((P.originalCompositeIso H V U N e
    (P.normalizedIdentity H V U N e X) a.algebra).inv.f ≫
    (totalArrowFunctor (D := D) H V U).map (P.originalLeftUnitSquare H V U N e a) ≫
      (eqToIso (P.inverse.comparison_inverse_obj P.adj
        (P.originalAlgebra H V U N e a.algebra))).hom.f).right = Hid H Y
  have hproj : ((P.originalCompositeIso H V U N e
      (P.normalizedIdentity H V U N e X) a.algebra).inv.f ≫
      (totalArrowFunctor (D := D) H V U).map (P.originalLeftUnitSquare H V U N e a) ≫
        (eqToIso (P.inverse.comparison_inverse_obj P.adj
          (P.originalAlgebra H V U N e a.algebra))).hom.f).right =
      (P.originalCompositeIso H V U N e
        (P.normalizedIdentity H V U N e X) a.algebra).inv.f.right ≫
        U.hMap (P.originalLeftUnitSquare H V U N e a).bottom ≫
        (eqToIso (P.inverse.comparison_inverse_obj P.adj
          (P.originalAlgebra H V U N e a.algebra))).hom.f.right := rfl
  erw [hproj, originalCompositeIso_inv_right]
  have hca : (eqToIso (P.inverse.comparison_inverse_obj P.adj
      (P.originalAlgebra H V U N e a.algebra))).hom.f.right =
      Hcast H (congrArg Arrow.right (P.inverseCarrier H V U
        (P.originalAlgebra H V U N e a.algebra))) := by
    change (P.adj.toMonad.forget.map (eqToHom _)).right = _
    rw [eqToHom_map, Arrow.eqToHom_right]
    dsimp only [Hcast]
    congr 1
  rw [hca]
  symm
  apply (conj_eqToHom_iff_heq (Hid H Y)
    (U.hMap (P.originalLeftUnitSquare H V U N e a).bottom)
    (congrArg Arrow.right (P.inverseCarrier H V U
      (P.originalAlgebra H V U N e a.algebra))).symm
    (congrArg Arrow.right (P.inverseCarrier H V U
      (P.originalAlgebra H V U N e a.algebra))).symm).2
  exact (P.originalLeftUnitSquare_bottom_hMap_heq H V U N e a).symm

/-- The normalized identity-boundary cell proving exact left unitality. -/
noncomputable def normalizedLeftUnitCell {X Y : C} (a : Prop4.VerticalAlgebra N X Y) :
    Prop4.Cell (Hid H X) (Hid H Y)
      (P.normalizedVerticalComposite H V U N e
        (P.normalizedVerticalIdentity H V U N e X) a)
      (P.normalizedRoundTripVertical H V U N e a) where
  square := (P.normalizedLeftUnitHom H V U N e a).f
  left := P.normalizedLeftUnitHom_f_left H V U N e a
  right := P.normalizedLeftUnitHom_f_right H V U N e a
  comm := (P.normalizedLeftUnitHom H V U N e a).h

end Presentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition
