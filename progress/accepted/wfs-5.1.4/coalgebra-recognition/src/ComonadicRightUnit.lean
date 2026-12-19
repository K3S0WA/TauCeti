/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicLeftUnit

/-!
# The right unit for normalized strict-recognition composition

The reversed original identity comparison is pasted to the right of the input representative,
followed by the original right-unit cell. Both identity boundaries of the normalized comparison
are proved before forming the complete Prop4 identity cell.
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

/-- The original structured right-unit comparison. -/
noncomputable def originalRightUnitSquare {X Y : C} (a : FactorizationComonad.VerticalArrow K X Y) :
    Square D
      (P.precomposite H V U (P.originalCoalgebra H V U K e a.coalgebra)
        (P.originalCoalgebra H V U K e (P.normalizedIdentity H V U K e Y)) rfl)
      (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)) := by
  let hY := P.originalTargetEquality H V U K e a
  have hmid : (Square.id (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e a.coalgebra))).bottom ≍
      (P.originalNormalizedIdentitySquare H V U K e Y).top :=
    (congr_arg_heq (fun Z : C => Hid H Z) hY).trans
      (P.originalNormalizedIdentitySquare_top_heq_id H V U K e Y).symm
  exact Square.comp
    (verticalPasteCell H V _ hY
      (Square.id (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)))
      (P.originalNormalizedIdentitySquare H V U K e Y) hmid)
    (verticalPasteRightIdSquare H V _ hY)

/-- The original right-unit comparison has identity upper boundary up to transport. -/
theorem originalRightUnitSquare_top_hMap_heq {X Y : C}
    (a : FactorizationComonad.VerticalArrow K X Y) :
    U.hMap (P.originalRightUnitSquare H V U K e a).top ≍ Hid H X := by with_unfolding_all
  let _ : Category.{v} C := H
  let hY := P.originalTargetEquality H V U K e a
  have hmid : (Square.id (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e a.coalgebra))).bottom ≍
      (P.originalNormalizedIdentitySquare H V U K e Y).top :=
    (congr_arg_heq (fun Z : C => Hid H Z) hY).trans
      (P.originalNormalizedIdentitySquare_top_heq_id H V U K e Y).symm
  have hfirst : U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e a.coalgebra))).top ≍
      Hid H (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src := by
    apply P.hMap_self_heq
  have hsecond : U.hMap (verticalPasteRightIdSquare H V _ hY).top ≍
      Hid H (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src :=
    (P.hMap_self_heq H V U _).trans (verticalPasteRightIdSquare_top_heq H V _ hY)
  change U.hMap ((verticalPasteCell H V _ hY
    (Square.id (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)))
    (P.originalNormalizedIdentitySquare H V U K e Y) hmid).top ≫
      (verticalPasteRightIdSquare H V _ hY).top) ≍ Hid H X
  erw [verticalPasteCell_top, U.hMap_comp]
  have hc := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src)
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src)
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src)
    (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src
    (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src
    (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src
    (U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e a.coalgebra))).top)
    (U.hMap (verticalPasteRightIdSquare H V _ hY).top)
    (Hid H (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src)
    (Hid H (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src)
    (P.obj_eq (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src)
    (P.obj_eq (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src)
    (P.obj_eq (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src)
    hfirst hsecond
  exact hc.trans (heq_of_eq (Category.id_comp _)) |>.trans
    (congr_arg_heq (fun Z : C => Hid H Z) (P.originalSourceEquality H V U K e a).symm)

/-- The original right-unit comparison has identity lower boundary up to transport. -/
theorem originalRightUnitSquare_bottom_hMap_heq {X Y : C}
    (a : FactorizationComonad.VerticalArrow K X Y) :
    U.hMap (P.originalRightUnitSquare H V U K e a).bottom ≍ Hid H Y := by with_unfolding_all
  let _ : Category.{v} C := H
  let hY := P.originalTargetEquality H V U K e a
  have hmid : (Square.id (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e a.coalgebra))).bottom ≍
      (P.originalNormalizedIdentitySquare H V U K e Y).top :=
    (congr_arg_heq (fun Z : C => Hid H Z) hY).trans
      (P.originalNormalizedIdentitySquare_top_heq_id H V U K e Y).symm
  have hfirst : U.hMap (P.originalNormalizedIdentitySquare H V U K e Y).bottom ≍
      Hid H Y :=
    (P.hMap_self_heq H V U _).trans
      (P.originalNormalizedIdentitySquare_bottom_heq_id H V U K e Y)
  have hsecond : U.hMap (verticalPasteRightIdSquare H V _ hY).bottom ≍ Hid H Y :=
    (P.hMap_self_heq H V U _).trans (verticalPasteRightIdSquare_bottom_heq H V _ hY)
  change U.hMap ((verticalPasteCell H V _ hY
    (Square.id (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)))
    (P.originalNormalizedIdentitySquare H V U K e Y) hmid).bottom ≫
      (verticalPasteRightIdSquare H V _ hY).bottom) ≍ Hid H Y
  erw [verticalPasteCell_bottom, U.hMap_comp]
  have hc := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e (P.normalizedIdentity H V U K e Y))).tgt)
    (U.obj Y)
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt) Y Y Y
    (U.hMap (P.originalNormalizedIdentitySquare H V U K e Y).bottom)
    (U.hMap (verticalPasteRightIdSquare H V _ hY).bottom) (Hid H Y) (Hid H Y)
    (congrArg Arrow.right (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e (P.normalizedIdentity H V U K e Y))))
    (P.obj_eq Y)
    (congrArg Arrow.right (P.inverseCarrier H V U (P.originalCoalgebra H V U K e a.coalgebra)))
    hfirst hsecond
  exact hc.trans (heq_of_eq (Category.id_comp (Hid H Y)))

/-- The original full-coalgebra right-unit comparison. -/
noncomputable def originalRightUnitHom {X Y : C} (a : FactorizationComonad.VerticalArrow K X Y) :
    P.originalComposite H V U K e a.coalgebra (P.normalizedIdentity H V U K e Y) ⟶
      P.originalCoalgebra H V U K e a.coalgebra :=
  (P.originalCompositeIso H V U K e a.coalgebra (P.normalizedIdentity H V U K e Y)).inv ≫
    (Comonad.comparison P.adj).map (P.originalRightUnitSquare H V U K e a) ≫
    (eqToIso (P.inverse.comparison_inverse_obj P.adj
      (P.originalCoalgebra H V U K e a.coalgebra))).hom

/-- The normalized right-unit comparison. -/
noncomputable def normalizedRightUnitHom {X Y : C} (a : FactorizationComonad.VerticalArrow K X Y) :
    transportCoalgebra e (P.originalComposite H V U K e a.coalgebra
      (P.normalizedIdentity H V U K e Y)) ⟶
      transportCoalgebra e (P.originalCoalgebra H V U K e a.coalgebra) :=
  transportHom e (P.originalRightUnitHom H V U K e a)

/-- The normalized right-unit comparison has identity left component. -/
theorem normalizedRightUnitHom_f_left {X Y : C} (a : FactorizationComonad.VerticalArrow K X Y) :
    (P.normalizedRightUnitHom H V U K e a).f.left = Hid H X := by
  let _ : Category.{v} C := H
  change ((P.originalCompositeIso H V U K e a.coalgebra
    (P.normalizedIdentity H V U K e Y)).inv.f ≫
    (totalArrowFunctor (D := D) H V U).map (P.originalRightUnitSquare H V U K e a) ≫
      (eqToIso (P.inverse.comparison_inverse_obj P.adj
        (P.originalCoalgebra H V U K e a.coalgebra))).hom.f).left = Hid H X
  have hproj : ((P.originalCompositeIso H V U K e a.coalgebra
      (P.normalizedIdentity H V U K e Y)).inv.f ≫
      (totalArrowFunctor (D := D) H V U).map (P.originalRightUnitSquare H V U K e a) ≫
        (eqToIso (P.inverse.comparison_inverse_obj P.adj
          (P.originalCoalgebra H V U K e a.coalgebra))).hom.f).left =
      (P.originalCompositeIso H V U K e a.coalgebra
        (P.normalizedIdentity H V U K e Y)).inv.f.left ≫
        U.hMap (P.originalRightUnitSquare H V U K e a).top ≫
        (eqToIso (P.inverse.comparison_inverse_obj P.adj
          (P.originalCoalgebra H V U K e a.coalgebra))).hom.f.left := rfl
  erw [hproj, originalCompositeIso_inv_left]
  have hca : (eqToIso (P.inverse.comparison_inverse_obj P.adj
      (P.originalCoalgebra H V U K e a.coalgebra))).hom.f.left =
      Hcast H (congrArg Arrow.left (P.inverseCarrier H V U
        (P.originalCoalgebra H V U K e a.coalgebra))) := by
    change (P.adj.toComonad.forget.map (eqToHom _)).left = _
    rw [eqToHom_map, Arrow.eqToHom_left]
    dsimp only [Hcast]
    congr 1
  rw [hca]
  symm
  apply (conj_eqToHom_iff_heq (Hid H X)
    (U.hMap (P.originalRightUnitSquare H V U K e a).top)
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e a.coalgebra))).symm
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e a.coalgebra))).symm).2
  exact (P.originalRightUnitSquare_top_hMap_heq H V U K e a).symm

/-- The normalized right-unit comparison has identity right component. -/
theorem normalizedRightUnitHom_f_right {X Y : C} (a : FactorizationComonad.VerticalArrow K X Y) :
    (P.normalizedRightUnitHom H V U K e a).f.right = Hid H Y := by
  let _ : Category.{v} C := H
  change ((P.originalCompositeIso H V U K e a.coalgebra
    (P.normalizedIdentity H V U K e Y)).inv.f ≫
    (totalArrowFunctor (D := D) H V U).map (P.originalRightUnitSquare H V U K e a) ≫
      (eqToIso (P.inverse.comparison_inverse_obj P.adj
        (P.originalCoalgebra H V U K e a.coalgebra))).hom.f).right = Hid H Y
  have hproj : ((P.originalCompositeIso H V U K e a.coalgebra
      (P.normalizedIdentity H V U K e Y)).inv.f ≫
      (totalArrowFunctor (D := D) H V U).map (P.originalRightUnitSquare H V U K e a) ≫
        (eqToIso (P.inverse.comparison_inverse_obj P.adj
          (P.originalCoalgebra H V U K e a.coalgebra))).hom.f).right =
      (P.originalCompositeIso H V U K e a.coalgebra
        (P.normalizedIdentity H V U K e Y)).inv.f.right ≫
        U.hMap (P.originalRightUnitSquare H V U K e a).bottom ≫
        (eqToIso (P.inverse.comparison_inverse_obj P.adj
          (P.originalCoalgebra H V U K e a.coalgebra))).hom.f.right := rfl
  erw [hproj, originalCompositeIso_inv_right]
  have hca : (eqToIso (P.inverse.comparison_inverse_obj P.adj
      (P.originalCoalgebra H V U K e a.coalgebra))).hom.f.right =
      Hcast H (congrArg Arrow.right (P.inverseCarrier H V U
        (P.originalCoalgebra H V U K e a.coalgebra))) := by
    change (P.adj.toComonad.forget.map (eqToHom _)).right = _
    rw [eqToHom_map, Arrow.eqToHom_right]
    dsimp only [Hcast]
    congr 1
  rw [hca]
  symm
  apply (conj_eqToHom_iff_heq (Hid H Y)
    (U.hMap (P.originalRightUnitSquare H V U K e a).bottom)
    (congrArg Arrow.right (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e (P.normalizedIdentity H V U K e Y)))).symm
    (congrArg Arrow.right (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e a.coalgebra))).symm).2
  exact (P.originalRightUnitSquare_bottom_hMap_heq H V U K e a).symm

/-- The identity-boundary comparison proves exact right unitality. -/
theorem normalizedRightUnit {X Y : C} (a : FactorizationComonad.VerticalArrow K X Y) :
    P.normalizedVerticalComposite H V U K e a
      (P.normalizedVerticalIdentity H V U K e Y) =
    P.normalizedRoundTripVertical H V U K e a := by
  apply verticalArrow_eq_of_identityCell H _ _ { h := (P.normalizedRightUnitHom H V U K e a).h }
  · exact P.normalizedRightUnitHom_f_left H V U K e a
  · exact P.normalizedRightUnitHom_f_right H V U K e a

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
