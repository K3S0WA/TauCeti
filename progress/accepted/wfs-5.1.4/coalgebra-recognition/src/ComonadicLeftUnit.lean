/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicIdentityCell

/-!
# The left unit for normalized strict-recognition composition

The chosen identity coalgebra is compared to the original vertical identity, pasted with the strict
inverse of the input, and mapped through the original left-unit cell. The resulting normalized
identity-boundary cell proves equality of complete indexed full coalgebras.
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

@[simp] theorem originalIdentityIso_hom_left (X : C) :
    (P.originalIdentityIso H V U X).hom.f.left = Hcast H (P.obj_eq X) := rfl

@[simp] theorem originalIdentityIso_hom_right (X : C) :
    (P.originalIdentityIso H V U X).hom.f.right = Hcast H (P.obj_eq X) := rfl

@[simp] theorem originalIdentityIso_inv_left (X : C) :
    (P.originalIdentityIso H V U X).inv.f.left = Hcast H (P.obj_eq X).symm := rfl

@[simp] theorem originalIdentityIso_inv_right (X : C) :
    (P.originalIdentityIso H V U X).inv.f.right = Hcast H (P.obj_eq X).symm := rfl

/-- A normalized coalgebra's strict-inverse source, identified with its displayed source object. -/
theorem originalSourceEquality {X Y : C}
    (a : FactorizationComonad.VerticalArrow K X Y) :
    X = (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src :=
  ((P.obj_eq (P.inverse.inverse.obj
    (P.originalCoalgebra H V U K e a.coalgebra)).src).symm.trans (congrArg Arrow.left
    (P.inverseCarrier H V U (P.originalCoalgebra H V U K e a.coalgebra)))).symm

/-- A normalized coalgebra's strict-inverse target, identified with its displayed target object. -/
theorem originalTargetEquality {X Y : C}
    (a : FactorizationComonad.VerticalArrow K X Y) :
    (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt = Y :=
  (P.obj_eq (P.inverse.inverse.obj
    (P.originalCoalgebra H V U K e a.coalgebra)).tgt).symm.trans (congrArg Arrow.right
    (P.inverseCarrier H V U (P.originalCoalgebra H V U K e a.coalgebra)))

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
      (P.originalCoalgebra H V U K e (P.normalizedIdentity H V U K e X))) (VerticalArrow.id X) :=
  reindexSquareLeft H V
    (congrArg (fun a : P.adj.toComonad.Coalgebra => P.inverse.inverse.obj a)
      (P.originalCoalgebra_normalizedIdentity H V U K e X).symm)
    (P.originalIdentitySquare H V U X)

/-- The reindexed normalized identity comparison has identity upper boundary. -/
theorem originalNormalizedIdentitySquare_top_heq_id (X : C) :
    (P.originalNormalizedIdentitySquare H V U K e X).top ≍ Hid H X := by
  exact (reindexSquareLeft_top_heq H V _ _).trans
    (P.originalIdentitySquare_top_heq_id H V U X)

/-- The reindexed normalized identity comparison has identity lower boundary. -/
theorem originalNormalizedIdentitySquare_bottom_heq_id (X : C) :
    (P.originalNormalizedIdentitySquare H V U K e X).bottom ≍ Hid H X := by
  exact (reindexSquareLeft_bottom_heq H V _ _).trans
    (P.originalIdentitySquare_bottom_heq_id H V U X)

/-- The original structured cell from the exact left-unit composite to the input representative. -/
noncomputable def originalLeftUnitSquare {X Y : C} (a : FactorizationComonad.VerticalArrow K X Y) :
    Square D
      (P.precomposite H V U (P.originalCoalgebra H V U K e (P.normalizedIdentity H V U K e X))
        (P.originalCoalgebra H V U K e a.coalgebra) rfl)
      (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)) := by
  let hX := P.originalSourceEquality H V U K e a
  have hmid : (P.originalNormalizedIdentitySquare H V U K e X).bottom ≍
      (Square.id (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra))).top :=
    (P.originalNormalizedIdentitySquare_bottom_heq_id H V U K e X).trans
      (congr_arg_heq (fun Z : C => Hid H Z) hX)
  exact Square.comp
    (verticalPasteCell H V _ hX (P.originalNormalizedIdentitySquare H V U K e X)
      (Square.id (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra))) hmid)
    (verticalPasteLeftIdSquare H V _ hX)

/-- The underlying top of the original left-unit comparison is the identity up to transport. -/
theorem originalLeftUnitSquare_top_hMap_heq {X Y : C}
    (a : FactorizationComonad.VerticalArrow K X Y) :
    U.hMap (P.originalLeftUnitSquare H V U K e a).top ≍ Hid H X := by with_unfolding_all
  let _ : Category.{v} C := H
  let hX := P.originalSourceEquality H V U K e a
  have hmid : (P.originalNormalizedIdentitySquare H V U K e X).bottom ≍
      (Square.id (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra))).top :=
    (P.originalNormalizedIdentitySquare_bottom_heq_id H V U K e X).trans
      (congr_arg_heq (fun Z : C => Hid H Z) hX)
  have hfirst : U.hMap (P.originalNormalizedIdentitySquare H V U K e X).top ≍ Hid H X :=
    (P.hMap_self_heq H V U _).trans (P.originalNormalizedIdentitySquare_top_heq_id H V U K e X)
  have hsecond : U.hMap (verticalPasteLeftIdSquare H V
      (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)) hX).top ≍ Hid H X :=
    (P.hMap_self_heq H V U _).trans (verticalPasteLeftIdSquare_top_heq H V _ hX)
  change U.hMap ((verticalPasteCell H V _ hX (P.originalNormalizedIdentitySquare H V U K e X)
    (Square.id (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra))) hmid).top ≫
      (verticalPasteLeftIdSquare H V _ hX).top) ≍ Hid H X
  erw [verticalPasteCell_top, U.hMap_comp]
  have hc := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e (P.normalizedIdentity H V U K e X))).src)
    (U.obj X)
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).src) X X X
    (U.hMap (P.originalNormalizedIdentitySquare H V U K e X).top)
    (U.hMap (verticalPasteLeftIdSquare H V _ hX).top) (Hid H X) (Hid H X)
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e (P.normalizedIdentity H V U K e X))))
    (P.obj_eq X)
    (congrArg Arrow.left (P.inverseCarrier H V U (P.originalCoalgebra H V U K e a.coalgebra)))
    hfirst hsecond
  exact hc.trans (heq_of_eq (Category.id_comp (Hid H X)))

/-- The underlying bottom of the original left-unit comparison is the identity up to transport. -/
theorem originalLeftUnitSquare_bottom_hMap_heq {X Y : C}
    (a : FactorizationComonad.VerticalArrow K X Y) :
    U.hMap (P.originalLeftUnitSquare H V U K e a).bottom ≍ Hid H Y := by with_unfolding_all
  let _ : Category.{v} C := H
  let hX := P.originalSourceEquality H V U K e a
  have hmid : (P.originalNormalizedIdentitySquare H V U K e X).bottom ≍
      (Square.id (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra))).top :=
    (P.originalNormalizedIdentitySquare_bottom_heq_id H V U K e X).trans
      (congr_arg_heq (fun Z : C => Hid H Z) hX)
  have hfirst : U.hMap (Square.id
      (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra))).bottom ≍
      Hid H (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt := by
    apply P.hMap_self_heq
  have hsecond : U.hMap (verticalPasteLeftIdSquare H V _ hX).bottom ≍
      Hid H (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt :=
    (P.hMap_self_heq H V U _).trans (verticalPasteLeftIdSquare_bottom_heq H V _ hX)
  change U.hMap ((verticalPasteCell H V _ hX (P.originalNormalizedIdentitySquare H V U K e X)
    (Square.id (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra))) hmid).bottom ≫
      (verticalPasteLeftIdSquare H V _ hX).bottom) ≍ Hid H Y
  erw [verticalPasteCell_bottom, U.hMap_comp]
  have hc := @CategoryTheory.heq_comp C H
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt)
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt)
    (U.obj (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt)
    (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt
    (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt
    (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt
    (U.hMap (Square.id (P.inverse.inverse.obj
      (P.originalCoalgebra H V U K e a.coalgebra))).bottom)
    (U.hMap (verticalPasteLeftIdSquare H V _ hX).bottom)
    (Hid H (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt)
    (Hid H (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt)
    (P.obj_eq (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt)
    (P.obj_eq (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt)
    (P.obj_eq (P.inverse.inverse.obj (P.originalCoalgebra H V U K e a.coalgebra)).tgt)
    hfirst hsecond
  exact hc.trans (heq_of_eq (Category.id_comp _)) |>.trans
    (congr_arg_heq (fun Z : C => Hid H Z) (P.originalTargetEquality H V U K e a))

/-- The original full-coalgebra left-unit comparison. -/
noncomputable def originalLeftUnitHom {X Y : C} (a : FactorizationComonad.VerticalArrow K X Y) :
    P.originalComposite H V U K e (P.normalizedIdentity H V U K e X) a.coalgebra ⟶
      P.originalCoalgebra H V U K e a.coalgebra :=
  (P.originalCompositeIso H V U K e (P.normalizedIdentity H V U K e X) a.coalgebra).inv ≫
    (Comonad.comparison P.adj).map (P.originalLeftUnitSquare H V U K e a) ≫
    (eqToIso (P.inverse.comparison_inverse_obj P.adj
      (P.originalCoalgebra H V U K e a.coalgebra))).hom

/-- The normalized vertical coalgebra obtained by transporting its original representative back. -/
noncomputable def normalizedRoundTripVertical {X Y : C}
    (a : FactorizationComonad.VerticalArrow K X Y) :
    FactorizationComonad.VerticalArrow K X Y where
  hom := a.hom
  coalgebra := {
    str := (transportCoalgebra e (P.originalCoalgebra H V U K e a.coalgebra)).a
    counit := (transportCoalgebra e (P.originalCoalgebra H V U K e a.coalgebra)).counit
    coassoc := (transportCoalgebra e (P.originalCoalgebra H V U K e a.coalgebra)).coassoc }

/-- The normalized original round trip is the input complete indexed coalgebra. -/
theorem normalizedRoundTripVertical_eq {X Y : C}
    (a : FactorizationComonad.VerticalArrow K X Y) :
    P.normalizedRoundTripVertical H V U K e a = a := by
  apply verticalArrow_ext H (a := P.normalizedRoundTripVertical H V U K e a) (b := a) rfl
  apply heq_of_eq
  apply coalgebraOn_ext_str H
  exact transport_untransport_a e a.coalgebra.toCoalgebra

/-- The normalized left-unit comparison with its target round trip made explicit. -/
noncomputable def normalizedLeftUnitHom {X Y : C} (a : FactorizationComonad.VerticalArrow K X Y) :
    transportCoalgebra e
      (P.originalComposite H V U K e (P.normalizedIdentity H V U K e X) a.coalgebra) ⟶
      transportCoalgebra e (P.originalCoalgebra H V U K e a.coalgebra) :=
  transportHom e (P.originalLeftUnitHom H V U K e a)

/-- The normalized left-unit comparison has identity left component. -/
theorem normalizedLeftUnitHom_f_left {X Y : C} (a : FactorizationComonad.VerticalArrow K X Y) :
    (P.normalizedLeftUnitHom H V U K e a).f.left = Hid H X := by
  let _ : Category.{v} C := H
  change ((P.originalCompositeIso H V U K e
    (P.normalizedIdentity H V U K e X) a.coalgebra).inv.f ≫
    (totalArrowFunctor (D := D) H V U).map (P.originalLeftUnitSquare H V U K e a) ≫
      (eqToIso (P.inverse.comparison_inverse_obj P.adj
        (P.originalCoalgebra H V U K e a.coalgebra))).hom.f).left = Hid H X
  have hproj : ((P.originalCompositeIso H V U K e
      (P.normalizedIdentity H V U K e X) a.coalgebra).inv.f ≫
      (totalArrowFunctor (D := D) H V U).map (P.originalLeftUnitSquare H V U K e a) ≫
        (eqToIso (P.inverse.comparison_inverse_obj P.adj
          (P.originalCoalgebra H V U K e a.coalgebra))).hom.f).left =
      (P.originalCompositeIso H V U K e
        (P.normalizedIdentity H V U K e X) a.coalgebra).inv.f.left ≫
        U.hMap (P.originalLeftUnitSquare H V U K e a).top ≫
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
    (U.hMap (P.originalLeftUnitSquare H V U K e a).top)
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e (P.normalizedIdentity H V U K e X)))).symm
    (congrArg Arrow.left (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e a.coalgebra))).symm).2
  exact (P.originalLeftUnitSquare_top_hMap_heq H V U K e a).symm

/-- The normalized left-unit comparison has identity right component. -/
theorem normalizedLeftUnitHom_f_right {X Y : C} (a : FactorizationComonad.VerticalArrow K X Y) :
    (P.normalizedLeftUnitHom H V U K e a).f.right = Hid H Y := by
  let _ : Category.{v} C := H
  change ((P.originalCompositeIso H V U K e
    (P.normalizedIdentity H V U K e X) a.coalgebra).inv.f ≫
    (totalArrowFunctor (D := D) H V U).map (P.originalLeftUnitSquare H V U K e a) ≫
      (eqToIso (P.inverse.comparison_inverse_obj P.adj
        (P.originalCoalgebra H V U K e a.coalgebra))).hom.f).right = Hid H Y
  have hproj : ((P.originalCompositeIso H V U K e
      (P.normalizedIdentity H V U K e X) a.coalgebra).inv.f ≫
      (totalArrowFunctor (D := D) H V U).map (P.originalLeftUnitSquare H V U K e a) ≫
        (eqToIso (P.inverse.comparison_inverse_obj P.adj
          (P.originalCoalgebra H V U K e a.coalgebra))).hom.f).right =
      (P.originalCompositeIso H V U K e
        (P.normalizedIdentity H V U K e X) a.coalgebra).inv.f.right ≫
        U.hMap (P.originalLeftUnitSquare H V U K e a).bottom ≫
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
    (U.hMap (P.originalLeftUnitSquare H V U K e a).bottom)
    (congrArg Arrow.right (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e a.coalgebra))).symm
    (congrArg Arrow.right (P.inverseCarrier H V U
      (P.originalCoalgebra H V U K e a.coalgebra))).symm).2
  exact (P.originalLeftUnitSquare_bottom_hMap_heq H V U K e a).symm

/-- The identity-boundary comparison proves exact left unitality. -/
theorem normalizedLeftUnit {X Y : C} (a : FactorizationComonad.VerticalArrow K X Y) :
    P.normalizedVerticalComposite H V U K e
      (P.normalizedVerticalIdentity H V U K e X) a =
    P.normalizedRoundTripVertical H V U K e a := by
  apply verticalArrow_eq_of_identityCell H _ _ { h := (P.normalizedLeftUnitHom H V U K e a).h }
  · exact P.normalizedLeftUnitHom_f_left H V U K e a
  · exact P.normalizedLeftUnitHom_f_right H V U K e a

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
