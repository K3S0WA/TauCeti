/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopySquare

/-!
# Consumers of homotopy cocartesian and cartesian squares

This ordinary-import consumer checks the public universal-property and duality interfaces for
ModelCategories §3.2.2. The identity-square witnesses are used to construct actual localized maps
and to prove their specification equations. No pushout, pullback, colimit or limit is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization
open CategoryTheory.MorphismProperty

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.HomotopySquareConsumer

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The map out of an identity square induced by an arbitrary localization at isomorphisms. -/
def identityDesc (L : C ⥤ D) [L.IsLocalization (isomorphisms C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((isomorphisms C).functorCategory WalkingSpan)]
    (X : C) {Y : D} (τ : LJ.obj (squareSpan (squareIdentity X)) ⟶
      (homotopyConst (isomorphisms C) L LJ).obj Y) : L.obj X ⟶ Y :=
  IsHomotopyCocartesian.desc (isomorphisms C) L LJ
    (squareIdentity_isHomotopyCocartesian L LJ X) τ

/-- The identity-square induced map has the required localized span-cocone image. -/
lemma identityDesc_spec (L : C ⥤ D) [L.IsLocalization (isomorphisms C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((isomorphisms C).functorCategory WalkingSpan)]
    (X : C) {Y : D} (τ : LJ.obj (squareSpan (squareIdentity X)) ⟶
      (homotopyConst (isomorphisms C) L LJ).obj Y) :
    homotopyColimitMap (isomorphisms C) L LJ (squareCocone (squareIdentity X))
      (identityDesc L LJ X τ) = τ :=
  IsHomotopyCocartesian.desc_spec (isomorphisms C) L LJ
    (squareIdentity_isHomotopyCocartesian L LJ X) τ

/-- The map into an identity square induced by the dual property at isomorphisms. -/
def identityLift (L : C ⥤ D) [L.IsLocalization (isomorphisms C)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization (((isomorphisms C).op).functorCategory WalkingSpan)]
    (X : C) {Y : D} (τ : LJ.obj (squareSpan (squareOp (squareIdentity X))) ⟶
      (homotopyConst (isomorphisms C).op L.op LJ).obj (Opposite.op Y)) : Y ⟶ L.obj X :=
  IsHomotopyCartesian.lift (isomorphisms C) L LJ
    (squareIdentity_isHomotopyCartesian L LJ X) τ

/-- The opposite identity-square induced lift has the required localized cocone image. -/
lemma identityLift_spec (L : C ⥤ D) [L.IsLocalization (isomorphisms C)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization (((isomorphisms C).op).functorCategory WalkingSpan)]
    (X : C) {Y : D} (τ : LJ.obj (squareSpan (squareOp (squareIdentity X))) ⟶
      (homotopyConst (isomorphisms C).op L.op LJ).obj (Opposite.op Y)) :
    homotopyColimitMap (isomorphisms C).op L.op LJ
      (squareCocone (squareOp (squareIdentity X))) (identityLift L LJ X τ).op = τ :=
  IsHomotopyCartesian.lift_spec (isomorphisms C) L LJ
    (squareIdentity_isHomotopyCartesian L LJ X) τ

/-- Use the opposite introduction rule for a homotopy-cartesian square. -/
theorem cartesianOfCocartesianOp (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ) [LJ.IsLocalization ((W.op).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (h : IsHomotopyCocartesian W.op L.op LJ (squareOp S)) :
    IsHomotopyCartesian W L LJ S :=
  (isHomotopyCartesian_iff_op W L LJ S).2 h

/-- Use the unop elimination rule for a homotopy-cartesian square. -/
theorem cocartesianOfCartesianUnop (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ) [LJ.IsLocalization ((W.op).functorCategory WalkingSpan)]
    {S : CommutativeSquare Cᵒᵖ} (h : IsHomotopyCartesian W L LJ (squareUnop S)) :
    IsHomotopyCocartesian W.op L.op LJ S :=
  (isHomotopyCartesian_unop_iff W L LJ S).1 h

end HomotopicalAlgebra.Projective.HomotopySquareConsumer
