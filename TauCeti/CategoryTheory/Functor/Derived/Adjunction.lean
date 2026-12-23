/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction

/-!
# Compatibility of derived adjunctions

A compatible derived adjunction packages an adjunction between candidate derived functors with
its two compatibility equations on localized objects. The canonical constructor uses the unit
and counit supplied by the derived-functor universal properties. Its hypotheses ask for left and
right derived pairs and for the two composite pairs required for the triangle identities.
-/

public section

open CategoryTheory

namespace CategoryTheory.Adjunction

universe v₁ v₂ w₁ w₂ u₁ u₂ t₁ t₂

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {D₁ : Type t₁} [Category.{w₁} D₁] {D₂ : Type t₂} [Category.{w₂} D₂]
  {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} (adj : F ⊣ G)
  {LC : C₁ ⥤ D₁} {LD : C₂ ⥤ D₂} {LF : D₁ ⥤ D₂} {RG : D₂ ⥤ D₁}
  (α : LC ⋙ LF ⟶ F ⋙ LD) (β : G ⋙ LC ⟶ LD ⋙ RG)

/-- An adjunction between candidate derived functors, together with the exact compatibility of
its unit and counit with the original adjunction on localized objects. -/
structure CompatibleDerivedAdjunction where
  /-- The underlying adjunction between the candidate derived functors. -/
  toAdjunction : LF ⊣ RG
  /-- The derived unit is compatible with the original unit and the derived-pair transformations. -/
  unit_fac_app (X : C₁) : toAdjunction.unit.app (LC.obj X) ≫ RG.map (α.app X) =
    LC.map (adj.unit.app X) ≫ β.app (F.obj X)
  /-- The derived counit is compatible with the original counit and the derived-pair
  transformations. -/
  counit_fac_app (Y : C₂) : LF.map (β.app Y) ≫ toAdjunction.counit.app (LD.obj Y) =
    α.app (G.obj Y) ≫ LD.map (adj.counit.app Y)

variable (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
  [LC.IsLocalization W₁] [LD.IsLocalization W₂]

/-- The canonical compatible adjunction between an absolute left derived functor and an absolute
right derived functor. Only the two composite derived-pair instances are needed beyond the given
left and right derived pairs. -/
@[expose]
noncomputable def compatibleDerivedAdjunction [LF.IsLeftDerivedFunctor α W₁]
    [RG.IsRightDerivedFunctor β W₂]
    [(LF ⋙ RG).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α RG) W₁]
    [(RG ⋙ LF).IsRightDerivedFunctor
      (Functor.whiskerRight β LF ≫ (Functor.associator _ _ _).hom) W₂] :
    CompatibleDerivedAdjunction adj α β where
  toAdjunction := adj.derived' W₁ W₂ α β (adj.derivedη W₁ α β) (adj.derivedε W₂ α β)
    (adj.derivedη_fac_app W₁ α β) (adj.derivedε_fac_app W₂ α β)
  unit_fac_app := adj.derivedη_fac_app W₁ α β
  counit_fac_app := adj.derivedε_fac_app W₂ α β

end CategoryTheory.Adjunction
