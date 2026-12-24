/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Square
public import Mathlib.CategoryTheory.Square
public import TauCeti.CategoryTheory.Localization.HomotopyColimitsOpposite

import all TauCeti.CategoryTheory.Localization.HomotopyColimits

/-!
# Homotopy cocartesian and cartesian squares

A commutative square is homotopy cocartesian when its cocone, whose vertex is the terminal
corner, exhibits that corner as a homotopy colimit of the span formed by the other three
corners. This is the direct definition from ModelCategories §3.2.2 (Cisinski, Definition
2.3.22); no pushout is assumed to exist.

Homotopy cartesian squares use the actual left-opposite cone. The main duality theorem
identifies this condition with homotopy-cocartesianness of the opposite square.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The opposite commutative square, with its initial and terminal corners exchanged. -/
def op (S : CommutativeSquare C) : CommutativeSquare Cᵒᵖ :=
  Square.toArrowArrowFunctor'.obj (Square.fromArrowArrowFunctor'.obj S).op

/-- Unopposite a commutative square in the opposite category. -/
def unop (S : CommutativeSquare Cᵒᵖ) : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj (Square.fromArrowArrowFunctor'.obj S).unop

@[simp]
lemma unop_op (S : CommutativeSquare C) : unop (op S) = S := by
  cases S
  rfl

@[simp]
lemma op_unop (S : CommutativeSquare Cᵒᵖ) : op (unop S) = S := by
  cases S
  rfl

/-- The span formed by the three nonterminal corners of a commutative square. -/
def span (S : CommutativeSquare C) : WalkingSpan ⥤ C :=
  Limits.span S.hom.left S.left.hom

/-- The cocone on the nonterminal span whose vertex is the square's terminal corner. -/
def cocone (S : CommutativeSquare C) : Cocone (span S) :=
  PushoutCocone.mk S.right.hom S.hom.right S.hom.w

@[simp]
lemma span_obj_zero (S : CommutativeSquare C) :
    (span S).obj WalkingSpan.zero = S.left.left := rfl

@[simp]
lemma span_obj_left (S : CommutativeSquare C) :
    (span S).obj WalkingSpan.left = S.right.left := rfl

@[simp]
lemma span_obj_right (S : CommutativeSquare C) :
    (span S).obj WalkingSpan.right = S.left.right := rfl

@[simp]
lemma cocone_pt (S : CommutativeSquare C) : (cocone S).pt = S.right.right := rfl

/-- The actual cone of a square, given by the left opposite of its opposite cocone. -/
def spanCone (S : CommutativeSquare C) : Cone (span (op S)).leftOp :=
  coneLeftOpOfCocone (cocone (op S))

lemma spanCone_π_app (S : CommutativeSquare C) (j : WalkingSpanᵒᵖ) :
    (spanCone S).π.app j = ((cocone (op S)).ι.app j.unop).unop := rfl

/-- A square is homotopy cocartesian when its terminal corner is the homotopy colimit of the
span formed by its other three corners. -/
def IsHomotopyCocartesian (W : MorphismProperty C)
    (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory WalkingSpan)]
    (S : CommutativeSquare C) : Prop :=
  IsHomotopyColimitCocone W L LJ (cocone S)

/-- A square is homotopy cartesian when its actual left-opposite cone is a homotopy limit. -/
def IsHomotopyCartesian (W : MorphismProperty C)
    (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory WalkingSpanᵒᵖ)]
    (S : CommutativeSquare C) : Prop :=
  IsHomotopyLimitCone W L LJ (spanCone S)

variable (W : MorphismProperty Cᵒᵖ)
  (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ) [LJ.IsLocalization (W.functorCategory WalkingSpan)]

/-- Homotopy-cocartesianness of a square is homotopy-cartesianness of its unopposite. -/
theorem isHomotopyCocartesian_unop_iff (L : Cᵒᵖ ⥤ D) [L.IsLocalization W]
    (S : CommutativeSquare Cᵒᵖ) :
    IsHomotopyCocartesian W L LJ S ↔
      IsHomotopyCartesian W.unop L.rightOp (diagramLocalizationLeftOp W LJ) (unop S) := by
  unfold IsHomotopyCocartesian IsHomotopyCartesian spanCone
  rw [op_unop]
  exact isHomotopyColimitCocone_leftOp_iff W LJ L (cocone S)

/-- Homotopy-cartesianness of a square is homotopy-cocartesianness of its opposite. -/
theorem isHomotopyCartesian_op_iff (L : Cᵒᵖ ⥤ D) [L.IsLocalization W]
    (S : CommutativeSquare C) :
    IsHomotopyCartesian W.unop L.rightOp (diagramLocalizationLeftOp W LJ) S ↔
      IsHomotopyCocartesian W L LJ (op S) := by
  simpa only [unop_op] using (isHomotopyCocartesian_unop_iff W LJ L (op S)).symm

/-- The square with the same object at all four corners and identities on all four sides. -/
def id (X : C) : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj
    { X₁ := X, X₂ := X, X₃ := X, X₄ := X
      f₁₂ := 𝟙 _, f₁₃ := 𝟙 _, f₂₄ := 𝟙 _, f₃₄ := 𝟙 _
      fac := by simp }

@[simp]
lemma op_id (X : C) : op (id X) = id (Opposite.op X) := rfl

namespace IsHomotopyCocartesian

variable {W : MorphismProperty C} {L : C ⥤ D} [L.IsLocalization W]
  {LJ : (WalkingSpan ⥤ C) ⥤ DJ} [LJ.IsLocalization (W.functorCategory WalkingSpan)]
  {S : CommutativeSquare C}

/-- Construct a homotopy-cocartesian square from the localized Hom bijections. -/
lemma of_bijective
    (h : ∀ Y : D, Function.Bijective (homotopyColimitMap W L LJ (cocone S) (Y := Y))) :
    IsHomotopyCocartesian W L LJ S := h

/-- Eliminate a homotopy-cocartesian square into its localized Hom bijections. -/
lemma bijective (h : IsHomotopyCocartesian W L LJ S) (Y : D) :
    Function.Bijective (homotopyColimitMap W L LJ (cocone S) (Y := Y)) := h Y

/-- The map induced by the homotopy-colimit universal property of a square. -/
noncomputable def desc (h : IsHomotopyCocartesian W L LJ S) {Y : D}
    (τ : LJ.obj (span S) ⟶ (homotopyConst W L LJ).obj Y) : L.obj (cocone S).pt ⟶ Y :=
  IsHomotopyColimitCocone.desc W L LJ h τ

/-- The induced map has the prescribed image in the localized span category. -/
lemma desc_spec (h : IsHomotopyCocartesian W L LJ S) {Y : D}
    (τ : LJ.obj (span S) ⟶ (homotopyConst W L LJ).obj Y) :
    homotopyColimitMap W L LJ (cocone S) (desc h τ) = τ :=
  IsHomotopyColimitCocone.desc_spec W L LJ h τ

end IsHomotopyCocartesian

namespace IsHomotopyCartesian

variable {W : MorphismProperty C} {L : C ⥤ D} [L.IsLocalization W]
  {LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ}
  [LJ.IsLocalization (W.functorCategory WalkingSpanᵒᵖ)] {S : CommutativeSquare C}

/-- Construct a homotopy-cartesian square from the localized Hom bijections. -/
lemma of_bijective
    (h : ∀ Y : D, Function.Bijective (homotopyLimitMap W L LJ (spanCone S) (Y := Y))) :
    IsHomotopyCartesian W L LJ S := h

/-- Eliminate a homotopy-cartesian square into its localized Hom bijections. -/
lemma bijective (h : IsHomotopyCartesian W L LJ S) (Y : D) :
    Function.Bijective (homotopyLimitMap W L LJ (spanCone S) (Y := Y)) := h Y

/-- The map induced by the homotopy-limit universal property of a square. -/
noncomputable def lift (h : IsHomotopyCartesian W L LJ S) {Y : D}
    (τ : (homotopyConst W L LJ).obj Y ⟶ LJ.obj (span (op S)).leftOp) :
    Y ⟶ L.obj (spanCone S).pt :=
  IsHomotopyLimitCone.lift W L LJ h τ

/-- The induced map has the prescribed image in the localized cone-diagram category. -/
lemma lift_spec (h : IsHomotopyCartesian W L LJ S) {Y : D}
    (τ : (homotopyConst W L LJ).obj Y ⟶ LJ.obj (span (op S)).leftOp) :
    homotopyLimitMap W L LJ (spanCone S) (lift h τ) = τ :=
  IsHomotopyLimitCone.lift_spec W L LJ h τ

end IsHomotopyCartesian

end HomotopicalAlgebra.Projective.CommutativeSquare
