/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.LeftProperPushout

/-!
# Consumers of left proper pushouts

The consumers include a chosen pushout of an arbitrary weak equivalence along an arbitrary
cofibration, the identity square on the initial object, the actual factorization maps, and the
arbitrary commutative-square API. The chosen-pushout consumer returns both the homotopy-
cocartesian conclusion and the parallel weak equivalence supplied by left properness.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The chosen actual pushout square of `x` along `l`. -/
noncomputable abbrev leftProperExplicitSquare [ModelCategory C]
    {X X' A : C} (x : X ⟶ X') (l : X ⟶ A) : Square C where
  X₁ := X
  X₂ := X'
  X₃ := A
  X₄ := pushout x l
  f₁₂ := x
  f₁₃ := l
  f₂₄ := pushout.inl x l
  f₃₄ := pushout.inr x l
  fac := (IsPushout.of_hasPushout x l).w

/-- The chosen square is an actual pushout with its defining maps. -/
lemma leftProperExplicitSquare_isPushout [ModelCategory C]
    {X X' A : C} (x : X ⟶ X') (l : X ⟶ A) :
    IsPushout (leftProperExplicitSquare x l).f₁₂ (leftProperExplicitSquare x l).f₁₃
      (leftProperExplicitSquare x l).f₂₄ (leftProperExplicitSquare x l).f₃₄ :=
  IsPushout.of_hasPushout x l

/-- A chosen pushout of a weak equivalence along a cofibration is homotopy cocartesian, and its
bottom map is a weak equivalence. -/
theorem leftProper_explicitPushout_consumer [ModelCategory C] [IsLeftProper C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {X X' A : C} (x : X ⟶ X') (l : X ⟶ A)
    [WeakEquivalence x] [Cofibration l] :
    WeakEquivalence (leftProperExplicitSquare x l).f₃₄ ∧
      IsHomotopyCocartesian (weakEquivalences C) L LJ
        (Square.toArrowArrowFunctor'.obj (leftProperExplicitSquare x l)) := by
  have hb : WeakEquivalence (leftProperExplicitSquare x l).f₃₄ :=
    IsLeftProper.weakEquivalence_of_isPushout (leftProperExplicitSquare_isPushout x l)
  exact ⟨hb, isHomotopyCocartesian_of_isPushout_of_isLeftProper L LJ
    (leftProperExplicitSquare_isPushout x l)⟩

/-- The identity square regarded as a bundled square. -/
abbrev leftProperIdSquare (X : C) : Square C where
  X₁ := X
  X₂ := X
  X₃ := X
  X₄ := X
  f₁₂ := 𝟙 X
  f₁₃ := 𝟙 X
  f₂₄ := 𝟙 X
  f₃₄ := 𝟙 X
  fac := by simp

/-- The identity square is an actual pushout. -/
lemma leftProperIdSquare_isPushout (X : C) :
    IsPushout (leftProperIdSquare X).f₁₂ (leftProperIdSquare X).f₁₃
      (leftProperIdSquare X).f₂₄ (leftProperIdSquare X).f₃₄ :=
  IsPushout.of_id_fst

/-- The initial identity square is an explicit left proper pushout witness. -/
theorem initial_leftProperPushout_consumer [ModelCategory C] [IsLeftProper C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (Square.toArrowArrowFunctor'.obj (leftProperIdSquare (⊥_ C))) :=
  isHomotopyCocartesian_of_isPushout_of_isLeftProper L LJ
    (leftProperIdSquare_isPushout (⊥_ C))

/-- The arbitrary commutative-square theorem is available through an ordinary import. -/
theorem leftProper_commutativeSquare_consumer [ModelCategory C] [IsLeftProper C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPushout S.left.hom S.hom.left S.hom.right S.right.hom)
    [Cofibration S.hom.left] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S :=
  isHomotopyCocartesian_of_isPushout_of_isLeftProper_commutative L LJ hS

/-- The factorization maps compose to the actual input maps, and the same input square is
homotopy cocartesian. -/
theorem leftProper_factorization_consumer [ModelCategory C] [IsLeftProper C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {sq : Square C} (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄)
    [Cofibration sq.f₁₃] :
    (leftProperFactorizationRectangle h).f₁₂ ≫
        (leftProperFactorizationRectangle h).f₂₃ = sq.f₁₂ ∧
      (leftProperFactorizationRectangle h).f₄₅ ≫
        (leftProperFactorizationRectangle h).f₅₆ = sq.f₃₄ ∧
      IsHomotopyCocartesian (weakEquivalences C) L LJ
        (Square.toArrowArrowFunctor'.obj sq) :=
  ⟨leftProperFactorizationRectangle_top h, leftProperFactorizationRectangle_bottom h,
    isHomotopyCocartesian_of_isPushout_of_isLeftProper L LJ h⟩

end HomotopicalAlgebra.Projective.CommutativeSquare
