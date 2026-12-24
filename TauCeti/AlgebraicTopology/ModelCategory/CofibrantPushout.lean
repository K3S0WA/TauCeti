/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.UnderChangeOfBase
public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPasting
public import TauCeti.AlgebraicTopology.ModelCategory.Proper

/-!
# Pushouts of weak equivalences between cofibrant objects

The derived under-category change-of-base equivalence identifies pushouts of weak equivalences
between cofibrant objects along cofibrations. For an arbitrary map between cofibrant objects, a
cofibration/trivial-fibration factorization gives two actual pushout squares. The first is a
cofibrant pushout and the second has weakly equivalent parallel maps; the existing rectangle
pasting law therefore identifies the original square as homotopy cocartesian. Left properness
follows immediately when every object is cofibrant.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace CategoryTheory.IsPushout

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

local instance underPushoutIsLeftQuillen {X Y : C} (x : X ⟶ Y) :
    IsLeftQuillen (Under.pushout x) := (Under.mapPushoutAdj x).isLeftQuillen

/-- In a model category, the pushout of a weak equivalence between cofibrant objects along a
cofibration is a weak equivalence. -/
lemma weakEquivalence_of_isCofibrant {A B X Y : C} {x : A ⟶ B} {i : A ⟶ X}
    {r : B ⟶ Y} {b : X ⟶ Y} (h : IsPushout x i r b)
    [IsCofibrant A] [IsCofibrant B] [Cofibration i] [WeakEquivalence x] :
    WeakEquivalence b := by
  let _ : (Quillen.totalLeftDerived (underLocalization A) (underLocalization B)
      (Under.pushout x)).IsEquivalence :=
    isEquivalence_totalLeftDerived_underPushout_of_weakEquivalence x
  let _ : (Quillen.totalRightDerived (underLocalization A) (underLocalization B)
      (Under.mapPushoutAdj x)).IsEquivalence :=
    (Quillen.derived (underLocalization A) (underLocalization B)
      (Under.mapPushoutAdj x)).isEquivalence_right_of_isEquivalence_left
  let Z : Under A := Under.mk i
  have hZ : IsCofibrant Z := (isCofibrant_under_iff Z).2 (by
    dsimp [Z]
    infer_instance)
  have hu : WeakEquivalence ((Under.mapPushoutAdj x).unit.app Z) :=
    (isIso_derived_unit_mapPushoutAdj_iff x Z hZ).1 inferInstance
  rw [weakEquivalences_under_iff, Under.mapPushoutAdj_unit_app] at hu
  have hbcan : WeakEquivalence (pushout.inl i x) := by
    -- The underlying unit is the chosen pushout map parallel to `x`.
    change WeakEquivalence (pushout.inl Z.hom x) at hu
    simpa [Z] using hu
  let hc : IsPushout x i (pushout.inr i x) (pushout.inl i x) :=
    (IsPushout.of_hasPushout i x).flip
  rw [← weakEquivalence_postcomp_iff b (h.isoIsPushout _ _ hc).hom,
    h.inr_isoIsPushout_hom _ _ hc]
  exact hbcan

end CategoryTheory.IsPushout

namespace HomotopicalAlgebra.Projective.CommutativeSquare

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The two-square factorization of an actual pushout square, using a
cofibration/trivial-fibration factorization of its top map. -/
noncomputable def factorizationRectangle {A B X Y : C} (f : A ⟶ B) (l : A ⟶ X)
    (r : B ⟶ Y) (b : X ⟶ Y) (h : IsPushout f l r b) : HorizontalRectangle C :=
  let d := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) f
  let q : pushout l d.i ⟶ Y := pushout.desc b (d.p ≫ r) (by
    rw [← Category.assoc, d.fac, h.w])
  { X₁ := A, X₂ := d.Z, X₃ := B, X₄ := X, X₅ := pushout l d.i, X₆ := Y
    f₁₂ := d.i, f₂₃ := d.p, f₁₄ := l, f₂₅ := pushout.inr l d.i, f₃₆ := r
    f₄₅ := pushout.inl l d.i, f₅₆ := q
    leftFac := pushout.condition.symm
    rightFac := by dsimp [q]; simp }

/-- The composite top map of the factorization rectangle is the original top map. -/
lemma factorizationRectangle_f₁₂_comp_f₂₃ {A B X Y : C} (f : A ⟶ B) (l : A ⟶ X)
    (r : B ⟶ Y) (b : X ⟶ Y) (h : IsPushout f l r b) :
    (factorizationRectangle f l r b h).f₁₂ ≫
      (factorizationRectangle f l r b h).f₂₃ = f :=
  (MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) f).fac

/-- The first map in the factorization rectangle is a cofibration. -/
lemma factorizationRectangle_cofibration_f₁₂ {A B X Y : C} (f : A ⟶ B) (l : A ⟶ X)
    (r : B ⟶ Y) (b : X ⟶ Y) (h : IsPushout f l r b) :
    Cofibration (factorizationRectangle f l r b h).f₁₂ :=
  (cofibration_iff _).2
    (MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) f).hi

/-- The second map in the factorization rectangle is a weak equivalence. -/
lemma factorizationRectangle_weakEquivalence_f₂₃ {A B X Y : C} (f : A ⟶ B) (l : A ⟶ X)
    (r : B ⟶ Y) (b : X ⟶ Y) (h : IsPushout f l r b) :
    WeakEquivalence (factorizationRectangle f l r b h).f₂₃ :=
  (weakEquivalence_iff _).2
    (MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) f).hp.2

/-- The composite bottom map of the factorization rectangle is the original bottom map. -/
lemma factorizationRectangle_f₄₅_comp_f₅₆ {A B X Y : C} (f : A ⟶ B) (l : A ⟶ X)
    (r : B ⟶ Y) (b : X ⟶ Y) (h : IsPushout f l r b) :
    (factorizationRectangle f l r b h).f₄₅ ≫
      (factorizationRectangle f l r b h).f₅₆ = b := by
  dsimp [factorizationRectangle]
  simp

/-- The left square of the factorization rectangle is an actual pushout. -/
lemma factorizationRectangle_left_isPushout {A B X Y : C} (f : A ⟶ B) (l : A ⟶ X)
    (r : B ⟶ Y) (b : X ⟶ Y) (h : IsPushout f l r b) :
    IsPushout (factorizationRectangle f l r b h).f₁₂
      (factorizationRectangle f l r b h).f₁₄
      (factorizationRectangle f l r b h).f₂₅
      (factorizationRectangle f l r b h).f₄₅ :=
  (IsPushout.of_hasPushout l
    (MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) f).i).flip

/-- The right square of the factorization rectangle is an actual pushout, by cancellation
against the original outer pushout square. -/
lemma factorizationRectangle_right_isPushout {A B X Y : C} (f : A ⟶ B) (l : A ⟶ X)
    (r : B ⟶ Y) (b : X ⟶ Y) (h : IsPushout f l r b) :
    IsPushout (factorizationRectangle f l r b h).f₂₃
      (factorizationRectangle f l r b h).f₂₅
      (factorizationRectangle f l r b h).f₃₆
      (factorizationRectangle f l r b h).f₅₆ := by
  let R := factorizationRectangle f l r b h
  apply IsPushout.of_left (t := factorizationRectangle_left_isPushout f l r b h) _ R.rightFac
  rw [factorizationRectangle_f₁₂_comp_f₂₃ f l r b h,
    factorizationRectangle_f₄₅_comp_f₅₆ f l r b h]
  exact h

/-- With a cofibrant source and a cofibration on the left, the left square of the factorization
rectangle is a cofibrant pushout. -/
lemma factorizationRectangle_isCofibrantPushout_left {A B X Y : C} (f : A ⟶ B) (l : A ⟶ X)
    (r : B ⟶ Y) (b : X ⟶ Y) (h : IsPushout f l r b)
    [IsCofibrant A] [Cofibration l] :
    IsCofibrantPushout (HorizontalRectangle.leftSquare (factorizationRectangle f l r b h)) := by
  let d := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) f
  let _ : Cofibration d.i := (cofibration_iff _).2 d.hi
  let _ : IsCofibrant d.Z := isCofibrant_of_cofibration d.i
  let _ : IsCofibrant X := isCofibrant_of_cofibration l
  let _ : IsCofibrant (pushout l d.i) := isCofibrant_of_cofibration (pushout.inl l d.i)
  -- Expose the nested-arrow square projections before supplying their underlying proofs.
  dsimp [HorizontalRectangle.leftSquare, factorizationRectangle, Square.toArrowArrowFunctor']
  exact {
    isPushout := by simpa [CategoryTheory.Arrow.mk, CategoryTheory.Arrow.homMk, d] using
      (IsPushout.of_hasPushout l d.i),
    cofibrant₁ := (inferInstance : IsCofibrant A),
    cofibrant₂ := (inferInstance : IsCofibrant d.Z),
    cofibrant₃ := (inferInstance : IsCofibrant X),
    cofibrant₄ := (inferInstance : IsCofibrant (pushout l d.i)),
    cofibration₁₂ := (inferInstance : Cofibration d.i),
    cofibration₁₃ := (inferInstance : Cofibration l),
    cofibration₂₄ := (inferInstance : Cofibration (pushout.inr l d.i)),
    cofibration₃₄ := (inferInstance : Cofibration (pushout.inl l d.i)) }

/-- The outer square of the factorization rectangle is the original square. -/
lemma factorizationRectangle_compositeSquare {S : CommutativeSquare C}
    (h : IsPushout S.hom.left S.left.hom S.right.hom S.hom.right) :
    HorizontalRectangle.compositeSquare
      (factorizationRectangle S.left.hom S.hom.left S.hom.right S.right.hom h.flip) = S := by
  have heta : CategoryTheory.Arrow.mk
      (CategoryTheory.Arrow.homMk S.hom.left S.hom.right) = S :=
    CategoryTheory.Arrow.mk_eq S
  convert heta using 1
  simp [HorizontalRectangle.compositeSquare, factorizationRectangle,
    Square.toArrowArrowFunctor']; rfl

/-- Every actual pushout square whose top map has cofibrant source and target and whose left map
is a cofibration is homotopy cocartesian. -/
lemma isHomotopyCocartesian_of_isPushout_of_isCofibrant
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (h : IsPushout S.hom.left S.left.hom S.right.hom S.hom.right)
    [IsCofibrant S.left.left] [IsCofibrant S.left.right] [Cofibration S.hom.left] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S := by
  let R := factorizationRectangle S.left.hom S.hom.left S.hom.right S.right.hom h.flip
  have hL := (factorizationRectangle_isCofibrantPushout_left S.left.hom S.hom.left
    S.hom.right S.right.hom h.flip).isHomotopyCocartesian L LJ
  let d := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) S.left.hom
  let _ : Cofibration d.i := (cofibration_iff _).2 d.hi
  let _ : IsCofibrant d.Z := isCofibrant_of_cofibration d.i
  let _ : IsCofibrant R.X₂ := by dsimp [R, factorizationRectangle]; infer_instance
  let _ : IsCofibrant R.X₃ := by dsimp [R, factorizationRectangle]; infer_instance
  let _ : Cofibration R.f₂₅ := by dsimp [R, factorizationRectangle]; infer_instance
  have hp : WeakEquivalence R.f₂₃ := by
    dsimp [R, factorizationRectangle]
    exact (weakEquivalence_iff _).2 d.hp.2
  have hpoR := factorizationRectangle_right_isPushout S.left.hom S.hom.left
    S.hom.right S.right.hom h.flip
  have hq : WeakEquivalence R.f₅₆ := hpoR.weakEquivalence_of_isCofibrant
  have hp' : WeakEquivalence (HorizontalRectangle.rightSquare R).left.hom := by
    simpa [HorizontalRectangle.rightSquare, R, factorizationRectangle,
      Square.toArrowArrowFunctor'] using hp
  have hq' : WeakEquivalence (HorizontalRectangle.rightSquare R).right.hom := by
    simpa [HorizontalRectangle.rightSquare, R, factorizationRectangle,
      Square.toArrowArrowFunctor'] using hq
  have hR := isHomotopyCocartesian_of_weakEquivalence_horizontal L LJ hp' hq'
  have hcomp := HorizontalRectangle.isHomotopyCocartesian_composite_of_right L LJ R hL hR
  rw [← factorizationRectangle_compositeSquare h]
  exact hcomp

end HomotopicalAlgebra.Projective.CommutativeSquare

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C] [ModelCategory C]

/-- A model category in which every object is cofibrant is left proper. -/
instance isLeftProper_of_forall_isCofibrant [∀ X : C, IsCofibrant X] :
    IsLeftProper C := by
  rw [isLeftProper_iff]
  intro A B X Y t l r b h hl ht
  let _ : Cofibration l := hl
  let _ : WeakEquivalence t := ht
  exact h.weakEquivalence_of_isCofibrant

end HomotopicalAlgebra
