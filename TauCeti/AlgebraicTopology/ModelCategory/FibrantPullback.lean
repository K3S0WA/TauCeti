/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.CofibrantPushout
public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCartesian
public import TauCeti.AlgebraicTopology.ModelCategory.Proper

import all Mathlib.CategoryTheory.Limits.HasLimits
import all Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# Pullbacks along fibrations

An explicit fibrant resolution of a cospan compares an actual pullback with a fibrant pullback.
In a right proper model category, two actual pullback-pasting arguments show that the comparison
is a levelwise weak equivalence. Levelwise invariance of homotopy-cartesian squares then proves
that every actual pullback square with a fibration leg is homotopy cartesian. The dual
cofibrant-change-of-base theorem supplies the fibrant weak-equivalence statement in an arbitrary
model category.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The cospan formed by the three noninitial corners of a commutative square. -/
abbrev cospan (S : CommutativeSquare C) : WalkingCospan ⥤ C :=
  Limits.cospan S.right.hom S.hom.right

/-- The actual cone on the noninitial cospan whose point is the initial corner. -/
def actualCone (S : CommutativeSquare C) : Cone (cospan S) :=
  PullbackCone.mk S.hom.left S.left.hom S.hom.w

@[simp]
lemma actualCone_pt (S : CommutativeSquare C) : (actualCone S).pt = S.left.left := rfl

@[simp]
lemma actualCone_π_left (S : CommutativeSquare C) :
    (actualCone S).π.app WalkingCospan.left = S.hom.left := rfl

@[simp]
lemma actualCone_π_right (S : CommutativeSquare C) :
    (actualCone S).π.app WalkingCospan.right = S.left.hom := rfl

/-- The chosen pullback square of a cospan, oriented like its input square. -/
noncomputable abbrev pullbackSquare [HasLimitsOfShape WalkingCospan C]
    (F : WalkingCospan ⥤ C) : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj
    { X₁ := limit F
      X₂ := F.obj WalkingCospan.right
      X₃ := F.obj WalkingCospan.left
      X₄ := F.obj WalkingCospan.one
      f₁₂ := limit.π F WalkingCospan.right
      f₁₃ := limit.π F WalkingCospan.left
      f₂₄ := F.map WalkingCospan.Hom.inr
      f₃₄ := F.map WalkingCospan.Hom.inl
      fac := (IsPullback.of_isLimit_cone (limit.isLimit F)).w.symm }

/-- The chosen pullback square has its actual pullback witness. -/
lemma isPullback_pullbackSquare [HasLimitsOfShape WalkingCospan C]
    (F : WalkingCospan ⥤ C) :
    IsPullback (pullbackSquare F).hom.left (pullbackSquare F).left.hom
      (pullbackSquare F).right.hom (pullbackSquare F).hom.right := by
  simp only [pullbackSquare, Square.toArrowArrowFunctor',
    CategoryTheory.Arrow.homMk_left, CategoryTheory.Arrow.homMk_right,
    CategoryTheory.Arrow.mk_hom, CategoryTheory.Arrow.mk_left,
    CategoryTheory.Arrow.mk_right]
  simpa only [limit.cone_π] using IsPullback.of_isLimit_cone (limit.isLimit F)

/-- The vertex of the full square map induced by a map of noninitial cospans. -/
noncomputable abbrev pullbackSquareMapVertex [HasLimitsOfShape WalkingCospan C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    S.left.left ⟶ limit F :=
  limit.lift F ((Cone.postcompose τ).obj (actualCone S))

@[reassoc]
lemma pullbackSquareMapVertex_π_left [HasLimitsOfShape WalkingCospan C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    pullbackSquareMapVertex τ ≫ limit.π F WalkingCospan.left =
      S.hom.left ≫ τ.app WalkingCospan.left :=
  limit.lift_π ((Cone.postcompose τ).obj (actualCone S)) WalkingCospan.left

@[reassoc]
lemma pullbackSquareMapVertex_π_right [HasLimitsOfShape WalkingCospan C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    pullbackSquareMapVertex τ ≫ limit.π F WalkingCospan.right =
      S.left.hom ≫ τ.app WalkingCospan.right :=
  limit.lift_π ((Cone.postcompose τ).obj (actualCone S)) WalkingCospan.right

/-- The full square map induced by a map from the noninitial cospan of a square. -/
noncomputable abbrev pullbackSquareMap [HasLimitsOfShape WalkingCospan C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    S ⟶ pullbackSquare F := by
  simp only [pullbackSquare, Square.toArrowArrowFunctor']
  -- Expose the sources and targets of the nested arrows without transporting their components.
  refine CategoryTheory.Arrow.homMk
    (CategoryTheory.Arrow.homMk (f := S.left)
      (g := CategoryTheory.Arrow.mk (limit.π F WalkingCospan.right))
      (pullbackSquareMapVertex τ)
      (by with_unfolding_all exact τ.app WalkingCospan.right)
      (by with_unfolding_all exact pullbackSquareMapVertex_π_right τ))
    (CategoryTheory.Arrow.homMk (f := S.right)
      (g := CategoryTheory.Arrow.mk (F.map WalkingCospan.Hom.inl))
      (by with_unfolding_all exact τ.app WalkingCospan.left)
      (by with_unfolding_all exact τ.app WalkingCospan.one)
      (τ.naturality WalkingCospan.Hom.inl).symm) ?_
  apply CategoryTheory.Arrow.hom_ext
  · exact pullbackSquareMapVertex_π_left τ
  · exact (τ.naturality WalkingCospan.Hom.inr).symm

/-- The intermediate cospan which retains the input's left object and fibration leg. -/
noncomputable abbrev rightProperIntermediateCospan
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    WalkingCospan ⥤ C :=
  Limits.cospan (S.right.hom ≫ τ.app WalkingCospan.one)
    (F.map WalkingCospan.Hom.inr)

/-- The actual pullback square of the intermediate cospan. -/
noncomputable abbrev rightProperIntermediateSquare [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    CommutativeSquare C :=
  pullbackSquare (rightProperIntermediateCospan τ)

/-- The first cospan map, with identities at the left and the resolution at the other two. -/
noncomputable abbrev rightProperSourceMap
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    cospan S ⟶ rightProperIntermediateCospan τ :=
  cospanHomMk (τ.app WalkingCospan.one) (𝟙 _) (τ.app WalkingCospan.right)
    (by simp [rightProperIntermediateCospan])
    (by simpa only [cospan, cospan_map_inr, rightProperIntermediateCospan] using
      τ.naturality WalkingCospan.Hom.inr)

/-- The second cospan map, which resolves only the left object. -/
noncomputable abbrev rightProperTargetMap
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    rightProperIntermediateCospan τ ⟶ F :=
  cospanHomMk (𝟙 _) (τ.app WalkingCospan.left) (𝟙 _)
    (by simpa only [rightProperIntermediateCospan, cospan, cospan_map_inl,
      Category.comp_id] using τ.naturality WalkingCospan.Hom.inl)
    (by simp [rightProperIntermediateCospan])

@[simp]
lemma rightProperSourceMap_app_one
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    (rightProperSourceMap τ).app WalkingCospan.one = τ.app WalkingCospan.one := by
  with_unfolding_all rfl

@[simp]
lemma rightProperSourceMap_app_left
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    (rightProperSourceMap τ).app WalkingCospan.left = 𝟙 _ := by
  with_unfolding_all rfl

@[simp]
lemma rightProperSourceMap_app_right
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    (rightProperSourceMap τ).app WalkingCospan.right = τ.app WalkingCospan.right := by
  with_unfolding_all rfl

@[simp]
lemma rightProperTargetMap_app_one
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    (rightProperTargetMap τ).app WalkingCospan.one = 𝟙 _ := by
  with_unfolding_all rfl

@[simp]
lemma rightProperTargetMap_app_left
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    (rightProperTargetMap τ).app WalkingCospan.left = τ.app WalkingCospan.left := by
  with_unfolding_all rfl

@[simp]
lemma rightProperTargetMap_app_right
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    (rightProperTargetMap τ).app WalkingCospan.right = 𝟙 _ := by
  with_unfolding_all rfl

/-- The two cospan stages compose to the given resolution. -/
lemma rightProperSourceMap_comp_targetMap
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    rightProperSourceMap τ ≫ rightProperTargetMap τ = τ := by
  apply NatTrans.ext
  funext j
  rcases j with (_ | _ | _)
  · simp
  · exact Category.id_comp _
  · simp

/-- A trivial-cofibration/fibration factorization used by the standard cospan resolution. -/
noncomputable abbrev trivialCofibrationFibrationFactorization [ModelCategory C]
    {X Y : C} (f : X ⟶ Y) :=
  MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) f

/-- The standard fibrant replacement of the cospan's central object. -/
noncomputable abbrev standardFibrantTarget [ModelCategory C] (Y : C) : C :=
  FibrantObject.HoCat.resolutionObj Y

/-- The standard trivial cofibration into the fibrant replacement of the central object. -/
noncomputable abbrev standardFibrantTargetMap [ModelCategory C] (Y : C) :
    Y ⟶ standardFibrantTarget Y :=
  FibrantObject.HoCat.iResolutionObj Y

/-- Factorization of the left leg after fibrant replacement of the central object. -/
noncomputable abbrev standardLeftFactorization [ModelCategory C]
    {X Y : C} (b : X ⟶ Y) :=
  trivialCofibrationFibrationFactorization (b ≫ standardFibrantTargetMap Y)

/-- Factorization of the right leg after fibrant replacement of the central object. -/
noncomputable abbrev standardRightFactorization [ModelCategory C]
    {B Y : C} (r : B ⟶ Y) :=
  trivialCofibrationFibrationFactorization (r ≫ standardFibrantTargetMap Y)

/-- The standard injectively fibrant cospan resolution of the two input legs. -/
noncomputable abbrev standardFibrantCospan [ModelCategory C]
    {X B Y : C} (b : X ⟶ Y) (r : B ⟶ Y) : WalkingCospan ⥤ C :=
  Limits.cospan (standardRightFactorization r).p (standardLeftFactorization b).p

/-- The levelwise trivial-cofibration map to the standard fibrant cospan. -/
noncomputable abbrev standardFibrantCospanMap [ModelCategory C]
    {S : CommutativeSquare C} :
    cospan S ⟶ standardFibrantCospan S.hom.right S.right.hom :=
  cospanHomMk (standardFibrantTargetMap S.right.right)
    (standardRightFactorization S.right.hom).i
    (standardLeftFactorization S.hom.right).i
    (standardRightFactorization S.right.hom).fac.symm
    (standardLeftFactorization S.hom.right).fac.symm

/-- The auxiliary pullback used by the first comparison stage. -/
noncomputable abbrev rightProperAuxiliaryPullback [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) : C :=
  pullback (τ.app WalkingCospan.one) (F.map WalkingCospan.Hom.inr)

/-- The map from the input's right object to the auxiliary pullback. -/
noncomputable abbrev rightProperAuxiliaryMap [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    S.left.right ⟶ rightProperAuxiliaryPullback τ :=
  (IsPullback.of_hasPullback (τ.app WalkingCospan.one)
    (F.map WalkingCospan.Hom.inr)).lift S.hom.right (τ.app WalkingCospan.right)
      (τ.naturality WalkingCospan.Hom.inr)

@[reassoc]
lemma rightProperAuxiliaryMap_fst [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    rightProperAuxiliaryMap τ ≫ pullback.fst (τ.app WalkingCospan.one)
      (F.map WalkingCospan.Hom.inr) = S.hom.right :=
  (IsPullback.of_hasPullback _ _).lift_fst _ _ _

@[reassoc]
lemma rightProperAuxiliaryMap_snd [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    rightProperAuxiliaryMap τ ≫ pullback.snd (τ.app WalkingCospan.one)
      (F.map WalkingCospan.Hom.inr) = τ.app WalkingCospan.right :=
  (IsPullback.of_hasPullback _ _).lift_snd _ _ _

/-- Right properness makes the auxiliary comparison a weak equivalence. -/
lemma weakEquivalence_rightProperAuxiliaryMap [ModelCategory C] [IsRightProper C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F)
    (hτ : ∀ j, WeakEquivalence (τ.app j))
    (hFinr : Fibration (F.map WalkingCospan.Hom.inr)) :
    WeakEquivalence (rightProperAuxiliaryMap τ) := by
  let _ : Fibration (F.map WalkingCospan.Hom.inr) := hFinr
  let _ : WeakEquivalence (τ.app WalkingCospan.one) := hτ _
  have hs : WeakEquivalence (pullback.snd (τ.app WalkingCospan.one)
      (F.map WalkingCospan.Hom.inr)) :=
    IsRightProper.weakEquivalence_of_isPullback (IsPullback.of_hasPullback _ _).flip
  rw [weakEquivalence_iff]
  apply (weakEquivalences C).of_postcomp _ _
    ((weakEquivalence_iff _).1 hs)
  rw [rightProperAuxiliaryMap_snd]
  exact (weakEquivalence_iff _).1 (hτ WalkingCospan.right)

/-- The comparison from the intermediate pullback to the auxiliary pullback. -/
noncomputable abbrev rightProperIntermediateLift [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    limit (rightProperIntermediateCospan τ) ⟶ rightProperAuxiliaryPullback τ :=
  (IsPullback.of_hasPullback (τ.app WalkingCospan.one)
    (F.map WalkingCospan.Hom.inr)).lift
      (limit.π (rightProperIntermediateCospan τ) WalkingCospan.left ≫ S.right.hom)
      (limit.π (rightProperIntermediateCospan τ) WalkingCospan.right) (by
        rw [Category.assoc]
        exact (IsPullback.of_isLimit_cone
          (limit.isLimit (rightProperIntermediateCospan τ))).w)

@[reassoc]
lemma rightProperIntermediateLift_fst [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    rightProperIntermediateLift τ ≫ pullback.fst (τ.app WalkingCospan.one)
      (F.map WalkingCospan.Hom.inr) =
        limit.π (rightProperIntermediateCospan τ) WalkingCospan.left ≫ S.right.hom :=
  (IsPullback.of_hasPullback _ _).lift_fst _ _ _

@[reassoc]
lemma rightProperIntermediateLift_snd [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    rightProperIntermediateLift τ ≫ pullback.snd (τ.app WalkingCospan.one)
      (F.map WalkingCospan.Hom.inr) =
        limit.π (rightProperIntermediateCospan τ) WalkingCospan.right :=
  (IsPullback.of_hasPullback _ _).lift_snd _ _ _

/-- The intermediate lift is a pullback of the designated input fibration. -/
lemma isPullback_rightProperIntermediateLift [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    IsPullback (limit.π (rightProperIntermediateCospan τ) WalkingCospan.left)
      (rightProperIntermediateLift τ) S.right.hom
      (pullback.fst (τ.app WalkingCospan.one) (F.map WalkingCospan.Hom.inr)) := by
  have ho : IsPullback (limit.π (rightProperIntermediateCospan τ) WalkingCospan.left)
      (rightProperIntermediateLift τ ≫ pullback.snd (τ.app WalkingCospan.one)
        (F.map WalkingCospan.Hom.inr))
      (S.right.hom ≫ τ.app WalkingCospan.one) (F.map WalkingCospan.Hom.inr) := by
    rw [rightProperIntermediateLift_snd]
    exact IsPullback.of_isLimit_cone (limit.isLimit (rightProperIntermediateCospan τ))
  exact ho.of_bot (rightProperIntermediateLift_fst τ).symm
    (IsPullback.of_hasPullback _ _)

/-- The intermediate lift is a fibration when the designated input leg is one. -/
lemma fibration_rightProperIntermediateLift [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F)
    [Fibration S.right.hom] : Fibration (rightProperIntermediateLift τ) := by
  rw [fibration_iff]
  exact MorphismProperty.of_isPullback (isPullback_rightProperIntermediateLift τ)
    ((fibration_iff _).1 inferInstance)

@[reassoc]
lemma rightProperTargetMap_vertex_π_left [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    pullbackSquareMapVertex (S := rightProperIntermediateSquare τ)
        (rightProperTargetMap τ) ≫ limit.π F WalkingCospan.left =
      limit.π (rightProperIntermediateCospan τ) WalkingCospan.left ≫
        τ.app WalkingCospan.left := by
  have h := pullbackSquareMapVertex_π_left (S := rightProperIntermediateSquare τ)
    (rightProperTargetMap τ)
  with_unfolding_all exact h

@[reassoc]
lemma rightProperTargetMap_vertex_π_right [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    pullbackSquareMapVertex (S := rightProperIntermediateSquare τ)
        (rightProperTargetMap τ) ≫ limit.π F WalkingCospan.right =
      limit.π (rightProperIntermediateCospan τ) WalkingCospan.right := by
  have h := pullbackSquareMapVertex_π_right (S := rightProperIntermediateSquare τ)
    (rightProperTargetMap τ)
  with_unfolding_all exact h.trans (Category.comp_id _)

@[reassoc]
lemma rightProperSourceMap_vertex_π_left [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    pullbackSquareMapVertex (rightProperSourceMap τ) ≫
      limit.π (rightProperIntermediateCospan τ) WalkingCospan.left = S.hom.left := by
  have h := pullbackSquareMapVertex_π_left (rightProperSourceMap τ)
  with_unfolding_all exact h.trans (Category.comp_id _)

@[reassoc]
lemma rightProperSourceMap_vertex_π_right [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    pullbackSquareMapVertex (rightProperSourceMap τ) ≫
      limit.π (rightProperIntermediateCospan τ) WalkingCospan.right =
        S.left.hom ≫ τ.app WalkingCospan.right := by
  with_unfolding_all exact pullbackSquareMapVertex_π_right (rightProperSourceMap τ)

/-- The second comparison is a pullback of the left resolution component. -/
lemma isPullback_rightProperTargetMap_vertex [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    IsPullback (pullbackSquareMapVertex (S := rightProperIntermediateSquare τ)
        (rightProperTargetMap τ))
      (limit.π (rightProperIntermediateCospan τ) WalkingCospan.left)
      (limit.π F WalkingCospan.left) (τ.app WalkingCospan.left) := by
  have hq := rightProperTargetMap_vertex_π_right τ
  have ho : IsPullback (pullbackSquareMapVertex (S := rightProperIntermediateSquare τ)
        (rightProperTargetMap τ) ≫
      limit.π F WalkingCospan.right)
      (limit.π (rightProperIntermediateCospan τ) WalkingCospan.left)
      (F.map WalkingCospan.Hom.inr)
      (τ.app WalkingCospan.left ≫ F.map WalkingCospan.Hom.inl) := by
    rw [hq, ← τ.naturality WalkingCospan.Hom.inl]
    exact (IsPullback.of_isLimit_cone
      (limit.isLimit (rightProperIntermediateCospan τ))).flip
  exact ho.of_right (rightProperTargetMap_vertex_π_left τ)
    (IsPullback.of_isLimit_cone (limit.isLimit F)).flip

/-- Right properness makes the second comparison a weak equivalence. -/
lemma weakEquivalence_rightProperTargetMap_vertex [ModelCategory C] [IsRightProper C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F)
    (hτ : ∀ j, WeakEquivalence (τ.app j))
    (hFinr : Fibration (F.map WalkingCospan.Hom.inr)) :
    WeakEquivalence (pullbackSquareMapVertex (S := rightProperIntermediateSquare τ)
        (rightProperTargetMap τ)) := by
  let _ : WeakEquivalence (τ.app WalkingCospan.left) := hτ _
  let _ : Fibration (limit.π F WalkingCospan.left) := by
    rw [fibration_iff]
    exact MorphismProperty.of_isPullback
      (IsPullback.of_isLimit_cone (limit.isLimit F)).flip ((fibration_iff _).1 hFinr)
  exact IsRightProper.weakEquivalence_of_isPullback
    (isPullback_rightProperTargetMap_vertex τ)

/-- The first comparison is a pullback of the auxiliary comparison. -/
lemma isPullback_rightProperSourceMap_vertex [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F)
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right) :
    IsPullback (pullbackSquareMapVertex (rightProperSourceMap τ)) S.left.hom
      (rightProperIntermediateLift τ) (rightProperAuxiliaryMap τ) := by
  have hl' := rightProperSourceMap_vertex_π_left τ
  have hr := rightProperSourceMap_vertex_π_right τ
  have hc : pullbackSquareMapVertex (rightProperSourceMap τ) ≫
      rightProperIntermediateLift τ = S.left.hom ≫ rightProperAuxiliaryMap τ := by
    apply (IsPullback.of_hasPullback (τ.app WalkingCospan.one)
      (F.map WalkingCospan.Hom.inr)).hom_ext
    · calc
        (pullbackSquareMapVertex (rightProperSourceMap τ) ≫
            rightProperIntermediateLift τ) ≫ pullback.fst _ _ =
            pullbackSquareMapVertex (rightProperSourceMap τ) ≫
              limit.π (rightProperIntermediateCospan τ) WalkingCospan.left ≫
                S.right.hom := by rw [Category.assoc, rightProperIntermediateLift_fst]
        _ = S.hom.left ≫ S.right.hom := by rw [← Category.assoc, hl']
        _ = S.left.hom ≫ S.hom.right := hS.w
        _ = S.left.hom ≫ rightProperAuxiliaryMap τ ≫ pullback.fst _ _ := by
          rw [rightProperAuxiliaryMap_fst]
        _ = (S.left.hom ≫ rightProperAuxiliaryMap τ) ≫ pullback.fst _ _ :=
          (Category.assoc _ _ _).symm
    · calc
        (pullbackSquareMapVertex (rightProperSourceMap τ) ≫
            rightProperIntermediateLift τ) ≫ pullback.snd _ _ =
            pullbackSquareMapVertex (rightProperSourceMap τ) ≫
              limit.π (rightProperIntermediateCospan τ) WalkingCospan.right := by
          rw [Category.assoc, rightProperIntermediateLift_snd]
        _ = S.left.hom ≫ τ.app WalkingCospan.right := hr
        _ = S.left.hom ≫ rightProperAuxiliaryMap τ ≫ pullback.snd _ _ := by
          rw [rightProperAuxiliaryMap_snd]
        _ = (S.left.hom ≫ rightProperAuxiliaryMap τ) ≫ pullback.snd _ _ :=
          (Category.assoc _ _ _).symm
  have ho : IsPullback (pullbackSquareMapVertex (rightProperSourceMap τ) ≫
      limit.π (rightProperIntermediateCospan τ) WalkingCospan.left) S.left.hom
      S.right.hom (rightProperAuxiliaryMap τ ≫ pullback.fst (τ.app WalkingCospan.one)
        (F.map WalkingCospan.Hom.inr)) := by
    rw [hl', rightProperAuxiliaryMap_fst]
    exact hS
  exact ho.of_right hc (isPullback_rightProperIntermediateLift τ)

/-- Right properness makes the first comparison a weak equivalence. -/
lemma weakEquivalence_rightProperSourceMap_vertex [ModelCategory C] [IsRightProper C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F)
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    (hτ : ∀ j, WeakEquivalence (τ.app j))
    (hFinr : Fibration (F.map WalkingCospan.Hom.inr)) [Fibration S.right.hom] :
    WeakEquivalence (pullbackSquareMapVertex (rightProperSourceMap τ)) := by
  let _ : Fibration (rightProperIntermediateLift τ) :=
    fibration_rightProperIntermediateLift τ
  let _ : WeakEquivalence (rightProperAuxiliaryMap τ) :=
    weakEquivalence_rightProperAuxiliaryMap τ hτ hFinr
  exact IsRightProper.weakEquivalence_of_isPullback
    (isPullback_rightProperSourceMap_vertex τ hS)

@[reassoc]
lemma pullbackSquareMapVertex_comp_rightProperStages_π_left [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    (pullbackSquareMapVertex (rightProperSourceMap τ) ≫
      pullbackSquareMapVertex (S := rightProperIntermediateSquare τ)
        (rightProperTargetMap τ)) ≫ limit.π F WalkingCospan.left =
      pullbackSquareMapVertex τ ≫ limit.π F WalkingCospan.left := by
  let q₁ := pullbackSquareMapVertex (rightProperSourceMap τ)
  let q₂ : limit (rightProperIntermediateCospan τ) ⟶ limit F :=
    pullbackSquareMapVertex (S := rightProperIntermediateSquare τ) (rightProperTargetMap τ)
  change (q₁ ≫ q₂) ≫ limit.π F WalkingCospan.left = _
  have h₂ : q₂ ≫ limit.π F WalkingCospan.left = _ := rightProperTargetMap_vertex_π_left τ
  have h₁ : q₁ ≫ limit.π (rightProperIntermediateCospan τ) WalkingCospan.left = _ :=
    rightProperSourceMap_vertex_π_left τ
  calc
    (q₁ ≫ q₂) ≫ limit.π F WalkingCospan.left = q₁ ≫ q₂ ≫ limit.π F _ :=
      Category.assoc _ _ _
    _ = q₁ ≫ limit.π (rightProperIntermediateCospan τ) WalkingCospan.left ≫
        τ.app WalkingCospan.left := by rw [h₂]
    _ = (q₁ ≫ limit.π (rightProperIntermediateCospan τ) WalkingCospan.left) ≫
        τ.app WalkingCospan.left := (Category.assoc _ _ _).symm
    _ = S.hom.left ≫ τ.app WalkingCospan.left := by rw [h₁]
    _ = pullbackSquareMapVertex τ ≫ limit.π F WalkingCospan.left :=
      (pullbackSquareMapVertex_π_left τ).symm

@[reassoc]
lemma pullbackSquareMapVertex_comp_rightProperStages_π_right [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    (pullbackSquareMapVertex (rightProperSourceMap τ) ≫
      pullbackSquareMapVertex (S := rightProperIntermediateSquare τ)
        (rightProperTargetMap τ)) ≫ limit.π F WalkingCospan.right =
      pullbackSquareMapVertex τ ≫ limit.π F WalkingCospan.right := by
  let q₁ := pullbackSquareMapVertex (rightProperSourceMap τ)
  let q₂ : limit (rightProperIntermediateCospan τ) ⟶ limit F :=
    pullbackSquareMapVertex (S := rightProperIntermediateSquare τ) (rightProperTargetMap τ)
  change (q₁ ≫ q₂) ≫ limit.π F WalkingCospan.right = _
  have h₂ : q₂ ≫ limit.π F WalkingCospan.right = _ := rightProperTargetMap_vertex_π_right τ
  have h₁ : q₁ ≫ limit.π (rightProperIntermediateCospan τ) WalkingCospan.right = _ :=
    rightProperSourceMap_vertex_π_right τ
  calc
    (q₁ ≫ q₂) ≫ limit.π F WalkingCospan.right = q₁ ≫ q₂ ≫ limit.π F _ :=
      Category.assoc _ _ _
    _ = q₁ ≫ limit.π (rightProperIntermediateCospan τ) WalkingCospan.right := by rw [h₂]
    _ = S.left.hom ≫ τ.app WalkingCospan.right := h₁
    _ = pullbackSquareMapVertex τ ≫ limit.π F WalkingCospan.right :=
      (pullbackSquareMapVertex_π_right τ).symm

/-- The vertex of the full comparison is the composite of its two stages. -/
lemma pullbackSquareMapVertex_eq_rightProperStages [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F) :
    pullbackSquareMapVertex τ =
      pullbackSquareMapVertex (rightProperSourceMap τ) ≫
        pullbackSquareMapVertex (S := rightProperIntermediateSquare τ)
          (rightProperTargetMap τ) := by
  let q₁ := pullbackSquareMapVertex (rightProperSourceMap τ)
  let q₂ : limit (rightProperIntermediateCospan τ) ⟶ limit F :=
    pullbackSquareMapVertex (S := rightProperIntermediateSquare τ) (rightProperTargetMap τ)
  -- The local typed abbreviations make the two-stage composite agree by construction.
  change pullbackSquareMapVertex τ = q₁ ≫ q₂
  have hl : (q₁ ≫ q₂) ≫ limit.π F WalkingCospan.left = _ :=
    pullbackSquareMapVertex_comp_rightProperStages_π_left τ
  have hr : (q₁ ≫ q₂) ≫ limit.π F WalkingCospan.right = _ :=
    pullbackSquareMapVertex_comp_rightProperStages_π_right τ
  apply limit.hom_ext
  rintro (_ | _ | _)
  · rw [← limit.w F WalkingCospan.Hom.inl]
    calc
      pullbackSquareMapVertex τ ≫ limit.π F WalkingCospan.left ≫
          F.map WalkingCospan.Hom.inl =
          (pullbackSquareMapVertex τ ≫ limit.π F WalkingCospan.left) ≫
            F.map WalkingCospan.Hom.inl := (Category.assoc _ _ _).symm
      _ = ((q₁ ≫ q₂) ≫ limit.π F WalkingCospan.left) ≫
          F.map WalkingCospan.Hom.inl := by rw [hl]
      _ = (q₁ ≫ q₂) ≫ limit.π F WalkingCospan.left ≫
          F.map WalkingCospan.Hom.inl := Category.assoc _ _ _
  · exact hl.symm
  · exact hr.symm

/-- Right properness makes the full comparison's vertex a weak equivalence. -/
lemma weakEquivalence_pullbackSquareMapVertex [ModelCategory C] [IsRightProper C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F)
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    (hτ : ∀ j, WeakEquivalence (τ.app j))
    (hFinr : Fibration (F.map WalkingCospan.Hom.inr)) [Fibration S.right.hom] :
    WeakEquivalence (pullbackSquareMapVertex τ) := by
  have h₁ := weakEquivalence_rightProperSourceMap_vertex τ hS hτ hFinr
  have h₂ := weakEquivalence_rightProperTargetMap_vertex τ hτ hFinr
  rw [pullbackSquareMapVertex_eq_rightProperStages τ]
  rw [weakEquivalence_iff] at h₁ h₂ ⊢
  exact (weakEquivalences C).comp_mem _ _ h₁ h₂

/-- Right properness makes the full comparison of actual squares a levelwise weak equivalence. -/
lemma weakEquivalence_pullbackSquareMap [ModelCategory C] [IsRightProper C]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F)
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    (hτ : ∀ j, WeakEquivalence (τ.app j))
    (hFinr : Fibration (F.map WalkingCospan.Hom.inr)) [Fibration S.right.hom] :
    WeakEquivalence (pullbackSquareMap τ) := by
  rw [Projective.weakEquivalence_square_iff]
  refine ⟨⟨?_, hτ WalkingCospan.right⟩, hτ WalkingCospan.left, hτ WalkingCospan.one⟩
  with_unfolding_all exact weakEquivalence_pullbackSquareMapVertex τ hS hτ hFinr

/-- The chosen pullback of a fibrant cospan with fibration legs is a fibrant pullback square. -/
lemma isFibrantPullback_pullbackSquare [ModelCategory C]
    (F : WalkingCospan ⥤ C)
    (hFone : IsFibrant (F.obj WalkingCospan.one))
    (hFleft : IsFibrant (F.obj WalkingCospan.left))
    (hFright : IsFibrant (F.obj WalkingCospan.right))
    (hFinl : Fibration (F.map WalkingCospan.Hom.inl))
    (hFinr : Fibration (F.map WalkingCospan.Hom.inr)) :
    IsFibrantPullback (pullbackSquare F) := by
  have hπr : Fibration (limit.π F WalkingCospan.right) := by
    rw [fibration_iff]
    exact MorphismProperty.of_isPullback
      (IsPullback.of_isLimit_cone (limit.isLimit F)) ((fibration_iff _).1 hFinl)
  have hπl : Fibration (limit.π F WalkingCospan.left) := by
    rw [fibration_iff]
    exact MorphismProperty.of_isPullback
      (IsPullback.of_isLimit_cone (limit.isLimit F)).flip ((fibration_iff _).1 hFinr)
  let _ : Fibration (limit.π F WalkingCospan.right) := hπr
  have hlim : IsFibrant (limit F) :=
    isFibrant_of_fibration (limit.π F WalkingCospan.right)
  with_unfolding_all exact
    { isPullback := isPullback_pullbackSquare F
      fibrant₁ := hlim
      fibrant₂ := hFright
      fibrant₃ := hFleft
      fibrant₄ := hFone
      fibration₁₂ := hπr
      fibration₁₃ := hπl
      fibration₂₄ := hFinr
      fibration₃₄ := hFinl }

/-- Every component of the standard cospan resolution is a weak equivalence. -/
lemma weakEquivalence_standardFibrantCospanMap_app [ModelCategory C]
    {S : CommutativeSquare C} (j : WalkingCospan) :
    WeakEquivalence ((standardFibrantCospanMap (S := S)).app j) := by
  rcases j with (_ | _ | _)
  · with_unfolding_all exact
      (inferInstance : WeakEquivalence (standardFibrantTargetMap S.right.right))
  · with_unfolding_all exact ((weakEquivalence_iff _).2
      (standardRightFactorization S.right.hom).hi.2)
  · with_unfolding_all exact ((weakEquivalence_iff _).2
      (standardLeftFactorization S.hom.right).hi.2)

/-- The left leg of the standard fibrant cospan is a fibration. -/
lemma fibration_standardFibrantCospan_inl [ModelCategory C]
    {X B Y : C} (b : X ⟶ Y) (r : B ⟶ Y) :
    Fibration ((standardFibrantCospan b r).map WalkingCospan.Hom.inl) := by
  with_unfolding_all exact (fibration_iff _).2 (standardRightFactorization r).hp

/-- The right leg of the standard fibrant cospan is a fibration. -/
lemma fibration_standardFibrantCospan_inr [ModelCategory C]
    {X B Y : C} (b : X ⟶ Y) (r : B ⟶ Y) :
    Fibration ((standardFibrantCospan b r).map WalkingCospan.Hom.inr) := by
  with_unfolding_all exact (fibration_iff _).2 (standardLeftFactorization b).hp

/-- The central object of the standard fibrant cospan is fibrant. -/
lemma isFibrant_standardFibrantCospan_one [ModelCategory C]
    {X B Y : C} (b : X ⟶ Y) (r : B ⟶ Y) :
    IsFibrant ((standardFibrantCospan b r).obj WalkingCospan.one) := by
  with_unfolding_all exact
    (inferInstance : IsFibrant (FibrantObject.HoCat.resolutionObj Y))

/-- The left object of the standard fibrant cospan is fibrant. -/
lemma isFibrant_standardFibrantCospan_left [ModelCategory C]
    {X B Y : C} (b : X ⟶ Y) (r : B ⟶ Y) :
    IsFibrant ((standardFibrantCospan b r).obj WalkingCospan.left) := by
  let _ : Fibration (standardRightFactorization r).p :=
    (fibration_iff _).2 (standardRightFactorization r).hp
  with_unfolding_all exact isFibrant_of_fibration (standardRightFactorization r).p

/-- The right object of the standard fibrant cospan is fibrant. -/
lemma isFibrant_standardFibrantCospan_right [ModelCategory C]
    {X B Y : C} (b : X ⟶ Y) (r : B ⟶ Y) :
    IsFibrant ((standardFibrantCospan b r).obj WalkingCospan.right) := by
  let _ : Fibration (standardLeftFactorization b).p :=
    (fibration_iff _).2 (standardLeftFactorization b).hp
  with_unfolding_all exact isFibrant_of_fibration (standardLeftFactorization b).p

/-- A fibrant-cospan resolution makes an actual pullback along a fibration homotopy cartesian. -/
theorem isHomotopyCartesian_of_isPullback_of_fibrantCospan [ModelCategory C]
    [IsRightProper C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} {F : WalkingCospan ⥤ C} (τ : cospan S ⟶ F)
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    (hτ : ∀ j, WeakEquivalence (τ.app j))
    (hFone : IsFibrant (F.obj WalkingCospan.one))
    (hFleft : IsFibrant (F.obj WalkingCospan.left))
    (hFright : IsFibrant (F.obj WalkingCospan.right))
    (hFinl : Fibration (F.map WalkingCospan.Hom.inl))
    (hFinr : Fibration (F.map WalkingCospan.Hom.inr)) [Fibration S.right.hom] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S := by
  have hφ := weakEquivalence_pullbackSquareMap τ hS hτ hFinr
  apply (isHomotopyCartesian_iff_of_weakEquivalence L LJ (pullbackSquareMap τ) hφ).2
  have hP := isFibrantPullback_pullbackSquare F hFone hFleft hFright hFinl hFinr
  exact hP.isHomotopyCartesian L LJ

/-- In a right proper model category, an actual pullback square whose bottom leg is a fibration
is homotopy cartesian, for every choice of localized categories of objects and cospans. -/
theorem isHomotopyCartesian_of_isPullback_of_isRightProper [ModelCategory C]
    [IsRightProper C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    [Fibration S.right.hom] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S :=
  isHomotopyCartesian_of_isPullback_of_fibrantCospan L LJ standardFibrantCospanMap hS
    weakEquivalence_standardFibrantCospanMap_app
    (isFibrant_standardFibrantCospan_one _ _)
    (isFibrant_standardFibrantCospan_left _ _)
    (isFibrant_standardFibrantCospan_right _ _)
    (fibration_standardFibrantCospan_inl _ _)
    (fibration_standardFibrantCospan_inr _ _)

/-- A fibration leg on the other side is handled by transposing the actual square. -/
theorem isHomotopyCartesian_of_isPullback_of_isRightProper_flip [ModelCategory C]
    [IsRightProper C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    [Fibration S.hom.right] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S := by
  let _ : Fibration (transpose S).right.hom := by
    with_unfolding_all exact (inferInstance : Fibration S.hom.right)
  apply (isHomotopyCartesian_transpose_iff L LJ S).2
  exact isHomotopyCartesian_of_isPullback_of_isRightProper L LJ hS.flip

end HomotopicalAlgebra.Projective.CommutativeSquare

namespace HomotopicalAlgebra

open Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]

private lemma isCofibrant_op_of_isFibrant [ModelCategory C] {X : C} (hX : IsFibrant X) :
    IsCofibrant (Opposite.op X) := by
  rw [isCofibrant_iff_of_isInitial (terminal.from X).op
    (initialOpOfTerminal terminalIsTerminal), cofibration_op_iff]
  exact hX

/-- In an arbitrary model category, the pullback of a weak equivalence between fibrant objects
along a fibration is a weak equivalence. -/
theorem weakEquivalence_of_isPullback_of_isFibrant [ModelCategory C]
    {A B X Y : C} {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ Y} {b : X ⟶ Y}
    (h : IsPullback t l r b) [IsFibrant X] [IsFibrant Y]
    [WeakEquivalence b] [Fibration r] : WeakEquivalence t := by
  let _ : IsCofibrant (Opposite.op X) := isCofibrant_op_of_isFibrant inferInstance
  let _ : IsCofibrant (Opposite.op Y) := isCofibrant_op_of_isFibrant inferInstance
  let _ : Cofibration r.op := (cofibration_op_iff _).2 inferInstance
  let _ : WeakEquivalence b.op := (weakEquivalences_op_iff _).2 inferInstance
  apply (weakEquivalences_op_iff t).1
  exact weakEquivalence_of_isPushout_of_isCofibrant h.op

namespace Projective.CommutativeSquare

variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The pullback of a weak equivalence between fibrant objects along a fibration is a weak
equivalence, and its actual square is homotopy cartesian. -/
theorem weakEquivalence_and_isHomotopyCartesian_of_isPullback_of_isFibrant [ModelCategory C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    [IsFibrant S.left.right] [IsFibrant S.right.right]
    [WeakEquivalence S.hom.right] [Fibration S.right.hom] :
    WeakEquivalence S.hom.left ∧
      IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S := by
  have ht := weakEquivalence_of_isPullback_of_isFibrant hS
  exact ⟨ht, isHomotopyCartesian_of_weakEquivalence_vertical L LJ ht inferInstance⟩

/-- The transposed fibrant-pullback form, with the weak equivalence on the bottom leg and the
fibration on the right leg. -/
theorem weakEquivalence_and_isHomotopyCartesian_of_isPullback_of_isFibrant_flip
    [ModelCategory C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    [IsFibrant S.right.left] [IsFibrant S.right.right]
    [WeakEquivalence S.right.hom] [Fibration S.hom.right] :
    WeakEquivalence S.left.hom ∧
      IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S := by
  let _ : Fibration (transpose S).right.hom := by
    with_unfolding_all exact (inferInstance : Fibration S.hom.right)
  let _ : WeakEquivalence (transpose S).hom.right := by
    with_unfolding_all exact (inferInstance : WeakEquivalence S.right.hom)
  let _ : IsFibrant (transpose S).left.right := by
    with_unfolding_all exact (inferInstance : IsFibrant S.right.left)
  let _ : IsFibrant (transpose S).right.right := by
    with_unfolding_all exact (inferInstance : IsFibrant S.right.right)
  have h := weakEquivalence_and_isHomotopyCartesian_of_isPullback_of_isFibrant L LJ
    (S := transpose S) hS.flip
  exact ⟨h.1, (isHomotopyCartesian_transpose_iff L LJ S).2 h.2⟩

end HomotopicalAlgebra.Projective.CommutativeSquare
