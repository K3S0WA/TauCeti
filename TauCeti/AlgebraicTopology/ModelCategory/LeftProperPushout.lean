/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPasting
public import TauCeti.AlgebraicTopology.ModelCategory.Proper

import all Mathlib.CategoryTheory.Limits.HasLimits -- for unfolding chosen colimit cocones
import all Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan -- for unfolding spanHomMk

/-!
# Pushouts along cofibrations in a left proper model category

An actual pushout square with a cofibration leg is homotopy cocartesian in a left proper model
category. The proof resolves the nonterminal span projectively and compares the resolved pushout
with the actual one in two stages. Both stages use left properness and actual pushout pasting.
The conclusion is transported through the genuine localized-square characterization.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The intermediate span which has received the left resolution component. -/
noncomputable abbrev leftProperIntermediateSpan
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    WalkingSpan ⥤ C :=
  Limits.span (τ.app WalkingSpan.zero ≫ S.hom.left) (F.map WalkingSpan.Hom.snd)

/-- The actual pushout square of the intermediate span. -/
noncomputable abbrev leftProperIntermediateSquare [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    CommutativeSquare C :=
  pushoutSquare (leftProperIntermediateSpan τ)

/-- The intermediate square is an actual pushout with the standard orientation. -/
lemma isPushout_leftProperIntermediateSquare [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    IsPushout (leftProperIntermediateSquare τ).left.hom
      (leftProperIntermediateSquare τ).hom.left (leftProperIntermediateSquare τ).hom.right
      (leftProperIntermediateSquare τ).right.hom :=
  (IsPushout.of_isColimit_cocone
    (colimit.isColimit (leftProperIntermediateSpan τ))).flip

/-- The identity at the centre and right, and the resolution map at the left. -/
noncomputable abbrev leftProperIntermediateMap
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    F ⟶ leftProperIntermediateSpan τ :=
  spanHomMk (𝟙 _) (τ.app WalkingSpan.left) (𝟙 _)
    (by simpa only [leftProperIntermediateSpan, span, span_map_fst,
      Category.id_comp] using τ.naturality WalkingSpan.Hom.fst)
    (by simp [leftProperIntermediateSpan])

/-- The remaining resolution map from the intermediate span to the input span. -/
noncomputable abbrev leftProperTargetMap
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    leftProperIntermediateSpan τ ⟶ span S :=
  spanHomMk (τ.app WalkingSpan.zero) (𝟙 _) (τ.app WalkingSpan.right)
    (by simp [leftProperIntermediateSpan, span])
    (by simpa only [leftProperIntermediateSpan, span, span_map_snd] using
      τ.naturality WalkingSpan.Hom.snd)

@[simp]
lemma leftProperIntermediateMap_app_zero
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (leftProperIntermediateMap τ).app WalkingSpan.zero = 𝟙 _ := by
  with_unfolding_all rfl

@[simp]
lemma leftProperIntermediateMap_app_left
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (leftProperIntermediateMap τ).app WalkingSpan.left = τ.app WalkingSpan.left := by
  with_unfolding_all rfl

@[simp]
lemma leftProperIntermediateMap_app_right
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (leftProperIntermediateMap τ).app WalkingSpan.right = 𝟙 _ := by
  with_unfolding_all rfl

@[simp]
lemma leftProperTargetMap_app_zero
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (leftProperTargetMap τ).app WalkingSpan.zero = τ.app WalkingSpan.zero := by
  with_unfolding_all rfl

@[simp]
lemma leftProperTargetMap_app_left
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (leftProperTargetMap τ).app WalkingSpan.left = 𝟙 _ := by
  with_unfolding_all rfl

@[simp]
lemma leftProperTargetMap_app_right
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (leftProperTargetMap τ).app WalkingSpan.right = τ.app WalkingSpan.right := by
  with_unfolding_all rfl

/-- The first square map between the two explicit pushouts. -/
noncomputable abbrev leftProperIntermediateSquareMap [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    pushoutSquare F ⟶ leftProperIntermediateSquare τ := by
  let σ := leftProperIntermediateMap τ
  let G := leftProperIntermediateSpan τ
  simp only [leftProperIntermediateSquare, pushoutSquare]
  exact CategoryTheory.Arrow.homMk
    (CategoryTheory.Arrow.homMk (σ.app WalkingSpan.zero) (σ.app WalkingSpan.right)
      (σ.naturality WalkingSpan.Hom.snd).symm)
    (CategoryTheory.Arrow.homMk (σ.app WalkingSpan.left)
      (colimit.desc F ((Cocone.precompose σ).obj (colimit.cocone G)))
      (colimit.ι_desc ((Cocone.precompose σ).obj (colimit.cocone G))
        WalkingSpan.left).symm)
    (by
      apply CategoryTheory.Arrow.hom_ext
      · exact (σ.naturality WalkingSpan.Hom.fst).symm
      · exact (colimit.ι_desc ((Cocone.precompose σ).obj (colimit.cocone G))
          WalkingSpan.right).symm)

/-- The two resolution stages compose to the given map of spans. -/
lemma leftProperIntermediateMap_comp_targetMap
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    leftProperIntermediateMap τ ≫ leftProperTargetMap τ = τ := by
  apply NatTrans.ext
  funext j
  rcases j with (_ | _ | _)
  · simp only [NatTrans.comp_app, leftProperIntermediateMap_app_zero,
      leftProperTargetMap_app_zero, Category.id_comp]
  · exact Category.comp_id _
  · simp only [NatTrans.comp_app, leftProperIntermediateMap_app_right,
      leftProperTargetMap_app_right, Category.id_comp]

@[reassoc]
lemma leftProperIntermediateSquareMap_fac_right [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (pushoutSquare F).hom.right ≫ (leftProperIntermediateSquareMap τ).right.right =
      (leftProperIntermediateMap τ).app WalkingSpan.right ≫
        (leftProperIntermediateSquare τ).hom.right :=
  (congrArg (fun k : (pushoutSquare F).left ⟶ (leftProperIntermediateSquare τ).right ↦
    k.right) (leftProperIntermediateSquareMap τ).w).symm

@[reassoc]
lemma leftProperIntermediateSquareMap_fac_bottom [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (pushoutSquare F).right.hom ≫ (leftProperIntermediateSquareMap τ).right.right =
      (leftProperIntermediateMap τ).app WalkingSpan.left ≫
        (leftProperIntermediateSquare τ).right.hom :=
  (leftProperIntermediateSquareMap τ).right.w.symm

/- The explicit noncomputable pushout abbreviations need full unfolding in the following
componentwise pasting calculations. -/
/-- Left properness proves the first terminal comparison for a projectively cofibrant span. -/
lemma weakEquivalence_leftProperIntermediateSquareMap_right_right [ModelCategory C] [IsLeftProper C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (hF : IsCofibrant F)
    (τ : F ⟶ span S) (hτ : WeakEquivalence τ) :
    WeakEquivalence (leftProperIntermediateSquareMap τ).right.right := by
  let T := leftProperIntermediateSquare τ
  let σ := leftProperIntermediateMap τ
  let φ := leftProperIntermediateSquareMap τ
  have hP := isCofibrantPushout_pushoutSquare hF
  have hT : IsPushout T.left.hom T.hom.left T.hom.right T.right.hom :=
    isPushout_leftProperIntermediateSquare τ
  have ho : IsPushout (F.map WalkingSpan.Hom.snd)
      (F.map WalkingSpan.Hom.fst ≫ σ.app WalkingSpan.left)
      ((pushoutSquare F).hom.right ≫ φ.right.right) T.right.hom := by
    refine hT.of_iso (f' := F.map WalkingSpan.Hom.snd)
      (g' := F.map WalkingSpan.Hom.fst ≫ σ.app WalkingSpan.left)
      (inl' := (pushoutSquare F).hom.right ≫ φ.right.right) (inr' := T.right.hom)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · have h : F.map WalkingSpan.Hom.fst ≫ σ.app WalkingSpan.left =
          (leftProperIntermediateSpan τ).map WalkingSpan.Hom.fst :=
        (σ.naturality WalkingSpan.Hom.fst).trans <|
          (congrArg (fun k ↦ k ≫ (leftProperIntermediateSpan τ).map WalkingSpan.Hom.fst)
            (leftProperIntermediateMap_app_zero τ)).trans (Category.id_comp _)
      exact (Category.comp_id _).trans (h.symm.trans (Category.id_comp _).symm)
    · have h := leftProperIntermediateSquareMap_fac_right τ
      simp only [leftProperIntermediateMap_app_right] at h
      exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
        (h.symm.trans (Category.id_comp _).symm))
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hs := ho.of_top (leftProperIntermediateSquareMap_fac_bottom τ) hP.isPushout.flip
  exact (isLeftProper_iff C).1 inferInstance hs.flip hP.cofibration₃₄
    ((Projective.weakEquivalence_span_iff τ).1 hτ WalkingSpan.left)

/-- The map comparing the auxiliary pushout with the input square's upper-right corner. -/
noncomputable abbrev leftProperAuxiliaryMap [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    pushout (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ⟶ S.left.right :=
  (IsPushout.of_hasPushout (τ.app WalkingSpan.zero)
    (F.map WalkingSpan.Hom.snd)).desc S.left.hom (τ.app WalkingSpan.right)
      (τ.naturality WalkingSpan.Hom.snd).symm

/-- The lift from the auxiliary pushout to the intermediate actual pushout. -/
noncomputable abbrev leftProperIntermediateLift [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    pushout (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ⟶
      (leftProperIntermediateSquare τ).right.right :=
  let T := leftProperIntermediateSquare τ
  have hT : IsPushout T.left.hom T.hom.left T.hom.right T.right.hom :=
    isPushout_leftProperIntermediateSquare τ
  (IsPushout.of_hasPushout (τ.app WalkingSpan.zero)
    (F.map WalkingSpan.Hom.snd)).desc (S.hom.left ≫ T.right.hom) T.hom.right
      ((Category.assoc _ _ _).symm.trans hT.w.symm)

/-- Left properness makes the auxiliary comparison a weak equivalence. -/
lemma weakEquivalence_leftProperAuxiliaryMap [ModelCategory C] [IsLeftProper C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (hF : IsCofibrant F)
    (τ : F ⟶ span S) (hτ : WeakEquivalence τ) :
    WeakEquivalence (leftProperAuxiliaryMap τ) := by
  let hE := IsPushout.of_hasPushout (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd)
  have hFc := (Projective.isCofibrant_span_iff F).1 hF
  let _ : Cofibration (F.map WalkingSpan.Hom.snd) := hFc.2.2
  let _ : WeakEquivalence (τ.app WalkingSpan.zero) :=
    (Projective.weakEquivalence_span_iff τ).1 hτ WalkingSpan.zero
  have hi : WeakEquivalence (pushout.inr (τ.app WalkingSpan.zero)
      (F.map WalkingSpan.Hom.snd)) := IsLeftProper.weakEquivalence_of_isPushout hE
  rw [weakEquivalence_iff]
  apply (weakEquivalences C).of_precomp _ _ ((weakEquivalence_iff _).1 hi)
  have he : pushout.inr (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫
      leftProperAuxiliaryMap τ = τ.app WalkingSpan.right := hE.inr_desc _ _ _
  rw [he]
  exact (weakEquivalence_iff _).1
    ((Projective.weakEquivalence_span_iff τ).1 hτ WalkingSpan.right)

/-- Actual pushout pasting exhibits the intermediate lift as a pushout of the cofibration. -/
lemma isPushout_leftProperIntermediateLift [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    IsPushout S.hom.left
      (pushout.inl (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd))
      (leftProperIntermediateSquare τ).right.hom (leftProperIntermediateLift τ) := by
  let T := leftProperIntermediateSquare τ
  have hT : IsPushout T.left.hom T.hom.left T.hom.right T.right.hom :=
    isPushout_leftProperIntermediateSquare τ
  let hE := IsPushout.of_hasPushout (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd)
  have hj₀ : pushout.inl (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫
      leftProperIntermediateLift τ = S.hom.left ≫ T.right.hom := hE.inl_desc _ _ _
  have hj₁ : pushout.inr (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫
      leftProperIntermediateLift τ = T.hom.right := hE.inr_desc _ _ _
  have ho : IsPushout (τ.app WalkingSpan.zero ≫ S.hom.left)
      (F.map WalkingSpan.Hom.snd) T.right.hom
      (pushout.inr (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫
        leftProperIntermediateLift τ) := by
    rw [hj₁]
    exact hT.flip
  exact ho.of_left hj₀.symm hE

/-- The intermediate lift is a cofibration when the designated input leg is one. -/
lemma cofibration_leftProperIntermediateLift [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S)
    [Cofibration S.hom.left] : Cofibration (leftProperIntermediateLift τ) :=
  (cofibration_iff _).2 (MorphismProperty.of_isPushout
    (isPushout_leftProperIntermediateLift τ).flip
      ((cofibration_iff _).1 (show Cofibration S.hom.left from inferInstance)))

/-- Left properness and actual pushout pasting prove the second terminal comparison. -/
lemma weakEquivalence_leftProperTargetSquareMap_right_right [ModelCategory C] [IsLeftProper C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (hF : IsCofibrant F)
    (τ : F ⟶ span S) (hτ : WeakEquivalence τ)
    (hS : IsPushout S.left.hom S.hom.left S.hom.right S.right.hom)
    [Cofibration S.hom.left] :
    WeakEquivalence (pushoutSquareMap (leftProperTargetMap τ)).right.right := by
  let T := leftProperIntermediateSquare τ
  let ρ := leftProperTargetMap τ
  let φ := pushoutSquareMap ρ
  let hE := IsPushout.of_hasPushout (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd)
  let r := leftProperAuxiliaryMap τ
  let j := leftProperIntermediateLift τ
  have hr₀ : pushout.inl (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫ r =
      S.left.hom := hE.inl_desc _ _ _
  have hr₁ : pushout.inr (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫ r =
      τ.app WalkingSpan.right := hE.inr_desc _ _ _
  have hj₀ : pushout.inl (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫ j =
      S.hom.left ≫ T.right.hom := hE.inl_desc _ _ _
  have hj₁ : pushout.inr (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫ j =
      T.hom.right := hE.inr_desc _ _ _
  have hφr : T.hom.right ≫ φ.right.right = τ.app WalkingSpan.right ≫ S.hom.right :=
    (pushoutSquareMap_fac_right (leftProperTargetMap τ)).trans
      (congrArg (fun k ↦ k ≫ S.hom.right) (leftProperTargetMap_app_right τ))
  have hφl : T.right.hom ≫ φ.right.right = S.right.hom :=
    (pushoutSquareMap_fac_bottom (leftProperTargetMap τ)).trans <|
      (congrArg (fun k ↦ k ≫ S.right.hom) (leftProperTargetMap_app_left τ)).trans
        (Category.id_comp _)
  have hd : r ≫ S.hom.right = j ≫ φ.right.right := by
    apply hE.hom_ext
    · exact (Category.assoc _ _ _).symm.trans <|
        (congrArg (fun k ↦ k ≫ S.hom.right) hr₀).trans <|
        hS.w.trans <|
        (congrArg (fun k ↦ S.hom.left ≫ k) hφl.symm).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (fun k ↦ k ≫ φ.right.right) hj₀.symm).trans (Category.assoc _ _ _)
    · exact (Category.assoc _ _ _).symm.trans <|
        (congrArg (fun k ↦ k ≫ S.hom.right) hr₁).trans <|
        hφr.symm.trans <|
        (congrArg (fun k ↦ k ≫ φ.right.right) hj₁.symm).trans (Category.assoc _ _ _)
  have hcomp : IsPushout S.hom.left (pushout.inl (τ.app WalkingSpan.zero)
      (F.map WalkingSpan.Hom.snd) ≫ r) (T.right.hom ≫ φ.right.right) S.hom.right := by
    convert hS.flip using 1
    · exact hr₀
    · exact hφl
  have hlast := hcomp.of_top hd.symm (isPushout_leftProperIntermediateLift τ)
  let _ : WeakEquivalence r := weakEquivalence_leftProperAuxiliaryMap hF τ hτ
  let _ : Cofibration j := cofibration_leftProperIntermediateLift τ
  exact IsLeftProper.weakEquivalence_of_isPushout hlast.flip

/-- The terminal component of the resolution is the composite of its two stages. -/
lemma pushoutSquareMap_right_right_eq_leftProperStages [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (pushoutSquareMap τ).right.right =
      (leftProperIntermediateSquareMap τ).right.right ≫
        (pushoutSquareMap (leftProperTargetMap τ)).right.right := by
  have hP : IsPushout (pushoutSquare F).left.hom (pushoutSquare F).hom.left
      (pushoutSquare F).hom.right (pushoutSquare F).right.hom :=
    (IsPushout.of_isColimit_cocone (colimit.isColimit F)).flip
  apply hP.hom_ext
  · have h := congrArg (fun k : F ⟶ span S ↦ k.app WalkingSpan.right)
      (leftProperIntermediateMap_comp_targetMap τ)
    have h' : (leftProperIntermediateMap τ).app WalkingSpan.right ≫
        (leftProperTargetMap τ).app WalkingSpan.right = τ.app WalkingSpan.right := by
      simpa only [NatTrans.comp_app] using h
    exact (pushoutSquareMap_fac_right τ).trans <|
      (congrArg (fun k ↦ k ≫ S.hom.right) h'.symm).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (fun k ↦ (leftProperIntermediateMap τ).app WalkingSpan.right ≫ k)
        (pushoutSquareMap_fac_right (leftProperTargetMap τ)).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (fun k ↦ k ≫ (pushoutSquareMap (leftProperTargetMap τ)).right.right)
        (leftProperIntermediateSquareMap_fac_right τ).symm).trans (Category.assoc _ _ _)
  · have h := congrArg (fun k : F ⟶ span S ↦ k.app WalkingSpan.left)
      (leftProperIntermediateMap_comp_targetMap τ)
    have h' : (leftProperIntermediateMap τ).app WalkingSpan.left ≫
        (leftProperTargetMap τ).app WalkingSpan.left = τ.app WalkingSpan.left := by
      simpa only [NatTrans.comp_app] using h
    exact (pushoutSquareMap_fac_bottom τ).trans <|
      (congrArg (fun k ↦ k ≫ S.right.hom) h'.symm).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (fun k ↦ (leftProperIntermediateMap τ).app WalkingSpan.left ≫ k)
        (pushoutSquareMap_fac_bottom (leftProperTargetMap τ)).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (fun k ↦ k ≫ (pushoutSquareMap (leftProperTargetMap τ)).right.right)
        (leftProperIntermediateSquareMap_fac_bottom τ).symm).trans (Category.assoc _ _ _)

/-- Left properness makes the terminal component of a cofibrant resolution a weak equivalence. -/
lemma weakEquivalence_pushoutSquareMap_right_right_of_isPushout [ModelCategory C] [IsLeftProper C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (hF : IsCofibrant F)
    (τ : F ⟶ span S) (hτ : WeakEquivalence τ)
    (hS : IsPushout S.left.hom S.hom.left S.hom.right S.right.hom)
    [Cofibration S.hom.left] :
    WeakEquivalence (pushoutSquareMap τ).right.right := by
  have h₁ := weakEquivalence_leftProperIntermediateSquareMap_right_right hF τ hτ
  have h₂ := weakEquivalence_leftProperTargetSquareMap_right_right hF τ hτ hS
  rw [pushoutSquareMap_right_right_eq_leftProperStages]
  rw [weakEquivalence_iff] at h₁ h₂ ⊢
  exact (weakEquivalences C).comp_mem _ _ h₁ h₂

/-- The explicit cofibrant-pushout resolution of an actual pushout square is a levelwise weak
equivalence in a left proper model category. -/
lemma weakEquivalence_pushoutSquareMap_of_isPushout [ModelCategory C] [IsLeftProper C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (hF : IsCofibrant F)
    (τ : F ⟶ span S) (hτ : WeakEquivalence τ)
    (hS : IsPushout S.left.hom S.hom.left S.hom.right S.right.hom)
    [Cofibration S.hom.left] : WeakEquivalence (pushoutSquareMap τ) := by
  rw [Projective.weakEquivalence_square_iff]
  refine ⟨⟨?_, ?_⟩, ?_,
    weakEquivalence_pushoutSquareMap_right_right_of_isPushout hF τ hτ hS⟩ <;>
    exact (Projective.weakEquivalence_span_iff τ).1 hτ _

/-- In a left proper model category, an actual pushout square whose left leg is a cofibration is
homotopy cocartesian, for every choice of localized categories of objects and spans. -/
theorem isHomotopyCocartesian_of_isPushout_of_isLeftProper [ModelCategory C]
    [IsLeftProper C] [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPushout S.left.hom S.hom.left S.hom.right S.right.hom)
    [Cofibration S.hom.left] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S := by
  let F := CofibrantObject.HoCat.resolutionObj (span S)
  let τ := CofibrantObject.HoCat.pResolutionObj (span S)
  have hF : IsCofibrant F := by dsimp [F]; infer_instance
  have hτ : WeakEquivalence τ := by dsimp [τ]; infer_instance
  have hφ := weakEquivalence_pushoutSquareMap_of_isPushout hF τ hτ hS
  let LS := (weakEquivalences (CommutativeSquare C)).Q
  apply (isHomotopyCocartesian_iff_iso_cofibrantPushout L LJ LS S).2
  exact ⟨pushoutSquare F, isCofibrantPushout_pushoutSquare hF,
    ⟨(Localization.isoOfHom LS _ (pushoutSquareMap τ) ((weakEquivalence_iff _).1 hφ)).symm⟩⟩

/-- The transposed form: an actual pushout square whose top leg is a cofibration is homotopy
cocartesian in a left proper model category. -/
theorem isHomotopyCocartesian_of_isPushout_of_isLeftProper_flip [ModelCategory C]
    [IsLeftProper C] [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPushout S.left.hom S.hom.left S.hom.right S.right.hom)
    [Cofibration S.left.hom] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S := by
  let _ : Cofibration (transpose S).hom.left := by
    with_unfolding_all exact (inferInstance : Cofibration S.left.hom)
  apply (isHomotopyCocartesian_transpose_iff L LJ S).2
  exact isHomotopyCocartesian_of_isPushout_of_isLeftProper L LJ hS.flip

end HomotopicalAlgebra.Projective.CommutativeSquare
