/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPasting
public import TauCeti.AlgebraicTopology.ModelCategory.Proper

/-!
# Left proper pushouts by factorization and pasting

An actual pushout square with a cofibration left leg is homotopy cocartesian in a left proper
model category. The proof factors the other span map as a cofibration followed by a trivial
fibration. Left properness gives the second square weak-equivalence horizontal maps, and actual
rectangle pasting and levelwise invariance identify the original square.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- A factorization as a cofibration followed by a trivial fibration. -/
noncomputable abbrev leftProperFactorizationData [ModelCategory C]
    {X Y : C} (x : X ⟶ Y) :=
  MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) x

namespace Projective.CommutativeSquare

open HorizontalRectangle

variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The intermediate span which has received the left resolution component. -/
private noncomputable abbrev twoCofibrantIntermediateSpan [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    WalkingSpan ⥤ C :=
  Limits.span (τ.app WalkingSpan.zero ≫ S.hom.left) (F.map WalkingSpan.Hom.snd)

/-- The actual pushout square of the intermediate span. -/
private noncomputable abbrev twoCofibrantIntermediateSquare [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    CommutativeSquare C :=
  pushoutSquare (twoCofibrantIntermediateSpan τ)

/-- The identity at the centre and right, and the resolution map at the left. -/
private noncomputable abbrev twoCofibrantIntermediateMap [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    F ⟶ twoCofibrantIntermediateSpan τ :=
  spanHomMk (𝟙 _) (τ.app WalkingSpan.left) (𝟙 _)
    (by simpa only [twoCofibrantIntermediateSpan, span, span_map_fst,
      Category.id_comp] using τ.naturality WalkingSpan.Hom.fst)
    (by simp [twoCofibrantIntermediateSpan])

/-- The remaining resolution map from the intermediate span to the input span. -/
private noncomputable abbrev twoCofibrantTargetMap [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    twoCofibrantIntermediateSpan τ ⟶ span S :=
  spanHomMk (τ.app WalkingSpan.zero) (𝟙 _) (τ.app WalkingSpan.right)
    (by simp [twoCofibrantIntermediateSpan, span])
    (by simpa only [twoCofibrantIntermediateSpan, span, span_map_snd] using
      τ.naturality WalkingSpan.Hom.snd)

@[simp]
private lemma twoCofibrantIntermediateMap_app_zero [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (twoCofibrantIntermediateMap τ).app WalkingSpan.zero = 𝟙 _ := by
  with_unfolding_all rfl

@[simp]
private lemma twoCofibrantIntermediateMap_app_left [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (twoCofibrantIntermediateMap τ).app WalkingSpan.left = τ.app WalkingSpan.left := by
  with_unfolding_all rfl

@[simp]
private lemma twoCofibrantIntermediateMap_app_right [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (twoCofibrantIntermediateMap τ).app WalkingSpan.right = 𝟙 _ := by
  with_unfolding_all rfl

@[simp]
private lemma twoCofibrantTargetMap_app_zero [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (twoCofibrantTargetMap τ).app WalkingSpan.zero = τ.app WalkingSpan.zero := by
  with_unfolding_all rfl

@[simp]
private lemma twoCofibrantTargetMap_app_left [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (twoCofibrantTargetMap τ).app WalkingSpan.left = 𝟙 _ := by
  with_unfolding_all rfl

@[simp]
private lemma twoCofibrantTargetMap_app_right [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (twoCofibrantTargetMap τ).app WalkingSpan.right = τ.app WalkingSpan.right := by
  with_unfolding_all rfl

/-- The first square map between the two explicit pushouts. -/
private noncomputable abbrev twoCofibrantIntermediateSquareMap [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    pushoutSquare F ⟶ twoCofibrantIntermediateSquare τ := by
  let σ := twoCofibrantIntermediateMap τ
  let G := twoCofibrantIntermediateSpan τ
  simp only [twoCofibrantIntermediateSquare, pushoutSquare]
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
private lemma twoCofibrantIntermediateMap_comp_targetMap [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    twoCofibrantIntermediateMap τ ≫ twoCofibrantTargetMap τ = τ := by
  apply NatTrans.ext
  funext j
  rcases j with (_ | _ | _)
  · simp only [NatTrans.comp_app, twoCofibrantIntermediateMap_app_zero,
      twoCofibrantTargetMap_app_zero, Category.id_comp]
  · exact Category.comp_id _
  · simp only [NatTrans.comp_app, twoCofibrantIntermediateMap_app_right,
      twoCofibrantTargetMap_app_right, Category.id_comp]

@[reassoc]
private lemma twoCofibrantIntermediateSquareMap_fac_right [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (pushoutSquare F).hom.right ≫ (twoCofibrantIntermediateSquareMap τ).right.right =
      (twoCofibrantIntermediateMap τ).app WalkingSpan.right ≫
        (twoCofibrantIntermediateSquare τ).hom.right :=
  (congrArg (fun k : (pushoutSquare F).left ⟶ (twoCofibrantIntermediateSquare τ).right ↦
    k.right) (twoCofibrantIntermediateSquareMap τ).w).symm

@[reassoc]
private lemma twoCofibrantIntermediateSquareMap_fac_bottom [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (pushoutSquare F).right.hom ≫ (twoCofibrantIntermediateSquareMap τ).right.right =
      (twoCofibrantIntermediateMap τ).app WalkingSpan.left ≫
        (twoCofibrantIntermediateSquare τ).right.hom :=
  (twoCofibrantIntermediateSquareMap τ).right.w.symm

/- The explicit noncomputable pushout abbreviations need full unfolding in the following
componentwise pasting calculations. -/
/-- Left properness proves the first terminal comparison for a projectively cofibrant span. -/
private lemma weakEquivalence_twoCofibrantIntermediateMap [ModelCategory C] [IsLeftProper C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (hF : IsCofibrant F)
    (τ : F ⟶ span S) (hτ : WeakEquivalence τ) :
    WeakEquivalence (twoCofibrantIntermediateSquareMap τ).right.right := by
  let T := twoCofibrantIntermediateSquare τ
  let σ := twoCofibrantIntermediateMap τ
  let φ := twoCofibrantIntermediateSquareMap τ
  have hP := isCofibrantPushout_pushoutSquare hF
  have hT : IsPushout T.left.hom T.hom.left T.hom.right T.right.hom :=
    (IsPushout.of_isColimit_cocone
      (colimit.isColimit (twoCofibrantIntermediateSpan τ))).flip
  have ho : IsPushout (F.map WalkingSpan.Hom.snd)
      (F.map WalkingSpan.Hom.fst ≫ σ.app WalkingSpan.left)
      ((pushoutSquare F).hom.right ≫ φ.right.right) T.right.hom := by
    refine hT.of_iso (f' := F.map WalkingSpan.Hom.snd)
      (g' := F.map WalkingSpan.Hom.fst ≫ σ.app WalkingSpan.left)
      (inl' := (pushoutSquare F).hom.right ≫ φ.right.right) (inr' := T.right.hom)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · have h : F.map WalkingSpan.Hom.fst ≫ σ.app WalkingSpan.left =
          (twoCofibrantIntermediateSpan τ).map WalkingSpan.Hom.fst :=
        (σ.naturality WalkingSpan.Hom.fst).trans <|
          (congrArg (fun k ↦ k ≫ (twoCofibrantIntermediateSpan τ).map WalkingSpan.Hom.fst)
            (twoCofibrantIntermediateMap_app_zero τ)).trans (Category.id_comp _)
      exact (Category.comp_id _).trans (h.symm.trans (Category.id_comp _).symm)
    · have h := twoCofibrantIntermediateSquareMap_fac_right τ
      simp only [twoCofibrantIntermediateMap_app_right] at h
      exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
        (h.symm.trans (Category.id_comp _).symm))
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hs := ho.of_top (twoCofibrantIntermediateSquareMap_fac_bottom τ) hP.isPushout.flip
  exact (isLeftProper_iff C).1 inferInstance hs.flip hP.cofibration₃₄
    ((Projective.weakEquivalence_span_iff τ).1 hτ WalkingSpan.left)

/-- The map comparing the auxiliary pushout with the input square's upper-right corner. -/
private noncomputable abbrev twoCofibrantAuxiliaryMap [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    pushout (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ⟶ S.left.right :=
  (IsPushout.of_hasPushout (τ.app WalkingSpan.zero)
    (F.map WalkingSpan.Hom.snd)).desc S.left.hom (τ.app WalkingSpan.right)
      (τ.naturality WalkingSpan.Hom.snd).symm

/-- The lift from the auxiliary pushout to the intermediate actual pushout. -/
private noncomputable abbrev twoCofibrantIntermediateLift [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    pushout (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ⟶
      (twoCofibrantIntermediateSquare τ).right.right :=
  let T := twoCofibrantIntermediateSquare τ
  have hT : IsPushout T.left.hom T.hom.left T.hom.right T.right.hom :=
    (IsPushout.of_isColimit_cocone
      (colimit.isColimit (twoCofibrantIntermediateSpan τ))).flip
  (IsPushout.of_hasPushout (τ.app WalkingSpan.zero)
    (F.map WalkingSpan.Hom.snd)).desc (S.hom.left ≫ T.right.hom) T.hom.right
      ((Category.assoc _ _ _).symm.trans hT.w.symm)

/-- Left properness makes the auxiliary comparison a weak equivalence. -/
private lemma weakEquivalence_twoCofibrantAuxiliaryMap [ModelCategory C] [IsLeftProper C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (hF : IsCofibrant F)
    (τ : F ⟶ span S) (hτ : WeakEquivalence τ) :
    WeakEquivalence (twoCofibrantAuxiliaryMap τ) := by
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
      twoCofibrantAuxiliaryMap τ = τ.app WalkingSpan.right := hE.inr_desc _ _ _
  rw [he]
  exact (weakEquivalence_iff _).1
    ((Projective.weakEquivalence_span_iff τ).1 hτ WalkingSpan.right)

/-- Actual pushout pasting exhibits the intermediate lift as a pushout of the cofibration. -/
private lemma isPushout_twoCofibrantIntermediateLift [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    IsPushout S.hom.left
      (pushout.inl (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd))
      (twoCofibrantIntermediateSquare τ).right.hom (twoCofibrantIntermediateLift τ) := by
  let T := twoCofibrantIntermediateSquare τ
  have hT : IsPushout T.left.hom T.hom.left T.hom.right T.right.hom :=
    (IsPushout.of_isColimit_cocone
      (colimit.isColimit (twoCofibrantIntermediateSpan τ))).flip
  let hE := IsPushout.of_hasPushout (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd)
  have hj₀ : pushout.inl (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫
      twoCofibrantIntermediateLift τ = S.hom.left ≫ T.right.hom := hE.inl_desc _ _ _
  have hj₁ : pushout.inr (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫
      twoCofibrantIntermediateLift τ = T.hom.right := hE.inr_desc _ _ _
  have ho : IsPushout (τ.app WalkingSpan.zero ≫ S.hom.left)
      (F.map WalkingSpan.Hom.snd) T.right.hom
      (pushout.inr (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫
        twoCofibrantIntermediateLift τ) := by
    rw [hj₁]
    exact hT.flip
  exact ho.of_left hj₀.symm hE

/-- The intermediate lift is a cofibration when the designated input leg is one. -/
private lemma cofibration_twoCofibrantIntermediateLift [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S)
    [Cofibration S.hom.left] : Cofibration (twoCofibrantIntermediateLift τ) :=
  (cofibration_iff _).2 (MorphismProperty.of_isPushout
    (isPushout_twoCofibrantIntermediateLift τ).flip
      ((cofibration_iff _).1 (show Cofibration S.hom.left from inferInstance)))

/-- Left properness and actual pushout pasting prove the second terminal comparison. -/
private lemma weakEquivalence_twoCofibrantTargetMap [ModelCategory C] [IsLeftProper C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (hF : IsCofibrant F)
    (τ : F ⟶ span S) (hτ : WeakEquivalence τ)
    (hS : IsPushout S.left.hom S.hom.left S.hom.right S.right.hom)
    [Cofibration S.hom.left] :
    WeakEquivalence (pushoutSquareMap (twoCofibrantTargetMap τ)).right.right := by
  let T := twoCofibrantIntermediateSquare τ
  let ρ := twoCofibrantTargetMap τ
  let φ := pushoutSquareMap ρ
  let hE := IsPushout.of_hasPushout (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd)
  let r := twoCofibrantAuxiliaryMap τ
  let j := twoCofibrantIntermediateLift τ
  have hr₀ : pushout.inl (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫ r =
      S.left.hom := hE.inl_desc _ _ _
  have hr₁ : pushout.inr (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫ r =
      τ.app WalkingSpan.right := hE.inr_desc _ _ _
  have hj₀ : pushout.inl (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫ j =
      S.hom.left ≫ T.right.hom := hE.inl_desc _ _ _
  have hj₁ : pushout.inr (τ.app WalkingSpan.zero) (F.map WalkingSpan.Hom.snd) ≫ j =
      T.hom.right := hE.inr_desc _ _ _
  have hφr : T.hom.right ≫ φ.right.right = τ.app WalkingSpan.right ≫ S.hom.right :=
    (pushoutSquareMap_fac_right (twoCofibrantTargetMap τ)).trans
      (congrArg (fun k ↦ k ≫ S.hom.right) (twoCofibrantTargetMap_app_right τ))
  have hφl : T.right.hom ≫ φ.right.right = S.right.hom :=
    (pushoutSquareMap_fac_bottom (twoCofibrantTargetMap τ)).trans <|
      (congrArg (fun k ↦ k ≫ S.right.hom) (twoCofibrantTargetMap_app_left τ)).trans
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
  have hlast := hcomp.of_top hd.symm (isPushout_twoCofibrantIntermediateLift τ)
  let _ : WeakEquivalence r := weakEquivalence_twoCofibrantAuxiliaryMap hF τ hτ
  let _ : Cofibration j := cofibration_twoCofibrantIntermediateLift τ
  exact IsLeftProper.weakEquivalence_of_isPushout hlast.flip

/-- The terminal component of the resolution is the composite of its two stages. -/
private lemma pushoutSquareMap_eq_twoCofibrantStages [ModelCategory C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (pushoutSquareMap τ).right.right =
      (twoCofibrantIntermediateSquareMap τ).right.right ≫
        (pushoutSquareMap (twoCofibrantTargetMap τ)).right.right := by
  have hP : IsPushout (pushoutSquare F).left.hom (pushoutSquare F).hom.left
      (pushoutSquare F).hom.right (pushoutSquare F).right.hom :=
    (IsPushout.of_isColimit_cocone (colimit.isColimit F)).flip
  apply hP.hom_ext
  · have h := congrArg (fun k : F ⟶ span S ↦ k.app WalkingSpan.right)
      (twoCofibrantIntermediateMap_comp_targetMap τ)
    have h' : (twoCofibrantIntermediateMap τ).app WalkingSpan.right ≫
        (twoCofibrantTargetMap τ).app WalkingSpan.right = τ.app WalkingSpan.right := by
      simpa only [NatTrans.comp_app] using h
    exact (pushoutSquareMap_fac_right τ).trans <|
      (congrArg (fun k ↦ k ≫ S.hom.right) h'.symm).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (fun k ↦ (twoCofibrantIntermediateMap τ).app WalkingSpan.right ≫ k)
        (pushoutSquareMap_fac_right (twoCofibrantTargetMap τ)).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (fun k ↦ k ≫ (pushoutSquareMap (twoCofibrantTargetMap τ)).right.right)
        (twoCofibrantIntermediateSquareMap_fac_right τ).symm).trans (Category.assoc _ _ _)
  · have h := congrArg (fun k : F ⟶ span S ↦ k.app WalkingSpan.left)
      (twoCofibrantIntermediateMap_comp_targetMap τ)
    have h' : (twoCofibrantIntermediateMap τ).app WalkingSpan.left ≫
        (twoCofibrantTargetMap τ).app WalkingSpan.left = τ.app WalkingSpan.left := by
      simpa only [NatTrans.comp_app] using h
    exact (pushoutSquareMap_fac_bottom τ).trans <|
      (congrArg (fun k ↦ k ≫ S.right.hom) h'.symm).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (fun k ↦ (twoCofibrantIntermediateMap τ).app WalkingSpan.left ≫ k)
        (pushoutSquareMap_fac_bottom (twoCofibrantTargetMap τ)).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (fun k ↦ k ≫ (pushoutSquareMap (twoCofibrantTargetMap τ)).right.right)
        (twoCofibrantIntermediateSquareMap_fac_bottom τ).symm).trans (Category.assoc _ _ _)

/-- Left properness makes the terminal component of a cofibrant resolution a weak equivalence. -/
private lemma weakEquivalence_pushoutSquareMap_of_isPushout [ModelCategory C] [IsLeftProper C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (hF : IsCofibrant F)
    (τ : F ⟶ span S) (hτ : WeakEquivalence τ)
    (hS : IsPushout S.left.hom S.hom.left S.hom.right S.right.hom)
    [Cofibration S.hom.left] :
    WeakEquivalence (pushoutSquareMap τ).right.right := by
  have h₁ := weakEquivalence_twoCofibrantIntermediateMap hF τ hτ
  have h₂ := weakEquivalence_twoCofibrantTargetMap hF τ hτ hS
  rw [pushoutSquareMap_eq_twoCofibrantStages]
  rw [weakEquivalence_iff] at h₁ h₂ ⊢
  exact (weakEquivalences C).comp_mem _ _ h₁ h₂

/-- A pushout square whose two span maps are cofibrations is homotopy cocartesian. -/
private theorem isHomotopyCocartesian_of_two_cofibrations
    [ModelCategory C] [IsLeftProper C] [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPushout S.left.hom S.hom.left S.hom.right S.right.hom)
    [Cofibration S.left.hom] [Cofibration S.hom.left] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S := by
  let F := CofibrantObject.HoCat.resolutionObj (span S)
  let τ := CofibrantObject.HoCat.pResolutionObj (span S)
  have hF : IsCofibrant F := by dsimp [F]; infer_instance
  have hτ : WeakEquivalence τ := by dsimp [τ]; infer_instance
  have h₄ := weakEquivalence_pushoutSquareMap_of_isPushout hF τ hτ hS
  have hφ : WeakEquivalence (pushoutSquareMap τ) := by
    rw [Projective.weakEquivalence_square_iff]
    refine ⟨⟨?_, ?_⟩, ?_, h₄⟩ <;>
      exact (Projective.weakEquivalence_span_iff τ).1 hτ _
  let LS := (weakEquivalences (CommutativeSquare C)).Q
  apply (isHomotopyCocartesian_iff_iso_cofibrantPushout L LJ LS S).2
  exact ⟨pushoutSquare F, isCofibrantPushout_pushoutSquare hF,
    ⟨(Localization.isoOfHom LS _ (pushoutSquareMap τ)
      ((weakEquivalence_iff _).1 hφ)).symm⟩⟩

variable [ModelCategory C]

/-- The horizontal rectangle obtained by factoring the top map of an actual pushout square and
pushing out the cofibration part. -/
noncomputable abbrev leftProperFactorizationRectangle {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    HorizontalRectangle C := by
  let d := leftProperFactorizationData sq.f₁₂
  let hl := IsPushout.of_hasPushout d.i sq.f₁₃
  exact
    { X₁ := sq.X₁
      X₂ := d.Z
      X₃ := sq.X₂
      X₄ := sq.X₃
      X₅ := pushout d.i sq.f₁₃
      X₆ := sq.X₄
      f₁₂ := d.i
      f₂₃ := d.p
      f₁₄ := sq.f₁₃
      f₂₅ := pushout.inl d.i sq.f₁₃
      f₃₆ := sq.f₂₄
      f₄₅ := pushout.inr d.i sq.f₁₃
      f₅₆ := hl.desc (d.p ≫ sq.f₂₄) sq.f₃₄ (by
        rw [← Category.assoc, d.fac, h.w])
      leftFac := hl.w
      rightFac := (hl.inl_desc _ _ _).symm }

lemma leftProperFactorizationRectangle_top {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    (leftProperFactorizationRectangle h).f₁₂ ≫
      (leftProperFactorizationRectangle h).f₂₃ = sq.f₁₂ := by
  with_unfolding_all exact (leftProperFactorizationData sq.f₁₂).fac

lemma leftProperFactorizationRectangle_bottom {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    (leftProperFactorizationRectangle h).f₄₅ ≫
      (leftProperFactorizationRectangle h).f₅₆ = sq.f₃₄ := by
  with_unfolding_all exact (IsPushout.of_hasPushout
    (leftProperFactorizationData sq.f₁₂).i sq.f₁₃).inr_desc _ _ _

lemma leftProperFactorizationRectangle_left {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    IsPushout (leftProperFactorizationRectangle h).f₁₂
      (leftProperFactorizationRectangle h).f₁₄
      (leftProperFactorizationRectangle h).f₂₅
      (leftProperFactorizationRectangle h).f₄₅ := by
  with_unfolding_all exact IsPushout.of_hasPushout _ _

lemma leftProperFactorizationRectangle_right {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    IsPushout (leftProperFactorizationRectangle h).f₂₃
      (leftProperFactorizationRectangle h).f₂₅
      (leftProperFactorizationRectangle h).f₃₆
      (leftProperFactorizationRectangle h).f₅₆ := by
  let R := leftProperFactorizationRectangle h
  have ho : IsPushout (R.f₁₂ ≫ R.f₂₃) R.f₁₄ R.f₃₆ (R.f₄₅ ≫ R.f₅₆) := by
    rw [leftProperFactorizationRectangle_top, leftProperFactorizationRectangle_bottom]
    exact h
  exact ho.of_left R.rightFac (leftProperFactorizationRectangle_left h)

/-- The identity-component comparison from the pasted factorization rectangle to the original
square. -/
noncomputable abbrev leftProperFactorizationCompositeMap {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    compositeSquare (leftProperFactorizationRectangle h) ⟶
      Square.toArrowArrowFunctor'.obj sq :=
  Square.toArrowArrowFunctor'.map
    (show HorizontalRectangle.outerSquare (leftProperFactorizationRectangle h) ⟶ sq from
      { τ₁ := 𝟙 sq.X₁
        τ₂ := 𝟙 sq.X₂
        τ₃ := 𝟙 sq.X₃
        τ₄ := 𝟙 sq.X₄
        comm₁₂ := by
          simpa only [HorizontalRectangle.compositeSquare, Square.toArrowArrowFunctor',
            Square.fromArrowArrowFunctor', CategoryTheory.Arrow.homMk_left,
            CategoryTheory.Arrow.homMk_right, CategoryTheory.Arrow.mk_hom,
            CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right,
            Category.comp_id, Category.id_comp] using
            leftProperFactorizationRectangle_top h
        comm₁₃ := by with_unfolding_all simp only [Category.comp_id, Category.id_comp]
        comm₂₄ := by with_unfolding_all simp only [Category.comp_id, Category.id_comp]
        comm₃₄ := by
          simpa only [HorizontalRectangle.compositeSquare, Square.toArrowArrowFunctor',
            Square.fromArrowArrowFunctor', CategoryTheory.Arrow.homMk_left,
            CategoryTheory.Arrow.homMk_right, CategoryTheory.Arrow.mk_hom,
            CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right,
            Category.comp_id, Category.id_comp] using
            leftProperFactorizationRectangle_bottom h })

lemma weakEquivalence_leftProperFactorizationCompositeMap {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    WeakEquivalence (leftProperFactorizationCompositeMap h) := by
  rw [Projective.weakEquivalence_square_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change WeakEquivalence (𝟙 sq.X₁)
    infer_instance
  · change WeakEquivalence (𝟙 sq.X₂)
    infer_instance
  · change WeakEquivalence (𝟙 sq.X₃)
    infer_instance
  · change WeakEquivalence (𝟙 sq.X₄)
    infer_instance

/-- Left properness makes the right factorization square homotopy cocartesian; the remaining
hypothesis is exactly the two-cofibration left square. -/
theorem isHomotopyCocartesian_leftProperFactorization_of_left
    [IsLeftProper C] [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {sq : Square C} (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄)
    [Cofibration sq.f₁₃]
    (hL : IsHomotopyCocartesian (weakEquivalences C) L LJ
      (leftSquare (leftProperFactorizationRectangle h))) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (rightSquare (leftProperFactorizationRectangle h)) ∧
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (compositeSquare (leftProperFactorizationRectangle h)) := by
  let R := leftProperFactorizationRectangle h
  have hp : WeakEquivalence R.f₂₃ := (weakEquivalence_iff _).2
    (leftProperFactorizationData sq.f₁₂).hp.2
  have h₂₅ : Cofibration R.f₂₅ := (cofibration_iff _).2
    (MorphismProperty.of_isPushout (leftProperFactorizationRectangle_left h)
      ((cofibration_iff _).1 inferInstance))
  let _ : WeakEquivalence R.f₂₃ := hp
  let _ : Cofibration R.f₂₅ := h₂₅
  have hb : WeakEquivalence R.f₅₆ :=
    IsLeftProper.weakEquivalence_of_isPushout (leftProperFactorizationRectangle_right h)
  have hR : IsHomotopyCocartesian (weakEquivalences C) L LJ (rightSquare R) := by
    with_unfolding_all exact
      isHomotopyCocartesian_of_weakEquivalence_horizontal L LJ (S := rightSquare R) hp hb
  exact ⟨hR, isHomotopyCocartesian_composite_of_right L LJ R hL hR⟩


/-- In a left proper model category, an actual pushout square whose left leg is a cofibration is
homotopy cocartesian, for every choice of localized categories of objects and spans. -/
theorem isHomotopyCocartesian_of_isPushout_of_isLeftProper
    [IsLeftProper C] [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {sq : Square C} (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄)
    [Cofibration sq.f₁₃] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (Square.toArrowArrowFunctor'.obj sq) := by
  let R := leftProperFactorizationRectangle h
  let _ : Cofibration (leftSquare R).left.hom := by
    -- The top map of the left factorization square is the cofibration factor.
    change Cofibration (leftProperFactorizationData sq.f₁₂).i
    exact (cofibration_iff _).2 (leftProperFactorizationData sq.f₁₂).hi
  let _ : Cofibration (leftSquare R).hom.left := by
    -- The left vertical map of the factorization rectangle is the designated cofibration.
    change Cofibration sq.f₁₃
    infer_instance
  have hL : IsHomotopyCocartesian (weakEquivalences C) L LJ (leftSquare R) :=
    isHomotopyCocartesian_of_two_cofibrations L LJ
      (leftProperFactorizationRectangle_left h)
  have hc := (isHomotopyCocartesian_leftProperFactorization_of_left L LJ h hL).2
  exact (isHomotopyCocartesian_iff_of_weakEquivalence L LJ
    (leftProperFactorizationCompositeMap h)
    (weakEquivalence_leftProperFactorizationCompositeMap h)).1 hc


/-- Commutative-square form of `isHomotopyCocartesian_of_isPushout_of_isLeftProper`. -/
theorem isHomotopyCocartesian_of_isPushout_of_isLeftProper_commutative
    [IsLeftProper C] [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPushout S.left.hom S.hom.left S.hom.right S.right.hom)
    [Cofibration S.hom.left] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S := by
  let sq := Square.fromArrowArrowFunctor'.obj S
  let _ : Cofibration sq.f₁₃ := by
    -- The converted square has the same left vertical map as `S`.
    change Cofibration S.hom.left
    infer_instance
  exact isHomotopyCocartesian_of_isPushout_of_isLeftProper L LJ (sq := sq) hS

end Projective.CommutativeSquare
end HomotopicalAlgebra
