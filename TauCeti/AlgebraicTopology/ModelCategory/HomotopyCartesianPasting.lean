/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCartesian

/-!
# Pasting homotopy-cartesian squares

Given two horizontally adjacent squares, with the square containing the terminal corner of the
composite homotopy cartesian, the other square is homotopy cartesian exactly when the actual
composite rectangle is. The proof resolves the terminal square, factors the left bottom map,
and uses ordinary pullback pasting on the resulting fibrant resolutions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The transported injective model structure on cospans, used locally. -/
local instance modelCategoryCospan [ModelCategory C] : ModelCategory (WalkingSpanᵒᵖ ⥤ C) :=
  Injective.ModelCategory.cospan

/-- The limit/constant adjunction is Quillen for the local cospan model structure. -/
local instance cospanConstLimAdjIsQuillen [ModelCategory C] [HasLimitsOfShape WalkingSpanᵒᵖ C] :
    (constLimAdj (J := WalkingSpanᵒᵖ) (C := C)).IsQuillen :=
  Injective.limitConstAdjIsQuillen

/-- Constructor for natural transformations between cospans. -/
def cospanHomMk {F G : WalkingSpanᵒᵖ ⥤ C}
    (z : F.obj (Opposite.op WalkingSpan.zero) ⟶ G.obj (Opposite.op WalkingSpan.zero))
    (l : F.obj (Opposite.op WalkingSpan.left) ⟶ G.obj (Opposite.op WalkingSpan.left))
    (r : F.obj (Opposite.op WalkingSpan.right) ⟶ G.obj (Opposite.op WalkingSpan.right))
    (hl : F.map (Quiver.Hom.op WalkingSpan.Hom.fst) ≫ z = l ≫ G.map
      (Quiver.Hom.op WalkingSpan.Hom.fst) := by cat_disch)
    (hr : F.map (Quiver.Hom.op WalkingSpan.Hom.snd) ≫ z = r ≫ G.map
      (Quiver.Hom.op WalkingSpan.Hom.snd) := by cat_disch) : F ⟶ G where
  app := by
    rintro ⟨(_ | _ | _)⟩
    exacts [z, l, r]
  naturality := by
    rintro ⟨j⟩ ⟨j'⟩ ⟨f⟩
    rcases j with (_ | _ | _) <;> rcases j' with (_ | _ | _) <;> cases f
    case none.none.id =>
      dsimp
      change F.map (𝟙 _) ≫ _ = _ ≫ G.map (𝟙 _)
      simp
    case some.left.none.init => exact hl
    case some.left.some.left.id =>
      dsimp
      change F.map (𝟙 _) ≫ _ = _ ≫ G.map (𝟙 _)
      simp
    case some.right.none.init => exact hr
    case some.right.some.right.id =>
      dsimp
      change F.map (𝟙 _) ≫ _ = _ ≫ G.map (𝟙 _)
      simp

namespace HorizontalRectangle

variable (R : HorizontalRectangle C)

/-- The explicit fibrant-pullback resolution of the terminal square. -/
noncomputable abbrev rightPullbackSquare [ModelCategory C] :=
  pullbackSquare (standardCospanResolution (rightSquare R))

/-- The weak-equivalence map to the terminal resolution. -/
noncomputable abbrev rightPullbackMap [ModelCategory C] :
    rightSquare R ⟶ rightPullbackSquare R :=
  pullbackSquareMap (standardCospanResolutionMap (rightSquare R))

/-- Factor the left bottom map to the resolved shared corner. -/
noncomputable abbrev leftFactorization [ModelCategory C] :=
  MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C)
    (R.f₄₅ ≫ (standardCospanResolutionMap (rightSquare R)).app
      (Opposite.op WalkingSpan.left))

/-- The resolved cospan of the left square, with its right edge in the right pullback. -/
noncomputable abbrev leftPullbackSpan [ModelCategory C] : WalkingSpanᵒᵖ ⥤ C :=
  walkingSpanOpEquiv.functor ⋙ Limits.cospan (leftFactorization R).p
    (rightPullbackSquare R).hom.left

/-- The resolved cospan of the outer rectangle. -/
noncomputable abbrev outerPullbackSpan [ModelCategory C] : WalkingSpanᵒᵖ ⥤ C :=
  walkingSpanOpEquiv.functor ⋙ Limits.cospan
    ((leftFactorization R).p ≫ (rightPullbackSquare R).right.hom)
    (rightPullbackSquare R).hom.right

/-- The raw resolution map of the left square. -/
noncomputable abbrev leftPullbackMapCore [ModelCategory C] :
    cospan (leftSquare R) ⟶ leftPullbackSpan R := by
  with_unfolding_all
  exact cospanHomMk
    ((standardCospanResolutionMap (rightSquare R)).app (Opposite.op WalkingSpan.left))
    (leftFactorization R).i (rightPullbackMap R).left.left
    (leftFactorization R).fac.symm
    (by
      with_unfolding_all
      change R.f₂₅ ≫ (standardCospanResolutionMap (rightSquare R)).app
        (Opposite.op WalkingSpan.left) =
        (rightPullbackMap R).left.left ≫ (rightPullbackSquare R).hom.left
      exact (congrArg (fun k : (rightSquare R).left ⟶ (rightPullbackSquare R).right ↦ k.left)
        (rightPullbackMap R).w).symm)

/-- The weak-equivalence resolution of the left square over the right resolution. -/
noncomputable abbrev leftPullbackMap [ModelCategory C] :
    cospan (leftSquare R) ⟶ (leftPullbackSpan R).rightOp.leftOp :=
  leftPullbackMapCore R ≫ (Functor.rightOpLeftOpIso (leftPullbackSpan R)).inv

/-- The raw resolution map of the outer rectangle. -/
noncomputable abbrev outerPullbackMapCore [ModelCategory C] :
    cospan (compositeSquare R) ⟶ outerPullbackSpan R := by
  with_unfolding_all
  exact cospanHomMk
    ((standardCospanResolutionMap (rightSquare R)).app (Opposite.op WalkingSpan.zero))
    (leftFactorization R).i
    ((standardCospanResolutionMap (rightSquare R)).app (Opposite.op WalkingSpan.right))
    (by
      with_unfolding_all exact
        (Category.assoc R.f₄₅ R.f₅₆ (rightPullbackMap R).right.right).trans <|
          (congrArg (fun k ↦ R.f₄₅ ≫ k) (rightPullbackMap R).right.w.symm).trans <|
          (Category.assoc _ _ _).symm.trans <|
          (congrArg (fun k ↦ k ≫ (rightPullbackSquare R).right.hom)
            (leftFactorization R).fac.symm).trans (Category.assoc _ _ _))
    (by
      with_unfolding_all
      change R.f₃₆ ≫ (standardCospanResolutionMap (rightSquare R)).app
        (Opposite.op WalkingSpan.zero) =
        (standardCospanResolutionMap (rightSquare R)).app (Opposite.op WalkingSpan.right) ≫
          (rightPullbackSquare R).hom.right
      exact (congrArg (fun k : (rightSquare R).left ⟶ (rightPullbackSquare R).right ↦ k.right)
        (rightPullbackMap R).w).symm)

/-- The weak-equivalence resolution of the outer rectangle. -/
noncomputable abbrev outerPullbackMap [ModelCategory C] :
    cospan (compositeSquare R) ⟶ (outerPullbackSpan R).rightOp.leftOp :=
  outerPullbackMapCore R ≫ (Functor.rightOpLeftOpIso (outerPullbackSpan R)).inv

lemma weakEquivalence_rightPullbackMap_initial [ModelCategory C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    (hR : IsHomotopyCartesian (weakEquivalences C) L LJ (rightSquare R)) :
    WeakEquivalence (rightPullbackMap R).left.left := by
  have hG : IsFibrant (standardCospanResolution (rightSquare R)).leftOp :=
    isFibrant_of_iso (Functor.rightOpLeftOpIso
      (FibrantObject.HoCat.resolutionObj (cospan (rightSquare R)))).symm (by infer_instance)
  exact (isHomotopyCartesian_iff_pullbackSquareMap L LJ hG
    (standardCospanResolutionMap (rightSquare R))
    (weakEquivalence_standardCospanResolutionMap (rightSquare R))).1 hR

lemma weakEquivalence_leftPullbackMap [ModelCategory C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    (hR : IsHomotopyCartesian (weakEquivalences C) L LJ (rightSquare R)) :
    WeakEquivalence (leftPullbackMap R) := by
  have h₁ : WeakEquivalence (leftPullbackMapCore R) := by
    rw [weakEquivalence_iff, Injective.weakEquivalences_cospan_def]
    rintro ⟨(_ | _ | _)⟩
    · change weakEquivalences C
        ((standardCospanResolutionMap (rightSquare R)).app (Opposite.op WalkingSpan.left))
      exact (weakEquivalence_iff _).1
        (weakEquivalence_standardCospanResolutionMap_app (rightSquare R)
          (Opposite.op WalkingSpan.left))
    · change weakEquivalences C (leftFactorization R).i
      simpa only [leftPullbackMapCore, outerPullbackMapCore,
        cospan_obj_zero, cospan_obj_left, cospan_obj_right] using (leftFactorization R).hi.2
    · change weakEquivalences C (rightPullbackMap R).left.left
      exact (weakEquivalence_iff _).1 (weakEquivalence_rightPullbackMap_initial (R := R) L LJ hR)
  let _ : WeakEquivalence (leftPullbackMapCore R) := h₁
  dsimp [leftPullbackMap]
  infer_instance

lemma weakEquivalence_outerPullbackMap [ModelCategory C] (R : HorizontalRectangle C) :
    WeakEquivalence (outerPullbackMap R) := by
  have h₁ : WeakEquivalence (outerPullbackMapCore R) := by
    rw [weakEquivalence_iff, Injective.weakEquivalences_cospan_def]
    rintro ⟨(_ | _ | _)⟩
    · change weakEquivalences C (rightPullbackMap R).right.right
      exact (weakEquivalence_iff _).1
        (weakEquivalence_standardCospanResolutionMap_app (rightSquare R)
          (Opposite.op WalkingSpan.zero))
    · change weakEquivalences C (leftFactorization R).i
      simpa only [leftPullbackMapCore, outerPullbackMapCore,
        cospan_obj_zero, cospan_obj_left, cospan_obj_right] using (leftFactorization R).hi.2
    · change weakEquivalences C
        ((standardCospanResolutionMap (rightSquare R)).app (Opposite.op WalkingSpan.right))
      exact (weakEquivalence_iff _).1
        (weakEquivalence_standardCospanResolutionMap_app (rightSquare R)
          (Opposite.op WalkingSpan.right))
  let _ : WeakEquivalence (outerPullbackMapCore R) := h₁
  dsimp [outerPullbackMap]
  infer_instance

lemma isFibrant_leftPullbackSpan [ModelCategory C] (R : HorizontalRectangle C) :
    IsFibrant (leftPullbackSpan R) := by
  have hP := isFibrantPullback_pullbackSquare
    (G := standardCospanResolution (rightSquare R))
    (isFibrant_of_iso (Functor.rightOpLeftOpIso
      (FibrantObject.HoCat.resolutionObj (cospan (rightSquare R)))).symm (by infer_instance))
  have _hP24 : Fibration (rightPullbackSquare R).hom.right := by
    simpa only [rightPullbackSquare] using hP.fibration₂₄
  let _ : IsFibrant (rightPullbackSquare R).right.left := hP.fibrant₃
  let _ : Fibration (leftFactorization R).p :=
    (fibration_iff _).2 (leftFactorization R).hp
  have hZ : IsFibrant (leftFactorization R).Z :=
    isFibrant_of_fibration (leftFactorization R).p (hY := hP.fibrant₃)
  rw [Injective.isFibrant_cospan_iff]
  change (IsFibrant (rightPullbackSquare R).right.left ∧
      IsFibrant (leftFactorization R).Z ∧ IsFibrant (rightPullbackSquare R).left.left) ∧
    Fibration (leftFactorization R).p ∧ Fibration (rightPullbackSquare R).hom.left
  exact ⟨⟨hP.fibrant₃, hZ, hP.fibrant₁⟩,
    (fibration_iff _).2 (leftFactorization R).hp, hP.fibration₁₃⟩

lemma isFibrant_outerPullbackSpan [ModelCategory C] (R : HorizontalRectangle C) :
    IsFibrant (outerPullbackSpan R) := by
  have hP := isFibrantPullback_pullbackSquare
    (G := standardCospanResolution (rightSquare R))
    (isFibrant_of_iso (Functor.rightOpLeftOpIso
      (FibrantObject.HoCat.resolutionObj (cospan (rightSquare R)))).symm (by infer_instance))
  have hP34 : Fibration (rightPullbackSquare R).right.hom := by
    simpa only [rightPullbackSquare] using hP.fibration₃₄
  let _ : IsFibrant (rightPullbackSquare R).right.left := hP.fibrant₃
  let _ : Fibration (leftFactorization R).p :=
    (fibration_iff _).2 (leftFactorization R).hp
  have hZ : IsFibrant (leftFactorization R).Z :=
    isFibrant_of_fibration (leftFactorization R).p (hY := hP.fibrant₃)
  rw [Injective.isFibrant_cospan_iff]
  change (IsFibrant (rightPullbackSquare R).right.right ∧
      IsFibrant (leftFactorization R).Z ∧ IsFibrant (rightPullbackSquare R).left.right) ∧
    Fibration ((leftFactorization R).p ≫ (rightPullbackSquare R).right.hom) ∧
      Fibration (rightPullbackSquare R).hom.right
  refine ⟨⟨hP.fibrant₄, hZ, hP.fibrant₂⟩, ?_, hP.fibration₂₄⟩
  exact (fibration_iff _).2 ((fibrations C).comp_mem (leftFactorization R).p
    (rightPullbackSquare R).right.hom (leftFactorization R).hp
    ((fibration_iff _).1 hP34))

@[reassoc]
lemma pullbackSquareMap_fac_left [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    {S : CommutativeSquare C} {G : WalkingSpan ⥤ Cᵒᵖ} (τ : cospan S ⟶ G.leftOp) :
    (pullbackSquareMap τ).left.left ≫ (pullbackSquare G).hom.left =
      S.hom.left ≫ τ.app (Opposite.op WalkingSpan.left) := by
  exact congrArg (fun k : S.left ⟶ (pullbackSquare G).right ↦ k.left) (pullbackSquareMap τ).w

@[reassoc]
lemma pullbackSquareMap_fac_right [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    {S : CommutativeSquare C} {G : WalkingSpan ⥤ Cᵒᵖ} (τ : cospan S ⟶ G.leftOp) :
    (pullbackSquareMap τ).left.right ≫ (pullbackSquare G).hom.right =
      S.hom.right ≫ τ.app (Opposite.op WalkingSpan.zero) := by
  exact congrArg (fun k : S.left ⟶ (pullbackSquare G).right ↦ k.right) (pullbackSquareMap τ).w

@[reassoc]
lemma pullbackSquareMap_fac_bottom [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    {S : CommutativeSquare C} {G : WalkingSpan ⥤ Cᵒᵖ} (τ : cospan S ⟶ G.leftOp) :
    (pullbackSquareMap τ).right.left ≫ (pullbackSquare G).right.hom =
      S.right.hom ≫ τ.app (Opposite.op WalkingSpan.zero) :=
  (pullbackSquareMap τ).right.w

/-- The left explicit fibrant-pullback resolution. -/
noncomputable abbrev leftPullbackSquare [ModelCategory C] :=
  pullbackSquare (leftPullbackSpan R).rightOp

/-- The outer explicit fibrant-pullback resolution. -/
noncomputable abbrev outerPullbackSquare [ModelCategory C] :=
  pullbackSquare (outerPullbackSpan R).rightOp

end HorizontalRectangle

namespace HorizontalRectangle

/-- The pasted cone of the left and right pullback resolutions. -/
noncomputable abbrev rectanglePastePullbackCone [ModelCategory C] (R : HorizontalRectangle C) :
    Cone (outerPullbackSpan R).rightOp.leftOp := by
  have hL := isFibrantPullback_pullbackSquare
    (G := (leftPullbackSpan R).rightOp)
    (isFibrant_of_iso (Functor.rightOpLeftOpIso (leftPullbackSpan R)).symm
      (isFibrant_leftPullbackSpan R))
  have hR := isFibrantPullback_pullbackSquare
    (G := standardCospanResolution (rightSquare R))
    (isFibrant_of_iso (Functor.rightOpLeftOpIso
      (FibrantObject.HoCat.resolutionObj (cospan (rightSquare R)))).symm (by infer_instance))
  let cL : PullbackCone (rightPullbackSquare R).hom.left (leftFactorization R).p :=
    hL.isPullback.cone
  let cR : PullbackCone (rightPullbackSquare R).right.hom
      (rightPullbackSquare R).hom.right := hR.isPullback.cone.flip
  let c : PullbackCone ((leftFactorization R).p ≫ (rightPullbackSquare R).right.hom)
      (rightPullbackSquare R).hom.right := cR.pasteHoriz cL.flip rfl
  exact Cone.whisker walkingSpanOpEquiv.functor c

/-- The pasted resolution cone is limiting, by ordinary pullback pasting. -/
noncomputable def rectanglePasteIsLimit [ModelCategory C] (R : HorizontalRectangle C) :
    IsLimit (rectanglePastePullbackCone R) := by
  have hL := isFibrantPullback_pullbackSquare
    (G := (leftPullbackSpan R).rightOp)
    (isFibrant_of_iso (Functor.rightOpLeftOpIso (leftPullbackSpan R)).symm
      (isFibrant_leftPullbackSpan R))
  have hR := isFibrantPullback_pullbackSquare
    (G := standardCospanResolution (rightSquare R))
    (isFibrant_of_iso (Functor.rightOpLeftOpIso
      (FibrantObject.HoCat.resolutionObj (cospan (rightSquare R)))).symm (by infer_instance))
  apply (IsLimit.whiskerEquivalenceEquiv walkingSpanOpEquiv).toFun
  exact pasteHorizIsPullback (by with_unfolding_all rfl)
    hR.isPullback.flip.isLimit hL.isPullback.flip.isLimit

/-- The canonical isomorphism from the outer chosen limit to the pasted pullback. -/
noncomputable def rectangleResolutionLimitIso [ModelCategory C] (R : HorizontalRectangle C) :
    (rectanglePastePullbackCone R).pt ≅ (outerPullbackSquare R).left.left :=
  (limit.isoLimitCone ⟨rectanglePastePullbackCone R, rectanglePasteIsLimit R⟩).symm ≪≫
    limitLeftOpIsoUnopColimit (outerPullbackSpan R).rightOp

/-- The initial map of the left explicit resolution. -/
noncomputable abbrev leftInitialMap [ModelCategory C] (R : HorizontalRectangle C) :
    (leftSquare R).left.left ⟶ (leftPullbackSquare R).left.left :=
  (pullbackSquareMap (leftPullbackMap R)).left.left

/-- The initial map of the outer explicit resolution. -/
noncomputable abbrev outerInitialMap [ModelCategory C] (R : HorizontalRectangle C) :
    (compositeSquare R).left.left ⟶ (outerPullbackSquare R).left.left :=
  (pullbackSquareMap (outerPullbackMap R)).left.left

private lemma leftPullbackMap_app_left [ModelCategory C] (R : HorizontalRectangle C) :
    (leftPullbackMap R).app (Opposite.op WalkingSpan.left) = (leftFactorization R).i := by
  with_unfolding_all simp only [Functor.leftOp_obj, span_obj_left, Functor.rightOp_obj,
    Functor.comp_obj, NatTrans.comp_app, Functor.rightOpLeftOpIso_inv_app]
  with_unfolding_all exact Category.comp_id _

private lemma leftPullbackMap_app_right [ModelCategory C] (R : HorizontalRectangle C) :
    (leftPullbackMap R).app (Opposite.op WalkingSpan.right) =
      (rightPullbackMap R).left.left := by
  with_unfolding_all simp only [Functor.leftOp_obj, span_obj_right, Functor.rightOp_obj,
    Functor.comp_obj, NatTrans.comp_app, span_obj_left, Functor.rightOpLeftOpIso_inv_app,
    Arrow.homMk_left]
  with_unfolding_all exact Category.comp_id _

private lemma rectangleResolution_zero [ModelCategory C] (R : HorizontalRectangle C) :
    (R.f₁₄ ≫ R.f₄₅ ≫ R.f₅₆) ≫ (rightPullbackMap R).right.right =
      leftInitialMap R ≫ (leftPullbackSquare R).hom.left ≫
        ((leftFactorization R).p ≫ (rightPullbackSquare R).right.hom) := by
  have h₀ : leftInitialMap R ≫ (leftPullbackSquare R).hom.left =
      R.f₁₄ ≫ (leftFactorization R).i := by
    with_unfolding_all rw [pullbackSquareMap_fac_left, leftPullbackMap_app_left]
    with_unfolding_all rfl
  have h₁ : (rightPullbackMap R).right.left ≫ (rightPullbackSquare R).right.hom =
      R.f₅₆ ≫ (rightPullbackMap R).right.right := by
    with_unfolding_all exact
      (pullbackSquareMap_fac_bottom (standardCospanResolutionMap (rightSquare R)))
  have h₂ : (R.f₁₄ ≫ R.f₄₅ ≫ R.f₅₆) ≫ (rightPullbackMap R).right.right =
      (R.f₁₄ ≫ (leftFactorization R).i) ≫ (leftFactorization R).p ≫
        (rightPullbackSquare R).right.hom := by
    calc
      _ = R.f₁₄ ≫ (R.f₄₅ ≫ R.f₅₆) ≫ (rightPullbackMap R).right.right :=
        Category.assoc _ _ _
      _ = R.f₁₄ ≫ R.f₄₅ ≫ R.f₅₆ ≫ (rightPullbackMap R).right.right :=
        congrArg (fun k ↦ R.f₁₄ ≫ k) (Category.assoc _ _ _)
      _ = R.f₁₄ ≫ R.f₄₅ ≫ (rightPullbackMap R).right.left ≫
          (rightPullbackSquare R).right.hom :=
        congrArg (fun k ↦ R.f₁₄ ≫ R.f₄₅ ≫ k) h₁.symm
      _ = R.f₁₄ ≫ (R.f₄₅ ≫ (rightPullbackMap R).right.left) ≫
          (rightPullbackSquare R).right.hom :=
        congrArg (fun k ↦ R.f₁₄ ≫ k) (Category.assoc _ _ _).symm
      _ = R.f₁₄ ≫ ((leftFactorization R).i ≫ (leftFactorization R).p) ≫
          (rightPullbackSquare R).right.hom :=
        congrArg (fun k ↦ R.f₁₄ ≫ k ≫ _) (leftFactorization R).fac.symm
      _ = R.f₁₄ ≫ (leftFactorization R).i ≫ (leftFactorization R).p ≫
          (rightPullbackSquare R).right.hom :=
        congrArg (fun k ↦ R.f₁₄ ≫ k) (Category.assoc _ _ _)
      _ = (R.f₁₄ ≫ (leftFactorization R).i) ≫ (leftFactorization R).p ≫
          (rightPullbackSquare R).right.hom := (Category.assoc _ _ _).symm
  with_unfolding_all exact h₂.trans <|
    (congrArg (fun k ↦ k ≫ _) h₀.symm).trans (Category.assoc _ _ _)

private lemma rectangleResolution_right [ModelCategory C] (R : HorizontalRectangle C) :
    (R.f₁₂ ≫ R.f₂₃) ≫ (rightPullbackMap R).left.right =
      leftInitialMap R ≫ (leftPullbackSquare R).left.hom ≫
        (rightPullbackSquare R).left.hom := by
  have h₀ : leftInitialMap R ≫ (leftPullbackSquare R).left.hom =
      R.f₁₂ ≫ (rightPullbackMap R).left.left := by
    with_unfolding_all rw [pullbackSquareMap_fac_top, leftPullbackMap_app_right]
    with_unfolding_all rfl
  have h₁ : (rightPullbackMap R).left.left ≫ (rightPullbackSquare R).left.hom =
      R.f₂₃ ≫ (rightPullbackMap R).left.right := by
    with_unfolding_all exact
      (pullbackSquareMap_fac_top (standardCospanResolutionMap (rightSquare R)))
  have h₂ : (R.f₁₂ ≫ R.f₂₃) ≫ (rightPullbackMap R).left.right =
      (R.f₁₂ ≫ (rightPullbackMap R).left.left) ≫ (rightPullbackSquare R).left.hom := by
    calc
      _ = R.f₁₂ ≫ R.f₂₃ ≫ (rightPullbackMap R).left.right := Category.assoc _ _ _
      _ = R.f₁₂ ≫ (rightPullbackMap R).left.left ≫ (rightPullbackSquare R).left.hom :=
        congrArg (fun k ↦ R.f₁₂ ≫ k) h₁.symm
      _ = (R.f₁₂ ≫ (rightPullbackMap R).left.left) ≫
          (rightPullbackSquare R).left.hom := (Category.assoc _ _ _).symm
  with_unfolding_all exact h₂.trans <|
    (congrArg (fun k ↦ k ≫ _) h₀.symm).trans (Category.assoc _ _ _)

lemma rectanglePaste_lift [ModelCategory C] (R : HorizontalRectangle C) :
    (rectanglePasteIsLimit R).lift
      ((Cone.postcompose (outerPullbackMap R)).obj (spanCone (compositeSquare R))) =
      leftInitialMap R := by
  apply (rectanglePasteIsLimit R).hom_ext
  rintro ⟨(_ | _ | _)⟩
  · rw [IsLimit.fac]
    with_unfolding_all
    change ((leftSquare R).hom.left ≫ (leftSquare R).right.hom ≫
      (rightSquare R).right.hom) ≫ (rightPullbackMap R).right.right ≫ 𝟙 _ =
      leftInitialMap R ≫ (leftPullbackSquare R).hom.left ≫
        ((leftFactorization R).p ≫ (rightPullbackSquare R).right.hom)
    with_unfolding_all rw [Category.comp_id]
    with_unfolding_all exact rectangleResolution_zero R
  · rw [IsLimit.fac]
    with_unfolding_all exact (pullbackSquareMap_fac_left (leftPullbackMap R)).symm
  · rw [IsLimit.fac]
    with_unfolding_all
    change ((leftSquare R).left.hom ≫ (rightSquare R).left.hom) ≫
      (rightPullbackMap R).left.right ≫ 𝟙 _ =
      leftInitialMap R ≫ (leftPullbackSquare R).left.hom ≫
        (rightPullbackSquare R).left.hom
    with_unfolding_all rw [Category.comp_id]
    with_unfolding_all exact rectangleResolution_right R

private lemma outerInitialMap_eq [ModelCategory C] (R : HorizontalRectangle C) :
    outerInitialMap R = ((spanConePtIso (compositeSquare R)).inv ≫
      limit.lift (outerPullbackSpan R).rightOp.leftOp
        ((Cone.postcompose (outerPullbackMap R)).obj (spanCone (compositeSquare R)))) ≫
      (limitLeftOpIsoUnopColimit (outerPullbackSpan R).rightOp).hom := by
  with_unfolding_all rfl

private lemma rectangleResolutionLimitIso_hom [ModelCategory C] (R : HorizontalRectangle C) :
    (rectangleResolutionLimitIso R).hom =
      ((limit.isLimit (outerPullbackSpan R).rightOp.leftOp).conePointUniqueUpToIso
        (rectanglePasteIsLimit R)).inv ≫
        (limitLeftOpIsoUnopColimit (outerPullbackSpan R).rightOp).hom := by
  with_unfolding_all rfl

/-- The outer initial map is the left initial map followed by the pasting isomorphism. -/
lemma rectangleResolution_initialMap [ModelCategory C] (R : HorizontalRectangle C) :
    outerInitialMap R = leftInitialMap R ≫ (rectangleResolutionLimitIso R).hom := by
  have h₁ := IsLimit.lift_comp_conePointUniqueUpToIso_inv
    (limit.isLimit (outerPullbackSpan R).rightOp.leftOp)
    (rectanglePasteIsLimit R)
    (r := (Cone.postcompose (outerPullbackMap R)).obj (spanCone (compositeSquare R)))
  rw [rectanglePaste_lift] at h₁
  have h₂ := congrArg
    (fun k ↦ k ≫ (limitLeftOpIsoUnopColimit (outerPullbackSpan R).rightOp).hom) h₁
  rw [outerInitialMap_eq, spanConePtIso_inv, rectangleResolutionLimitIso_hom]
  with_unfolding_all exact
    (congrArg (fun k ↦ k ≫ (limitLeftOpIsoUnopColimit
      (outerPullbackSpan R).rightOp).hom) (Category.id_comp _)).trans <|
      (h₂.symm.trans (Category.assoc _ _ _))

lemma weakEquivalence_rectangle_initial_iff [ModelCategory C] (R : HorizontalRectangle C) :
    WeakEquivalence (outerInitialMap R) ↔ WeakEquivalence (leftInitialMap R) := by
  rw [rectangleResolution_initialMap]
  with_unfolding_all exact
    weakEquivalence_postcomp_iff (leftInitialMap R) (rectangleResolutionLimitIso R).hom

/-- The full horizontal pasting law: with the terminal square homotopy cartesian, the other
square is homotopy cartesian exactly when the outer rectangle is. -/
theorem isHomotopyCartesian_left_iff_composite [ModelCategory C]
    [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    (R : HorizontalRectangle C)
    (hR : IsHomotopyCartesian (weakEquivalences C) L LJ (rightSquare R)) :
    IsHomotopyCartesian (weakEquivalences C) L LJ (leftSquare R) ↔
      IsHomotopyCartesian (weakEquivalences C) L LJ (compositeSquare R) := by
  have hFL : IsFibrant (leftPullbackSpan R).rightOp.leftOp :=
    isFibrant_of_iso (Functor.rightOpLeftOpIso (leftPullbackSpan R)).symm
      (isFibrant_leftPullbackSpan R)
  have hFO : IsFibrant (outerPullbackSpan R).rightOp.leftOp :=
    isFibrant_of_iso (Functor.rightOpLeftOpIso (outerPullbackSpan R)).symm
      (isFibrant_outerPullbackSpan R)
  rw [isHomotopyCartesian_iff_pullbackSquareMap L LJ hFL (leftPullbackMap R)
    (weakEquivalence_leftPullbackMap (R := R) L LJ hR)]
  rw [isHomotopyCartesian_iff_pullbackSquareMap L LJ hFO (outerPullbackMap R)
    (weakEquivalence_outerPullbackMap R)]
  with_unfolding_all exact (weakEquivalence_rectangle_initial_iff R).symm

/-- Pasting homotopy-cartesian squares horizontally. -/
theorem isHomotopyCartesian_composite_of_left [ModelCategory C]
    [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    (R : HorizontalRectangle C)
    (hR : IsHomotopyCartesian (weakEquivalences C) L LJ (rightSquare R))
    (hL : IsHomotopyCartesian (weakEquivalences C) L LJ (leftSquare R)) :
    IsHomotopyCartesian (weakEquivalences C) L LJ (compositeSquare R) :=
  (isHomotopyCartesian_left_iff_composite L LJ R hR).1 hL

/-- Cancelling the terminal square in horizontal pasting. -/
theorem isHomotopyCartesian_left_of_composite [ModelCategory C]
    [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    (R : HorizontalRectangle C)
    (hR : IsHomotopyCartesian (weakEquivalences C) L LJ (rightSquare R))
    (hL : IsHomotopyCartesian (weakEquivalences C) L LJ (compositeSquare R)) :
    IsHomotopyCartesian (weakEquivalences C) L LJ (leftSquare R) :=
  (isHomotopyCartesian_left_iff_composite L LJ R hR).2 hL

end HorizontalRectangle

end HomotopicalAlgebra.Projective.CommutativeSquare
