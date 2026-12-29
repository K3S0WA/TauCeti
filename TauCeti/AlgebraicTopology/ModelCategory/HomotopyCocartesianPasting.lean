/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPushout

/-!
# Weak equivalences and pasting for homotopy-cocartesian squares

This file proves ModelCategories §3.2.4 directly from cofibrant pushout resolutions,
two-out-of-three, and the homotopy-colimit resolution criteria. No later gluing result is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization
open CategoryTheory.Functor

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

private theorem spanColimConstAdjIsQuillen [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] :
    (colimConstAdj (J := WalkingSpan) (C := C)).IsQuillen := by
  let _ : IsRightQuillen (Functor.const WalkingSpan : C ⥤ (WalkingSpan ⥤ C)) := by
    refine { fibrations_le := ?_, trivialFibrations_le := ?_ }
    · intro X Y f hf
      change fibrations (WalkingSpan ⥤ C) _
      rw [Projective.fibrations_span_def]
      exact fun _ ↦ hf
    · intro X Y f hf
      change trivialFibrations (WalkingSpan ⥤ C) _
      rw [Projective.trivialFibrations_span_eq]
      exact fun _ ↦ hf
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  infer_instance

/-- The pushout square obtained from a span. -/
noncomputable abbrev pushoutSquare [HasColimitsOfShape WalkingSpan C]
    (F : WalkingSpan ⥤ C) : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj
    { X₁ := F.obj WalkingSpan.zero
      X₂ := F.obj WalkingSpan.right
      X₃ := F.obj WalkingSpan.left
      X₄ := colimit F
      f₁₂ := F.map WalkingSpan.Hom.snd
      f₁₃ := F.map WalkingSpan.Hom.fst
      f₂₄ := colimit.ι F WalkingSpan.right
      f₃₄ := colimit.ι F WalkingSpan.left
      fac := (IsPushout.of_isColimit_cocone (colimit.isColimit F)).w.symm }

lemma isCofibrantPushout_pushoutSquare [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] {F : WalkingSpan ⥤ C} (hF : IsCofibrant F) :
    IsCofibrantPushout (pushoutSquare F) := by
  let _ := spanColimConstAdjIsQuillen (C := C)
  have hR := (Projective.isCofibrant_span_iff F).1 hF
  have hpo := IsPushout.of_isColimit_cocone (colimit.isColimit F)
  refine
    { isPushout := hpo
      cofibrant₁ := hR.1.1
      cofibrant₂ := hR.1.2.2
      cofibrant₃ := hR.1.2.1
      cofibrant₄ := Quillen.isCofibrant_colimit hF
      cofibration₁₂ := hR.2.2
      cofibration₁₃ := hR.2.1
      cofibration₂₄ := ?_
      cofibration₃₄ := ?_ }
  · exact (cofibration_iff _).2
      (MorphismProperty.of_isPushout hpo.flip ((cofibration_iff _).1 hR.2.1))
  · exact (cofibration_iff _).2
      (MorphismProperty.of_isPushout hpo ((cofibration_iff _).1 hR.2.2))

/-- The map from the pushout square of a resolution of the nonterminal span. -/
noncomputable abbrev pushoutSquareMap [HasColimitsOfShape WalkingSpan C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    pushoutSquare F ⟶ S := by
  simp only [pushoutSquare]
  exact CategoryTheory.Arrow.homMk
    (CategoryTheory.Arrow.homMk (τ.app WalkingSpan.zero) (τ.app WalkingSpan.right)
      (τ.naturality WalkingSpan.Hom.snd).symm)
    (CategoryTheory.Arrow.homMk (τ.app WalkingSpan.left)
      (colimit.desc F ((Cocone.precompose τ).obj (cocone S)))
      (colimit.ι_desc ((Cocone.precompose τ).obj (cocone S)) WalkingSpan.left).symm)
    (by
      apply CategoryTheory.Arrow.hom_ext
      · exact (τ.naturality WalkingSpan.Hom.fst).symm
      · exact (colimit.ι_desc ((Cocone.precompose τ).obj (cocone S))
          WalkingSpan.right).symm)

/-- The actual map of pushout squares induced by a natural transformation of spans. -/
noncomputable abbrev pushoutSquareNatMap [HasColimitsOfShape WalkingSpan C]
    {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) : pushoutSquare S ⟶ pushoutSquare T := by
  simp only [pushoutSquare]
  exact CategoryTheory.Arrow.homMk
    (CategoryTheory.Arrow.homMk (φ.app WalkingSpan.zero) (φ.app WalkingSpan.right)
      (φ.naturality WalkingSpan.Hom.snd).symm)
    (CategoryTheory.Arrow.homMk (φ.app WalkingSpan.left) (colim.map φ)
      (colimit.ι_map φ WalkingSpan.left).symm)
    (by
      apply CategoryTheory.Arrow.hom_ext
      · exact (φ.naturality WalkingSpan.Hom.fst).symm
      · exact (colimit.ι_map φ WalkingSpan.right).symm)

/-- The terminal component of `pushoutSquareNatMap` is the actual induced colimit map. -/
lemma pushoutSquareNatMap_right_right [HasColimitsOfShape WalkingSpan C]
    {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    (pushoutSquareNatMap φ).right.right = colim.map φ := rfl

private lemma weakEquivalence_spanMap_of_components [ModelCategory C]
    {Q S : CommutativeSquare C} (φ : Q ⟶ S)
    (h₁ : WeakEquivalence φ.left.left) (h₂ : WeakEquivalence φ.left.right)
    (h₃ : WeakEquivalence φ.right.left) : WeakEquivalence (spanMap φ) := by
  rw [Projective.weakEquivalence_span_iff]
  rintro (_ | _ | _)
  · simpa [spanMap, spanHomMk] using h₁
  · simpa [spanMap, spanHomMk] using h₃
  · simpa [spanMap, spanHomMk] using h₂

/-- A square is homotopy cocartesian exactly when the terminal component of its explicit
cofibrant-pushout resolution is a weak equivalence. -/
theorem isHomotopyCocartesian_iff_pushoutSquareMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (hF : IsCofibrant F)
    (τ : F ⟶ span S) (hτ : WeakEquivalence τ) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S ↔
      WeakEquivalence (pushoutSquareMap τ).right.right := by
  let _ := spanColimConstAdjIsQuillen (C := C)
  change IsHomotopyColimitCocone (weakEquivalences C) L LJ (cocone S) ↔
    WeakEquivalence (colimit.desc F ((Cocone.precompose τ).obj (cocone S)))
  exact Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L LJ Projective.weakEquivalences_span_def τ hτ hF (cocone S)

private abbrev standardSpanResolution [ModelCategory C] (S : CommutativeSquare C) :=
  CofibrantObject.HoCat.resolutionObj (span S)

private noncomputable abbrev standardSpanResolutionMap [ModelCategory C]
    (S : CommutativeSquare C) : standardSpanResolution S ⟶ span S :=
  CofibrantObject.HoCat.pResolutionObj (span S)

private lemma weakEquivalence_standardSpanResolutionMap [ModelCategory C]
    (S : CommutativeSquare C) : WeakEquivalence (standardSpanResolutionMap S) := by
  dsimp [standardSpanResolutionMap]
  infer_instance

private lemma weakEquivalence_standardSpanResolutionMap_app [ModelCategory C]
    (S : CommutativeSquare C) (j : WalkingSpan) :
    WeakEquivalence ((standardSpanResolutionMap S).app j) :=
  (Projective.weakEquivalence_span_iff _).1
    (weakEquivalence_standardSpanResolutionMap S) j

/-- A square whose horizontal maps are weak equivalences is homotopy cocartesian. -/
theorem isHomotopyCocartesian_of_weakEquivalence_horizontal [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (h₁₂ : WeakEquivalence S.left.hom)
    (h₃₄ : WeakEquivalence S.right.hom) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S := by
  let F := standardSpanResolution S
  let τ := standardSpanResolutionMap S
  let φ : pushoutSquare F ⟶ S := pushoutSquareMap τ
  have hF : IsCofibrant F := by dsimp [F]; infer_instance
  have hQ := isCofibrantPushout_pushoutSquare hF
  have hτ := weakEquivalence_standardSpanResolutionMap_app S
  have h₁₂' : WeakEquivalence (F.map WalkingSpan.Hom.snd) := by
    rw [weakEquivalence_iff]
    apply (weakEquivalences C).of_postcomp _ _
      ((weakEquivalence_iff _).1 (hτ WalkingSpan.right))
    rw [τ.naturality]
    exact (weakEquivalences C).comp_mem _ _
      ((weakEquivalence_iff _).1 (hτ WalkingSpan.zero)) ((weakEquivalence_iff _).1 h₁₂)
  have h₃₄' : WeakEquivalence (colimit.ι F WalkingSpan.left) := by
    have ht : trivialCofibrations C (colimit.ι F WalkingSpan.left) :=
      MorphismProperty.of_isPushout hQ.isPushout
        ((mem_trivialCofibrations_iff _).2 ⟨hQ.cofibration₁₂, h₁₂'⟩)
    exact (weakEquivalence_iff _).2 ht.2
  apply (isHomotopyCocartesian_iff_pushoutSquareMap L LJ hF τ
    (weakEquivalence_standardSpanResolutionMap S)).2
  rw [weakEquivalence_iff]
  apply (weakEquivalences C).of_precomp (colimit.ι F WalkingSpan.left) _
    ((weakEquivalence_iff _).1 h₃₄')
  rw [show colimit.ι F WalkingSpan.left ≫ φ.right.right =
      τ.app WalkingSpan.left ≫ S.right.hom from φ.right.w.symm]
  exact (weakEquivalences C).comp_mem _ _
    ((weakEquivalence_iff _).1 (hτ WalkingSpan.left)) ((weakEquivalence_iff _).1 h₃₄)

/-- A square whose vertical maps are weak equivalences is homotopy cocartesian. -/
theorem isHomotopyCocartesian_of_weakEquivalence_vertical [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (h₁₃ : WeakEquivalence S.hom.left)
    (h₂₄ : WeakEquivalence S.hom.right) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S := by
  apply (isHomotopyCocartesian_transpose_iff L LJ S).2
  exact isHomotopyCocartesian_of_weakEquivalence_horizontal L LJ h₁₃ h₂₄

/-- In a homotopy-cocartesian square, weakness of the top map implies weakness of the bottom. -/
theorem weakEquivalence_bottom_of_isHomotopyCocartesian [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S)
    (h₁₂ : WeakEquivalence S.left.hom) : WeakEquivalence S.right.hom := by
  let F := standardSpanResolution S
  let τ := standardSpanResolutionMap S
  let φ : pushoutSquare F ⟶ S := pushoutSquareMap τ
  have hF : IsCofibrant F := by dsimp [F]; infer_instance
  have hQ := isCofibrantPushout_pushoutSquare hF
  have hτ := weakEquivalence_standardSpanResolutionMap_app S
  have h₃ : WeakEquivalence φ.right.left := by
    change WeakEquivalence ((standardSpanResolutionMap S).app WalkingSpan.left)
    exact weakEquivalence_standardSpanResolutionMap_app S WalkingSpan.left
  have h₄ : WeakEquivalence φ.right.right :=
    (isHomotopyCocartesian_iff_pushoutSquareMap L LJ hF τ
      (weakEquivalence_standardSpanResolutionMap S)).1 hS
  have h₁₂' : WeakEquivalence (F.map WalkingSpan.Hom.snd) := by
    rw [weakEquivalence_iff]
    apply (weakEquivalences C).of_postcomp _ _
      ((weakEquivalence_iff _).1 (hτ WalkingSpan.right))
    rw [τ.naturality]
    exact (weakEquivalences C).comp_mem _ _
      ((weakEquivalence_iff _).1 (hτ WalkingSpan.zero)) ((weakEquivalence_iff _).1 h₁₂)
  have h₃₄' : WeakEquivalence (colimit.ι F WalkingSpan.left) := by
    have ht : trivialCofibrations C (colimit.ι F WalkingSpan.left) :=
      MorphismProperty.of_isPushout hQ.isPushout
        ((mem_trivialCofibrations_iff _).2 ⟨hQ.cofibration₁₂, h₁₂'⟩)
    exact (weakEquivalence_iff _).2 ht.2
  rw [weakEquivalence_iff]
  apply (weakEquivalences C).of_precomp φ.right.left _ ((weakEquivalence_iff _).1 h₃)
  rw [φ.right.w]
  exact (weakEquivalences C).comp_mem _ _
    ((weakEquivalence_iff _).1 h₃₄') ((weakEquivalence_iff _).1 h₄)

/-- In a homotopy-cocartesian square, weakness of the left map implies weakness of the right. -/
theorem weakEquivalence_right_of_isHomotopyCocartesian [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S)
    (h₁₃ : WeakEquivalence S.hom.left) : WeakEquivalence S.hom.right := by
  exact weakEquivalence_bottom_of_isHomotopyCocartesian L LJ
    ((isHomotopyCocartesian_transpose_iff L LJ S).1 hS) h₁₃

@[reassoc]
lemma pushoutSquareMap_fac_left [HasColimitsOfShape WalkingSpan C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (pushoutSquare F).hom.left ≫ (pushoutSquareMap τ).right.left =
      τ.app WalkingSpan.zero ≫ S.hom.left :=
  (congrArg (fun k : (pushoutSquare F).left ⟶ S.right ↦ k.left)
    (pushoutSquareMap τ).w).symm

@[reassoc]
lemma pushoutSquareMap_fac_right [HasColimitsOfShape WalkingSpan C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (pushoutSquare F).hom.right ≫ (pushoutSquareMap τ).right.right =
      τ.app WalkingSpan.right ≫ S.hom.right :=
  (congrArg (fun k : (pushoutSquare F).left ⟶ S.right ↦ k.right)
    (pushoutSquareMap τ).w).symm

@[reassoc]
lemma pushoutSquareMap_fac_top [HasColimitsOfShape WalkingSpan C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (pushoutSquare F).left.hom ≫ τ.app WalkingSpan.right =
      τ.app WalkingSpan.zero ≫ S.left.hom :=
  (pushoutSquareMap τ).left.w.symm

@[reassoc]
lemma pushoutSquareMap_fac_bottom [HasColimitsOfShape WalkingSpan C]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S) :
    (pushoutSquare F).right.hom ≫ (pushoutSquareMap τ).right.right =
      τ.app WalkingSpan.left ≫ S.right.hom :=
  (pushoutSquareMap τ).right.w.symm

/-- Six objects and seven maps forming two horizontally adjacent commutative squares. -/
structure HorizontalRectangle (C : Type u) [Category.{v} C] where
  /-- The initial corner. -/
  X₁ : C
  /-- The top corner shared by the two squares. -/
  X₂ : C
  /-- The top-right corner. -/
  X₃ : C
  /-- The bottom-left corner. -/
  X₄ : C
  /-- The bottom corner shared by the two squares. -/
  X₅ : C
  /-- The terminal corner. -/
  X₆ : C
  /-- The top map of the left square. -/
  f₁₂ : X₁ ⟶ X₂
  /-- The top map of the right square. -/
  f₂₃ : X₂ ⟶ X₃
  /-- The left map of the left square. -/
  f₁₄ : X₁ ⟶ X₄
  /-- The shared vertical map. -/
  f₂₅ : X₂ ⟶ X₅
  /-- The right map of the right square. -/
  f₃₆ : X₃ ⟶ X₆
  /-- The bottom map of the left square. -/
  f₄₅ : X₄ ⟶ X₅
  /-- The bottom map of the right square. -/
  f₅₆ : X₅ ⟶ X₆
  leftFac : f₁₂ ≫ f₂₅ = f₁₄ ≫ f₄₅
  rightFac : f₂₃ ≫ f₃₆ = f₂₅ ≫ f₅₆

namespace HorizontalRectangle

variable {C : Type u} [Category.{v} C]

/-- The left square of a horizontal rectangle. -/
abbrev leftSquare (R : HorizontalRectangle C) : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj
    { X₁ := R.X₁, X₂ := R.X₂, X₃ := R.X₄, X₄ := R.X₅
      f₁₂ := R.f₁₂, f₁₃ := R.f₁₄, f₂₄ := R.f₂₅, f₃₄ := R.f₄₅
      fac := R.leftFac }

/-- The right square of a horizontal rectangle. -/
abbrev rightSquare (R : HorizontalRectangle C) : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj
    { X₁ := R.X₂, X₂ := R.X₃, X₃ := R.X₅, X₄ := R.X₆
      f₁₂ := R.f₂₃, f₁₃ := R.f₂₅, f₂₄ := R.f₃₆, f₃₄ := R.f₅₆
      fac := R.rightFac }

/-- The outer rectangle obtained by composing the horizontal edges, as a bundled square. -/
abbrev outerSquare (R : HorizontalRectangle C) : Square C :=
  { X₁ := R.X₁, X₂ := R.X₃, X₃ := R.X₄, X₄ := R.X₆
    f₁₂ := R.f₁₂ ≫ R.f₂₃, f₁₃ := R.f₁₄
    f₂₄ := R.f₃₆, f₃₄ := R.f₄₅ ≫ R.f₅₆
    fac := by
      calc
        (R.f₁₂ ≫ R.f₂₃) ≫ R.f₃₆ =
          R.f₁₂ ≫ R.f₂₃ ≫ R.f₃₆ := Category.assoc _ _ _
        _ = R.f₁₂ ≫ R.f₂₅ ≫ R.f₅₆ := by rw [R.rightFac]
        _ = (R.f₁₂ ≫ R.f₂₅) ≫ R.f₅₆ := (Category.assoc _ _ _).symm
        _ = (R.f₁₄ ≫ R.f₄₅) ≫ R.f₅₆ := by rw [R.leftFac]
        _ = R.f₁₄ ≫ R.f₄₅ ≫ R.f₅₆ := Category.assoc _ _ _ }

/-- The outer rectangle obtained by composing the horizontal edges. -/
abbrev compositeSquare (R : HorizontalRectangle C) : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj (outerSquare R)

/-- The left explicit cofibrant-pushout resolution of a horizontal rectangle. -/
noncomputable abbrev leftResolutionSquare [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :=
  pushoutSquare (CofibrantObject.HoCat.resolutionObj (span (leftSquare R)))

/-- The left explicit resolution map of a horizontal rectangle. -/
noncomputable abbrev leftResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    leftResolutionSquare R ⟶ leftSquare R :=
  pushoutSquareMap (CofibrantObject.HoCat.pResolutionObj (span (leftSquare R)))

/-- The factorization used to resolve the right square over the left resolution. -/
noncomputable abbrev horizontalFactorization [ModelCategory C] (R : HorizontalRectangle C) :=
  MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C)
    ((CofibrantObject.HoCat.pResolutionObj (span (leftSquare R))).app
      WalkingSpan.right ≫ R.f₂₃)

/-- The resolved span of the right square, with its left edge in the left pushout. -/
noncomputable abbrev rightResolutionSpan [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) : WalkingSpan ⥤ C :=
  Limits.span (leftResolutionSquare R).hom.right (horizontalFactorization R).i

/-- The resolved span of the outer rectangle. -/
noncomputable abbrev rectangleResolutionSpan [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) : WalkingSpan ⥤ C :=
  Limits.span (leftResolutionSquare R).hom.left
    ((leftResolutionSquare R).left.hom ≫ (horizontalFactorization R).i)

lemma isCofibrant_rightResolutionSpan [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    IsCofibrant (rightResolutionSpan R) := by
  have hP := isCofibrantPushout_pushoutSquare
    (show IsCofibrant (CofibrantObject.HoCat.resolutionObj
      (span (leftSquare R))) from inferInstance)
  let _ : Cofibration (horizontalFactorization R).i :=
    (cofibration_iff _).2 (horizontalFactorization R).hi
  have hZ : IsCofibrant (horizontalFactorization R).Z := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to (horizontalFactorization R).Z)
      (initial.to (leftResolutionSquare R).left.right ≫ (horizontalFactorization R).i)]
    exact (cofibration_iff _).2 ((cofibrations C).comp_mem _ _
      ((cofibration_iff _).1 ((isCofibrant_iff _).1 hP.cofibrant₂))
      (horizontalFactorization R).hi)
  rw [Projective.isCofibrant_span_iff]
  exact ⟨⟨hP.cofibrant₂, hP.cofibrant₄, hZ⟩,
    hP.cofibration₂₄, (cofibration_iff _).2 (horizontalFactorization R).hi⟩

lemma isCofibrant_rectangleResolutionSpan [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    IsCofibrant (rectangleResolutionSpan R) := by
  have hP := isCofibrantPushout_pushoutSquare
    (show IsCofibrant (CofibrantObject.HoCat.resolutionObj
      (span (leftSquare R))) from inferInstance)
  let _ : Cofibration (horizontalFactorization R).i :=
    (cofibration_iff _).2 (horizontalFactorization R).hi
  have hZ : IsCofibrant (horizontalFactorization R).Z := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to (horizontalFactorization R).Z)
      (initial.to (leftResolutionSquare R).left.right ≫ (horizontalFactorization R).i)]
    exact (cofibration_iff _).2 ((cofibrations C).comp_mem _ _
      ((cofibration_iff _).1 ((isCofibrant_iff _).1 hP.cofibrant₂))
      (horizontalFactorization R).hi)
  rw [Projective.isCofibrant_span_iff]
  refine ⟨⟨hP.cofibrant₁, hP.cofibrant₃, hZ⟩,
    hP.cofibration₁₃, (cofibration_iff _).2 ?_⟩
  exact (cofibrations C).comp_mem _ _ ((cofibration_iff _).1 hP.cofibration₁₂)
    (horizontalFactorization R).hi

/-- The weak-equivalence resolution of the right square over the left resolution. -/
noncomputable abbrev rightResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    rightResolutionSpan R ⟶ span (rightSquare R) :=
  spanHomMk ((CofibrantObject.HoCat.pResolutionObj (span (leftSquare R))).app WalkingSpan.right)
    (leftResolutionMap R).right.right (horizontalFactorization R).p
    (pushoutSquareMap_fac_right _) (horizontalFactorization R).fac

/-- The weak-equivalence resolution of the outer rectangle. -/
noncomputable abbrev rectangleResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    rectangleResolutionSpan R ⟶ span (compositeSquare R) :=
  spanHomMk ((CofibrantObject.HoCat.pResolutionObj (span (leftSquare R))).app WalkingSpan.zero)
    ((CofibrantObject.HoCat.pResolutionObj (span (leftSquare R))).app WalkingSpan.left)
    (horizontalFactorization R).p (pushoutSquareMap_fac_left _) (by
      with_unfolding_all exact
        (Category.assoc _ _ _).trans <|
        (congrArg (fun k ↦ (leftResolutionSquare R).left.hom ≫ k)
          (horizontalFactorization R).fac).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (fun k ↦ k ≫ R.f₂₃) (pushoutSquareMap_fac_top
          (CofibrantObject.HoCat.pResolutionObj (span (leftSquare R))))).trans <|
        (Category.assoc _ _ _))

lemma weakEquivalence_rectangleResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    WeakEquivalence (rectangleResolutionMap R) := by
  rw [Projective.weakEquivalence_span_iff]
  rintro (_ | _ | _)
  · exact weakEquivalence_standardSpanResolutionMap_app (leftSquare R) WalkingSpan.zero
  · exact weakEquivalence_standardSpanResolutionMap_app (leftSquare R) WalkingSpan.left
  · exact (weakEquivalence_iff _).2 (horizontalFactorization R).hp.2

lemma weakEquivalence_rightResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hL : IsHomotopyCocartesian (weakEquivalences C) L LJ (leftSquare R)) :
    WeakEquivalence (rightResolutionMap R) := by
  have h₄ := (isHomotopyCocartesian_iff_pushoutSquareMap L LJ
    (show IsCofibrant (CofibrantObject.HoCat.resolutionObj
      (span (leftSquare R))) from inferInstance)
    (CofibrantObject.HoCat.pResolutionObj (span (leftSquare R)))
    (show WeakEquivalence (CofibrantObject.HoCat.pResolutionObj
      (span (leftSquare R))) from inferInstance)).1 hL
  rw [Projective.weakEquivalence_span_iff]
  rintro (_ | _ | _)
  · exact weakEquivalence_standardSpanResolutionMap_app (leftSquare R) WalkingSpan.right
  · exact h₄
  · exact (weakEquivalence_iff _).2 (horizontalFactorization R).hp.2

/-- The right explicit cofibrant-pushout resolution. -/
noncomputable abbrev rightResolutionSquare [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :=
  pushoutSquare (rightResolutionSpan R)

/-- The terminal map of the left explicit resolution. -/
noncomputable abbrev leftTerminalMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit (CofibrantObject.HoCat.resolutionObj (span (leftSquare R))) ⟶ R.X₅ :=
  colimit.desc _ ((Cocone.precompose
    (CofibrantObject.HoCat.pResolutionObj (span (leftSquare R)))).obj (cocone (leftSquare R)))

/-- The terminal map of the right explicit resolution. -/
noncomputable abbrev rightTerminalMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit (rightResolutionSpan R) ⟶ R.X₆ :=
  colimit.desc _ ((Cocone.precompose (rightResolutionMap R)).obj (cocone (rightSquare R)))

/-- The terminal map of the outer explicit resolution. -/
noncomputable abbrev outerTerminalMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit (rectangleResolutionSpan R) ⟶ R.X₆ :=
  colimit.desc _ ((Cocone.precompose (rectangleResolutionMap R)).obj (cocone (compositeSquare R)))

@[reassoc]
lemma leftTerminalMap_bottom [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit.ι (CofibrantObject.HoCat.resolutionObj (span (leftSquare R))) WalkingSpan.left ≫
      leftTerminalMap R =
      ((CofibrantObject.HoCat.pResolutionObj (span (leftSquare R))).app
        WalkingSpan.left) ≫ R.f₄₅ := by
  with_unfolding_all exact pushoutSquareMap_fac_bottom _

@[reassoc]
lemma rightTerminalMap_left [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit.ι (rightResolutionSpan R) WalkingSpan.left ≫ rightTerminalMap R =
      (leftResolutionMap R).right.right ≫ R.f₅₆ := by
  with_unfolding_all exact pushoutSquareMap_fac_bottom _

@[reassoc]
lemma rightTerminalMap_right [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit.ι (rightResolutionSpan R) WalkingSpan.right ≫ rightTerminalMap R =
      (horizontalFactorization R).p ≫ R.f₃₆ := by
  with_unfolding_all exact pushoutSquareMap_fac_right _

/-- The cocone obtained by pasting the left and right pushout resolutions. -/
noncomputable abbrev rectanglePasteCocone [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    PushoutCocone (leftResolutionSquare R).hom.left
      ((leftResolutionSquare R).left.hom ≫ (horizontalFactorization R).i) :=
  PushoutCocone.pasteHoriz (cocone (leftResolutionSquare R))
    (cocone (rightResolutionSquare R)) rfl

/-- The pasted resolution cocone is colimiting, by ordinary pushout pasting. -/
noncomputable def rectanglePasteIsColimit [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    IsColimit (F := rectangleResolutionSpan R) (rectanglePasteCocone R) := by
  have hP := isCofibrantPushout_pushoutSquare
    (show IsCofibrant (CofibrantObject.HoCat.resolutionObj (span (leftSquare R))) from
      inferInstance)
  have hQ := isCofibrantPushout_pushoutSquare (isCofibrant_rightResolutionSpan R)
  with_unfolding_all
    exact pasteHorizIsPushout rfl hP.isPushout.isColimit hQ.isPushout.isColimit

/-- The canonical isomorphism from the outer chosen colimit to the pasted pushout. -/
noncomputable def rectangleResolutionIso [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit (rectangleResolutionSpan R) ≅ colimit (rightResolutionSpan R) := by
  with_unfolding_all
    exact (colimit.isColimit (rectangleResolutionSpan R)).coconePointUniqueUpToIso
      (rectanglePasteIsColimit R)

private lemma rectanglePaste_desc [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    (rectanglePasteIsColimit R).desc
      ((Cocone.precompose (rectangleResolutionMap R)).obj (cocone (compositeSquare R))) =
      rightTerminalMap R := by
  apply PushoutCocone.IsColimit.hom_ext (rectanglePasteIsColimit R)
  · rw [IsColimit.fac]
    with_unfolding_all
      change ((CofibrantObject.HoCat.pResolutionObj (span (leftSquare R))).app
        WalkingSpan.left) ≫ (R.f₄₅ ≫ R.f₅₆) =
        (colimit.ι (CofibrantObject.HoCat.resolutionObj (span (leftSquare R)))
          WalkingSpan.left ≫ colimit.ι (rightResolutionSpan R) WalkingSpan.left) ≫
        rightTerminalMap R
      exact (Category.assoc _ _ _).symm.trans <|
        (congrArg (fun k ↦ k ≫ R.f₅₆) (leftTerminalMap_bottom R).symm).trans <|
        (Category.assoc _ _ _).trans <|
        (congrArg (fun k ↦ colimit.ι
          (CofibrantObject.HoCat.resolutionObj (span (leftSquare R))) WalkingSpan.left ≫ k)
          (rightTerminalMap_left R).symm).trans <|
        (Category.assoc _ _ _).symm
  · rw [IsColimit.fac]
    with_unfolding_all exact (rightTerminalMap_right R).symm

/-- The outer terminal map is the pasted-colimit isomorphism followed by the right terminal map. -/
lemma rectangleResolution_terminal [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    outerTerminalMap R = (rectangleResolutionIso R).hom ≫ rightTerminalMap R := by
  with_unfolding_all
    have h₁ : outerTerminalMap R = (rectangleResolutionIso R).hom ≫
        (rectanglePasteIsColimit R).desc
        ((Cocone.precompose (rectangleResolutionMap R)).obj (cocone (compositeSquare R))) :=
      (IsColimit.coconePointUniqueUpToIso_hom_desc
        (colimit.isColimit (rectangleResolutionSpan R)) (rectanglePasteIsColimit R)
        (r := (Cocone.precompose (rectangleResolutionMap R)).obj
          (cocone (compositeSquare R)))).symm
    have h₂ : (rectangleResolutionIso R).hom ≫ (rectanglePasteIsColimit R).desc
        ((Cocone.precompose (rectangleResolutionMap R)).obj (cocone (compositeSquare R))) =
        (rectangleResolutionIso R).hom ≫ rightTerminalMap R :=
      congrArg (fun k ↦ (rectangleResolutionIso R).hom ≫ k) (rectanglePaste_desc R)
    exact h₁.trans h₂

lemma weakEquivalence_rectangleResolution_terminal_iff [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    WeakEquivalence (outerTerminalMap R) ↔ WeakEquivalence (rightTerminalMap R) := by
  rw [rectangleResolution_terminal]
  simp only [weakEquivalence_iff]
  exact (weakEquivalences C).precomp_iff (rectangleResolutionIso R).hom _
    ((weakEquivalences C).of_isIso _)

/-- The full horizontal pasting law: with the left square homotopy cocartesian, the right
square is homotopy cocartesian exactly when the outer rectangle is. -/
theorem isHomotopyCocartesian_right_iff_composite [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hL : IsHomotopyCocartesian (weakEquivalences C) L LJ (leftSquare R)) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (rightSquare R) ↔
      IsHomotopyCocartesian (weakEquivalences C) L LJ (compositeSquare R) := by
  rw [isHomotopyCocartesian_iff_pushoutSquareMap L LJ (isCofibrant_rightResolutionSpan R)
    (rightResolutionMap R) (weakEquivalence_rightResolutionMap L LJ R hL)]
  rw [isHomotopyCocartesian_iff_pushoutSquareMap L LJ (isCofibrant_rectangleResolutionSpan R)
    (rectangleResolutionMap R) (weakEquivalence_rectangleResolutionMap R)]
  exact (weakEquivalence_rectangleResolution_terminal_iff R).symm

/-- Pasting homotopy-cocartesian squares horizontally. -/
theorem isHomotopyCocartesian_composite_of_right [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hL : IsHomotopyCocartesian (weakEquivalences C) L LJ (leftSquare R))
    (hR : IsHomotopyCocartesian (weakEquivalences C) L LJ (rightSquare R)) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (compositeSquare R) :=
  (isHomotopyCocartesian_right_iff_composite L LJ R hL).1 hR

/-- Cancelling the left square in horizontal pasting. -/
theorem isHomotopyCocartesian_right_of_composite [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hL : IsHomotopyCocartesian (weakEquivalences C) L LJ (leftSquare R))
    (hR : IsHomotopyCocartesian (weakEquivalences C) L LJ (compositeSquare R)) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (rightSquare R) :=
  (isHomotopyCocartesian_right_iff_composite L LJ R hL).2 hR

end HorizontalRectangle

end HomotopicalAlgebra.Projective.CommutativeSquare
