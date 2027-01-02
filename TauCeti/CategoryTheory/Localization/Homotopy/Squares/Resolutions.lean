/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.Homotopy.Squares.Basic
public import TauCeti.AlgebraicTopology.ModelCategory.DerivedColimits
public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Span
public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Square
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Resolutions and weak-equivalence laws for homotopy-cocartesian squares

Parallel weak equivalences force a square to be homotopy cocartesian, with cancellation and a
horizontal pasting law. Cofibrant pushout squares are homotopy cocartesian, every
homotopy-cocartesian square has a weak-equivalence resolution by one, and the corresponding
characterization by an isomorphism in a localized category of squares holds.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge Studies in Advanced
  Mathematics 180, Cambridge University Press, 2019, Examples 2.3.21 and 2.3.23,
  Remark 2.3.24, and Propositions 2.3.25 and 2.3.26.
-/

public section

noncomputable section

namespace CategoryTheory.Square

open CategoryTheory Category Limits Localization

universe v u vD uD vDJ uDJ

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- Homotopy-cocartesianness of a square in the flipped-span convention used in the resolution
arguments below. -/
private abbrev IsHomotopyCocartesianFlipped (W : MorphismProperty C) (L : C ⥤ D)
    [L.IsLocalization W]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory WalkingSpan)]
    (S : Square C) : Prop :=
  IsHomotopyCocartesian W L LJ S.flip

end CategoryTheory.Square

namespace CategoryTheory.Square

open scoped HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
  {DS : Type uDS} [Category.{vDS} DS]

/-- A pushout square whose sides are cofibrations between cofibrant objects. -/
structure IsCofibrantPushout (S : Square C) [ModelCategory C] : Prop where
  isPushout : IsPushout S.f₁₃ S.f₁₂ S.f₃₄ S.f₂₄
  cofibrant₁ : IsCofibrant S.X₁
  cofibrant₂ : IsCofibrant S.X₂
  cofibrant₃ : IsCofibrant S.X₃
  cofibrant₄ : IsCofibrant S.X₄
  cofibration₁₂ : Cofibration S.f₁₂
  cofibration₁₃ : Cofibration S.f₁₃
  cofibration₂₄ : Cofibration S.f₂₄
  cofibration₃₄ : Cofibration S.f₃₄

/-- The nonterminal span of a cofibrant pushout square is projectively cofibrant. -/
lemma IsCofibrantPushout.isCofibrant_span [ModelCategory C] {S : Square C}
    (h : IsCofibrantPushout S) : IsCofibrant (span S.f₁₃ S.f₁₂) := by
  rw [Projective.isCofibrant_span_iff]
  exact ⟨⟨h.cofibrant₁, h.cofibrant₃, h.cofibrant₂⟩,
    h.cofibration₁₃, h.cofibration₁₂⟩

private theorem isRightQuillen_constSpan [ModelCategory C] :
    IsRightQuillen (Functor.const WalkingSpan : C ⥤ (WalkingSpan ⥤ C)) := by
  apply IsRightQuillen.of
  · intro X Y f hf
    -- The projective fibration class is levelwise by definition.
    change fibrations (WalkingSpan ⥤ C) _
    rw [Projective.fibrations_functor_def]
    exact fun _ ↦ hf
  · intro X Y f hf
    -- The projective trivial-fibration class is also levelwise by definition.
    change trivialFibrations (WalkingSpan ⥤ C) _
    rw [Projective.trivialFibrations_functor_eq]
    exact fun _ ↦ hf

private theorem colimConstAdjSpanIsQuillen [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] :
    (colimConstAdj (J := WalkingSpan) (C := C)).IsQuillen := by
  let _ := isRightQuillen_constSpan (C := C)
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  infer_instance

private theorem isHomotopyColimitCocone_of_isColimit_span [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {F : WalkingSpan ⥤ C} (hF : IsCofibrant F) (c : Cocone F) (hc : IsColimit c) :
    IsHomotopyColimitCocone (weakEquivalences C) L LJ c := by
  let _ := colimConstAdjSpanIsQuillen (C := C)
  apply (Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L LJ Projective.weakEquivalences_functor_def (𝟙 F) inferInstance hF c).2
  have hq : colimit.desc F ((Cocone.precompose (𝟙 F)).obj c) =
      ((colimit.isColimit F).coconePointUniqueUpToIso hc).hom := by
    apply colimit.hom_ext
    intro j
    simp
  rw [hq, weakEquivalence_iff]
  exact (weakEquivalences C).of_isIso _

private theorem isHomotopyCocartesianFlipped_of_isColimit [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (hc : IsColimit (S.flip.pushoutCocone))
    (hS : IsCofibrant (span S.f₁₃ S.f₁₂)) :
    IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ S :=
  isHomotopyColimitCocone_of_isColimit_span L LJ hS (S.flip.pushoutCocone) hc

private theorem IsCofibrantPushout.isHomotopyCocartesianFlipped [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (h : IsCofibrantPushout S) :
    IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ S :=
  isHomotopyCocartesianFlipped_of_isColimit L LJ h.isPushout.isColimit h.isCofibrant_span

private abbrev standardSpanResolution [ModelCategory C] (S : Square C) :=
  CofibrantObject.HoCat.resolutionObj (span S.f₁₃ S.f₁₂)

private noncomputable abbrev resolvedSpan [ModelCategory C] (S : Square C) :
    WalkingSpan ⥤ C :=
  Limits.span ((standardSpanResolution S).map WalkingSpan.Hom.fst)
    ((standardSpanResolution S).map WalkingSpan.Hom.snd)

private noncomputable abbrev resolvedSpanMap [ModelCategory C] (S : Square C) :
    resolvedSpan S ⟶ span S.f₁₃ S.f₁₂ :=
  (diagramIsoSpan (standardSpanResolution S)).inv ≫
    CofibrantObject.HoCat.pResolutionObj (span S.f₁₃ S.f₁₂)

private lemma resolvedSpan_isCofibrant [ModelCategory C] (S : Square C) :
    IsCofibrant (resolvedSpan S) := by
  rw [Projective.isCofibrant_span_iff]
  exact (Projective.isCofibrant_span_iff (standardSpanResolution S)).1 inferInstance

private lemma weakEquivalence_resolvedSpanMap [ModelCategory C] (S : Square C) :
    WeakEquivalence (resolvedSpanMap S) := by
  -- The resolution map is the span isomorphism followed by the standard resolution.
  change WeakEquivalence ((diagramIsoSpan (standardSpanResolution S)).inv ≫
    CofibrantObject.HoCat.pResolutionObj (span S.f₁₃ S.f₁₂))
  infer_instance

private noncomputable abbrev pushoutResolution [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (S : Square C) : Square C :=
  { X₁ := (standardSpanResolution S).obj WalkingSpan.zero
      X₂ := (standardSpanResolution S).obj WalkingSpan.right
      X₃ := (standardSpanResolution S).obj WalkingSpan.left
      X₄ := colimit (resolvedSpan S)
      f₁₂ := (standardSpanResolution S).map WalkingSpan.Hom.snd
      f₁₃ := (standardSpanResolution S).map WalkingSpan.Hom.fst
      f₂₄ := colimit.ι (resolvedSpan S) WalkingSpan.right
      f₃₄ := colimit.ι (resolvedSpan S) WalkingSpan.left
      fac := (IsPushout.of_isColimit_cocone (colimit.isColimit (resolvedSpan S))).w.symm }

private lemma pushoutResolution_isCofibrantPushout [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (S : Square C) :
    IsCofibrantPushout (pushoutResolution S) := by
  simp only [pushoutResolution]
  have hR := (Projective.isCofibrant_span_iff (standardSpanResolution S)).1 inferInstance
  have hpo := IsPushout.of_isColimit_cocone (colimit.isColimit (resolvedSpan S))
  let _ := colimConstAdjSpanIsQuillen (C := C)
  refine
    { isPushout := hpo
      cofibrant₁ := hR.1.1
      cofibrant₂ := hR.1.2.2
      cofibrant₃ := hR.1.2.1
      cofibrant₄ := Quillen.isCofibrant_colimit (resolvedSpan_isCofibrant S)
      cofibration₁₂ := hR.2.2
      cofibration₁₃ := hR.2.1
      cofibration₂₄ := ?_
      cofibration₃₄ := ?_ }
  · exact (cofibration_iff _).2
      (MorphismProperty.of_isPushout hpo.flip ((cofibration_iff _).1 hR.2.1))
  · exact (cofibration_iff _).2
      (MorphismProperty.of_isPushout hpo ((cofibration_iff _).1 hR.2.2))

private noncomputable abbrev resolutionColimitMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (S : Square C) :
    colimit (resolvedSpan S) ⟶ S.X₄ :=
  colimit.desc (resolvedSpan S) ((Cocone.precompose (resolvedSpanMap S)).obj (S.flip.pushoutCocone))

private noncomputable abbrev pushoutResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (S : Square C) :
    pushoutResolution S ⟶ S where
  τ₁ := (resolvedSpanMap S).app WalkingSpan.zero
  τ₂ := (resolvedSpanMap S).app WalkingSpan.right
  τ₃ := (resolvedSpanMap S).app WalkingSpan.left
  τ₄ := resolutionColimitMap S
  comm₁₂ := (resolvedSpanMap S).naturality WalkingSpan.Hom.snd
  comm₁₃ := (resolvedSpanMap S).naturality WalkingSpan.Hom.fst
  comm₂₄ := colimit.ι_desc ((Cocone.precompose (resolvedSpanMap S)).obj S.flip.pushoutCocone)
    WalkingSpan.right
  comm₃₄ := colimit.ι_desc ((Cocone.precompose (resolvedSpanMap S)).obj S.flip.pushoutCocone)
    WalkingSpan.left

private lemma weakEquivalence_resolutionColimitMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (hS : IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ S) :
    WeakEquivalence (resolutionColimitMap S) := by
  let _ := colimConstAdjSpanIsQuillen (C := C)
  exact (Quillen.isHomotopyColimitCocone_iff_forall_cofibrant_resolution
    L LJ Projective.weakEquivalences_functor_def (S.flip.pushoutCocone)).1 hS (resolvedSpanMap S)
    (resolvedSpan_isCofibrant S) (weakEquivalence_resolvedSpanMap S)

private lemma weakEquivalence_pushoutResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (hS : IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ S) :
    WeakEquivalence (pushoutResolutionMap S) := by
  rw [Projective.weakEquivalence_square_iff]
  simp only [pushoutResolutionMap]
  have hρ := (Projective.weakEquivalence_functor_iff (resolvedSpanMap S)).1
    (weakEquivalence_resolvedSpanMap S)
  exact ⟨⟨hρ WalkingSpan.zero, hρ WalkingSpan.right⟩, hρ WalkingSpan.left,
    weakEquivalence_resolutionColimitMap L LJ hS⟩

/-- A homotopy-cocartesian square has an actual weak-equivalence resolution by a cofibrant
pushout square. -/
private theorem exists_cofibrantPushout_weakEquivalence_flipped [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (hS : IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ S) :
    ∃ P : Square C, IsCofibrantPushout P ∧ ∃ φ : P ⟶ S, WeakEquivalence φ :=
  ⟨pushoutResolution S, pushoutResolution_isCofibrantPushout S,
    pushoutResolutionMap S, weakEquivalence_pushoutResolutionMap L LJ hS⟩

/-- A cofibrant pushout square is projectively cofibrant in the model structure on squares. -/
lemma IsCofibrantPushout.isCofibrant_projective [ModelCategory C]
    {S : Square C} (h : IsCofibrantPushout S) : IsCofibrant S := by
  rw [Projective.isCofibrant_square_iff]
  have hi : (pushout.desc S.f₃₄ S.f₂₄ S.fac.symm :
      pushout S.f₁₃ S.f₁₂ ⟶ S.X₄) = h.isPushout.isoPushout.inv := by
    apply pushout.hom_ext <;> simp
  exact ⟨⟨h.cofibrant₁, h.cofibration₁₃⟩,
    h.cofibration₁₂, hi ▸ (cofibrations C).of_isIso _⟩

end CategoryTheory.Square

namespace CategoryTheory.Square

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

private noncomputable abbrev pushoutSquare [HasColimitsOfShape WalkingSpan C]
    (F : WalkingSpan ⥤ C) : Square C :=
  { X₁ := F.obj WalkingSpan.zero
      X₂ := F.obj WalkingSpan.right
      X₃ := F.obj WalkingSpan.left
      X₄ := colimit F
      f₁₂ := F.map WalkingSpan.Hom.snd
      f₁₃ := F.map WalkingSpan.Hom.fst
      f₂₄ := colimit.ι F WalkingSpan.right
      f₃₄ := colimit.ι F WalkingSpan.left
      fac := (IsPushout.of_isColimit_cocone (colimit.isColimit F)).w.symm }

private lemma isCofibrantPushout_pushoutSquare [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] {F : WalkingSpan ⥤ C} (hF : IsCofibrant F) :
    IsCofibrantPushout (pushoutSquare F) := by
  let _ := colimConstAdjSpanIsQuillen (C := C)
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

private noncomputable abbrev pushoutSquareMap [HasColimitsOfShape WalkingSpan C]
    {S : Square C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S.f₁₃ S.f₁₂) :
    pushoutSquare F ⟶ S where
  τ₁ := τ.app WalkingSpan.zero
  τ₂ := τ.app WalkingSpan.right
  τ₃ := τ.app WalkingSpan.left
  τ₄ := colimit.desc F ((Cocone.precompose τ).obj S.flip.pushoutCocone)
  comm₁₂ := τ.naturality WalkingSpan.Hom.snd
  comm₁₃ := τ.naturality WalkingSpan.Hom.fst
  comm₂₄ := colimit.ι_desc ((Cocone.precompose τ).obj S.flip.pushoutCocone) WalkingSpan.right
  comm₃₄ := colimit.ι_desc ((Cocone.precompose τ).obj S.flip.pushoutCocone) WalkingSpan.left

/-- A square is homotopy cocartesian exactly when the terminal component of its explicit
cofibrant-pushout resolution is a weak equivalence. -/
private theorem isHomotopyCocartesianFlipped_iff_pushoutSquareMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} {F : WalkingSpan ⥤ C} (hF : IsCofibrant F)
    (τ : F ⟶ span S.f₁₃ S.f₁₂) (hτ : WeakEquivalence τ) :
    IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ S ↔
      WeakEquivalence (pushoutSquareMap τ).τ₄ := by
  let _ := colimConstAdjSpanIsQuillen (C := C)
  -- The fourth component is definitionally the descent from the resolved pushout.
  change IsHomotopyColimitCocone (weakEquivalences C) L LJ (S.flip.pushoutCocone) ↔
    WeakEquivalence (colimit.desc F ((Cocone.precompose τ).obj (S.flip.pushoutCocone)))
  exact Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L LJ Projective.weakEquivalences_functor_def τ hτ hF (S.flip.pushoutCocone)

private noncomputable abbrev standardSpanResolutionMap [ModelCategory C]
    (S : Square C) : standardSpanResolution S ⟶ span S.f₁₃ S.f₁₂ :=
  CofibrantObject.HoCat.pResolutionObj (span S.f₁₃ S.f₁₂)

private lemma weakEquivalence_standardSpanResolutionMap [ModelCategory C]
    (S : Square C) : WeakEquivalence (standardSpanResolutionMap S) := by
  dsimp [standardSpanResolutionMap]
  infer_instance

private lemma weakEquivalence_standardSpanResolutionMap_app [ModelCategory C]
    (S : Square C) (j : WalkingSpan) :
    WeakEquivalence ((standardSpanResolutionMap S).app j) :=
  (Projective.weakEquivalence_functor_iff _).1
    (weakEquivalence_standardSpanResolutionMap S) j

private theorem isHomotopyCocartesianFlipped_of_weakEquivalence_horizontal [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (h₁₂ : WeakEquivalence S.f₁₂)
    (h₃₄ : WeakEquivalence S.f₃₄) :
    IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ S := by
  let F := standardSpanResolution S
  let τ := standardSpanResolutionMap S
  let φ : pushoutSquare F ⟶ S := pushoutSquareMap τ
  have hF : IsCofibrant F := by dsimp [F]; infer_instance
  have hτ := weakEquivalence_standardSpanResolutionMap_app S
  have h₃₄' := weakEquivalence_colimit_left_of_standardResolution_top h₁₂
  apply (isHomotopyCocartesianFlipped_iff_pushoutSquareMap L LJ hF τ
    (weakEquivalence_standardSpanResolutionMap S)).2
  rw [weakEquivalence_iff]
  apply (weakEquivalences C).of_precomp (colimit.ι F WalkingSpan.left) _
    ((weakEquivalence_iff _).1 h₃₄')
  rw [show colimit.ι F WalkingSpan.left ≫ φ.τ₄ =
      τ.app WalkingSpan.left ≫ S.f₃₄ from φ.comm₃₄]
  exact (weakEquivalences C).comp_mem _ _
    ((weakEquivalence_iff _).1 (hτ WalkingSpan.left)) ((weakEquivalence_iff _).1 h₃₄)

private theorem isHomotopyCocartesianFlipped_of_weakEquivalence_vertical [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (h₁₃ : WeakEquivalence S.f₁₃)
    (h₂₄ : WeakEquivalence S.f₂₄) :
    IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ S := by
  apply (isHomotopyCocartesian_flip_iff L LJ S.flip).1
  exact isHomotopyCocartesianFlipped_of_weakEquivalence_horizontal L LJ h₁₃ h₂₄

private theorem weakEquivalence_bottom_of_isHomotopyCocartesianFlipped [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C}
    (hS : IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ S)
    (h₁₂ : WeakEquivalence S.f₁₂) : WeakEquivalence S.f₃₄ := by
  let F := standardSpanResolution S
  let τ := standardSpanResolutionMap S
  let φ : pushoutSquare F ⟶ S := pushoutSquareMap τ
  have hF : IsCofibrant F := by dsimp [F]; infer_instance
  have hτ := weakEquivalence_standardSpanResolutionMap_app S
  have h₃ : WeakEquivalence φ.τ₃ := by
    -- The third component is the standard resolution component at the left vertex.
    change WeakEquivalence ((standardSpanResolutionMap S).app WalkingSpan.left)
    exact weakEquivalence_standardSpanResolutionMap_app S WalkingSpan.left
  have h₄ : WeakEquivalence φ.τ₄ :=
    (isHomotopyCocartesianFlipped_iff_pushoutSquareMap L LJ hF τ
      (weakEquivalence_standardSpanResolutionMap S)).1 hS
  have h₃₄' := weakEquivalence_colimit_left_of_standardResolution_top h₁₂
  rw [weakEquivalence_iff]
  apply (weakEquivalences C).of_precomp φ.τ₃ _ ((weakEquivalence_iff _).1 h₃)
  rw [φ.comm₃₄.symm]
  exact (weakEquivalences C).comp_mem _ _
    ((weakEquivalence_iff _).1 h₃₄') ((weakEquivalence_iff _).1 h₄)

private theorem weakEquivalence_right_of_isHomotopyCocartesianFlipped [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C}
    (hS : IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ S)
    (h₁₃ : WeakEquivalence S.f₁₃) : WeakEquivalence S.f₂₄ := by
  exact weakEquivalence_bottom_of_isHomotopyCocartesianFlipped L LJ
    ((isHomotopyCocartesian_flip_iff L LJ S.flip).2 hS) h₁₃

@[reassoc]
private lemma pushoutSquareMap_fac_left [HasColimitsOfShape WalkingSpan C]
    {S : Square C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S.f₁₃ S.f₁₂) :
    (pushoutSquare F).f₁₃ ≫ (pushoutSquareMap τ).τ₃ =
      τ.app WalkingSpan.zero ≫ S.f₁₃ :=
  (pushoutSquareMap τ).comm₁₃

@[reassoc]
private lemma pushoutSquareMap_fac_right [HasColimitsOfShape WalkingSpan C]
    {S : Square C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S.f₁₃ S.f₁₂) :
    (pushoutSquare F).f₂₄ ≫ (pushoutSquareMap τ).τ₄ =
      τ.app WalkingSpan.right ≫ S.f₂₄ :=
  (pushoutSquareMap τ).comm₂₄

@[reassoc]
private lemma pushoutSquareMap_fac_top [HasColimitsOfShape WalkingSpan C]
    {S : Square C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S.f₁₃ S.f₁₂) :
    (pushoutSquare F).f₁₂ ≫ τ.app WalkingSpan.right =
      τ.app WalkingSpan.zero ≫ S.f₁₂ :=
  (pushoutSquareMap τ).comm₁₂

@[reassoc]
private lemma pushoutSquareMap_fac_bottom [HasColimitsOfShape WalkingSpan C]
    {S : Square C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S.f₁₃ S.f₁₂) :
    (pushoutSquare F).f₃₄ ≫ (pushoutSquareMap τ).τ₄ =
      τ.app WalkingSpan.left ≫ S.f₃₄ :=
  (pushoutSquareMap τ).comm₃₄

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
abbrev leftSquare (R : HorizontalRectangle C) : Square C :=
  { X₁ := R.X₁, X₂ := R.X₂, X₃ := R.X₄, X₄ := R.X₅
      f₁₂ := R.f₁₂, f₁₃ := R.f₁₄, f₂₄ := R.f₂₅, f₃₄ := R.f₄₅
      fac := R.leftFac }

/-- The right square of a horizontal rectangle. -/
abbrev rightSquare (R : HorizontalRectangle C) : Square C :=
  { X₁ := R.X₂, X₂ := R.X₃, X₃ := R.X₅, X₄ := R.X₆
      f₁₂ := R.f₂₃, f₁₃ := R.f₂₅, f₂₄ := R.f₃₆, f₃₄ := R.f₅₆
      fac := R.rightFac }

/-- The outer rectangle obtained by composing the horizontal edges. -/
abbrev compositeSquare (R : HorizontalRectangle C) : Square C :=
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

private noncomputable abbrev leftResolutionSquare [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :=
  pushoutSquare (CofibrantObject.HoCat.resolutionObj (span R.f₁₄ R.f₁₂))

private noncomputable abbrev leftResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    leftResolutionSquare R ⟶ leftSquare R :=
  pushoutSquareMap (CofibrantObject.HoCat.pResolutionObj (span R.f₁₄ R.f₁₂))

private noncomputable abbrev horizontalFactorization [ModelCategory C]
    (R : HorizontalRectangle C) :=
  MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C)
    ((CofibrantObject.HoCat.pResolutionObj (span R.f₁₄ R.f₁₂)).app
      WalkingSpan.right ≫ R.f₂₃)

private noncomputable abbrev rightResolutionSpan [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) : WalkingSpan ⥤ C :=
  Limits.span (leftResolutionSquare R).f₂₄ (horizontalFactorization R).i

private noncomputable abbrev rectangleResolutionSpan [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) : WalkingSpan ⥤ C :=
  Limits.span (leftResolutionSquare R).f₁₃
    ((leftResolutionSquare R).f₁₂ ≫ (horizontalFactorization R).i)

private private lemma isCofibrant_horizontalFactorizationIntermediate [ModelCategory C]
    (R : HorizontalRectangle C) : IsCofibrant (horizontalFactorization R).Z := by
  have hP := isCofibrantPushout_pushoutSquare
    (show IsCofibrant (CofibrantObject.HoCat.resolutionObj (span R.f₁₄ R.f₁₂)) from inferInstance)
  let _ : Cofibration (horizontalFactorization R).i :=
    (cofibration_iff _).2 (horizontalFactorization R).hi
  rw [isCofibrant_iff, Subsingleton.elim (initial.to (horizontalFactorization R).Z)
    (initial.to (leftResolutionSquare R).X₂ ≫ (horizontalFactorization R).i)]
  exact (cofibration_iff _).2 ((cofibrations C).comp_mem _ _
    ((cofibration_iff _).1 ((isCofibrant_iff _).1 hP.cofibrant₂))
    (horizontalFactorization R).hi)

private lemma isCofibrant_rightResolutionSpan [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    IsCofibrant (rightResolutionSpan R) := by
  have hZ := isCofibrant_horizontalFactorizationIntermediate R
  rw [Projective.isCofibrant_span_iff]
  exact ⟨⟨hP.cofibrant₂, hP.cofibrant₄, hZ⟩,
    hP.cofibration₂₄, (cofibration_iff _).2 (horizontalFactorization R).hi⟩

private lemma isCofibrant_rectangleResolutionSpan [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    IsCofibrant (rectangleResolutionSpan R) := by
  have hZ := isCofibrant_horizontalFactorizationIntermediate R
  rw [Projective.isCofibrant_span_iff]
  refine ⟨⟨hP.cofibrant₁, hP.cofibrant₃, hZ⟩,
    hP.cofibration₁₃, (cofibration_iff _).2 ?_⟩
  exact (cofibrations C).comp_mem _ _ ((cofibration_iff _).1 hP.cofibration₁₂)
    (horizontalFactorization R).hi

private noncomputable abbrev rightResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    rightResolutionSpan R ⟶ span R.f₂₅ R.f₂₃ :=
  spanHomMk ((CofibrantObject.HoCat.pResolutionObj (span R.f₁₄ R.f₁₂)).app WalkingSpan.right)
    (leftResolutionMap R).τ₄ (horizontalFactorization R).p
    (pushoutSquareMap_fac_right _) (horizontalFactorization R).fac

private noncomputable abbrev rectangleResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    rectangleResolutionSpan R ⟶ span R.f₁₄ (R.f₁₂ ≫ R.f₂₃) :=
  spanHomMk ((CofibrantObject.HoCat.pResolutionObj (span R.f₁₄ R.f₁₂)).app WalkingSpan.zero)
    ((CofibrantObject.HoCat.pResolutionObj (span R.f₁₄ R.f₁₂)).app WalkingSpan.left)
    (horizontalFactorization R).p (pushoutSquareMap_fac_left _) (by
      with_unfolding_all exact
        (Category.assoc _ _ _).trans <|
        (congrArg (fun k ↦ (leftResolutionSquare R).f₁₂ ≫ k)
          (horizontalFactorization R).fac).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (fun k ↦ k ≫ R.f₂₃) (pushoutSquareMap_fac_top
          (CofibrantObject.HoCat.pResolutionObj (span R.f₁₄ R.f₁₂)))).trans <|
        (Category.assoc _ _ _))

private lemma weakEquivalence_rectangleResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    WeakEquivalence (rectangleResolutionMap R) := by
  rw [Projective.weakEquivalence_functor_iff]
  rintro (_ | _ | _)
  · exact weakEquivalence_standardSpanResolutionMap_app (leftSquare R) WalkingSpan.zero
  · exact weakEquivalence_standardSpanResolutionMap_app (leftSquare R) WalkingSpan.left
  · exact (weakEquivalence_iff _).2 (horizontalFactorization R).hp.2

private lemma weakEquivalence_rightResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hL : IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ (leftSquare R)) :
    WeakEquivalence (rightResolutionMap R) := by
  have h₄ := (isHomotopyCocartesianFlipped_iff_pushoutSquareMap L LJ
    (show IsCofibrant (CofibrantObject.HoCat.resolutionObj
      (span R.f₁₄ R.f₁₂)) from inferInstance)
    (CofibrantObject.HoCat.pResolutionObj (span R.f₁₄ R.f₁₂))
    (show WeakEquivalence (CofibrantObject.HoCat.pResolutionObj
      (span R.f₁₄ R.f₁₂)) from inferInstance)).1 hL
  rw [Projective.weakEquivalence_functor_iff]
  rintro (_ | _ | _)
  · exact weakEquivalence_standardSpanResolutionMap_app (leftSquare R) WalkingSpan.right
  · exact h₄
  · exact (weakEquivalence_iff _).2 (horizontalFactorization R).hp.2

private noncomputable abbrev rightResolutionSquare [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :=
  pushoutSquare (rightResolutionSpan R)

private noncomputable abbrev leftTerminalMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit (CofibrantObject.HoCat.resolutionObj (span R.f₁₄ R.f₁₂)) ⟶ R.X₅ :=
  colimit.desc _ ((Cocone.precompose
    (CofibrantObject.HoCat.pResolutionObj (span R.f₁₄ R.f₁₂))).obj
      (leftSquare R).flip.pushoutCocone)

private noncomputable abbrev rightTerminalMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit (rightResolutionSpan R) ⟶ R.X₆ :=
  colimit.desc _ ((Cocone.precompose (rightResolutionMap R)).obj
      (rightSquare R).flip.pushoutCocone)

private noncomputable abbrev outerTerminalMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit (rectangleResolutionSpan R) ⟶ R.X₆ :=
  colimit.desc _ ((Cocone.precompose (rectangleResolutionMap R)).obj
      (compositeSquare R).flip.pushoutCocone)

@[reassoc]
private lemma leftTerminalMap_bottom [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit.ι (CofibrantObject.HoCat.resolutionObj (span R.f₁₄ R.f₁₂)) WalkingSpan.left ≫
      leftTerminalMap R =
      ((CofibrantObject.HoCat.pResolutionObj (span R.f₁₄ R.f₁₂)).app
        WalkingSpan.left) ≫ R.f₄₅ := by
  with_unfolding_all exact pushoutSquareMap_fac_bottom _

@[reassoc]
private lemma rightTerminalMap_left [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit.ι (rightResolutionSpan R) WalkingSpan.left ≫ rightTerminalMap R =
      (leftResolutionMap R).τ₄ ≫ R.f₅₆ := by
  with_unfolding_all exact pushoutSquareMap_fac_bottom _

@[reassoc]
private lemma rightTerminalMap_right [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit.ι (rightResolutionSpan R) WalkingSpan.right ≫ rightTerminalMap R =
      (horizontalFactorization R).p ≫ R.f₃₆ := by
  with_unfolding_all exact pushoutSquareMap_fac_right _

private noncomputable abbrev rectanglePasteCocone [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    PushoutCocone (leftResolutionSquare R).f₁₃
      ((leftResolutionSquare R).f₁₂ ≫ (horizontalFactorization R).i) :=
  -- The shared edge of the two resolutions is definitionally the same morphism.
  PushoutCocone.pasteHoriz (leftResolutionSquare R).flip.pushoutCocone
    (rightResolutionSquare R).flip.pushoutCocone rfl

private noncomputable def rectanglePasteIsColimit [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    IsColimit (F := rectangleResolutionSpan R) (rectanglePasteCocone R) := by
  have hP := isCofibrantPushout_pushoutSquare
    (show IsCofibrant (CofibrantObject.HoCat.resolutionObj (span R.f₁₄ R.f₁₂)) from
      inferInstance)
  have hQ := isCofibrantPushout_pushoutSquare (isCofibrant_rightResolutionSpan R)
  with_unfolding_all
    -- The common edge and the two resolved pushout cocones are definitionally aligned.
    exact pasteHorizIsPushout rfl hP.isPushout.isColimit hQ.isPushout.isColimit

private noncomputable def rectangleResolutionIso [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    colimit (rectangleResolutionSpan R) ≅ colimit (rightResolutionSpan R) := by
  with_unfolding_all
    exact (colimit.isColimit (rectangleResolutionSpan R)).coconePointUniqueUpToIso
      (rectanglePasteIsColimit R)

private private lemma rectanglePaste_desc [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    (rectanglePasteIsColimit R).desc
      ((Cocone.precompose (rectangleResolutionMap R)).obj
        (compositeSquare R).flip.pushoutCocone) =
      rightTerminalMap R := by
  apply PushoutCocone.IsColimit.hom_ext (rectanglePasteIsColimit R)
  · rw [IsColimit.fac]
    with_unfolding_all
      -- Both induced maps are descents from the same pasted resolution cocone.
      change ((CofibrantObject.HoCat.pResolutionObj (span R.f₁₄ R.f₁₂)).app
        WalkingSpan.left) ≫ (R.f₄₅ ≫ R.f₅₆) =
        (colimit.ι (CofibrantObject.HoCat.resolutionObj (span R.f₁₄ R.f₁₂))
          WalkingSpan.left ≫ colimit.ι (rightResolutionSpan R) WalkingSpan.left) ≫
        rightTerminalMap R
      exact (Category.assoc _ _ _).symm.trans <|
        (congrArg (fun k ↦ k ≫ R.f₅₆) (leftTerminalMap_bottom R).symm).trans <|
        (Category.assoc _ _ _).trans <|
        (congrArg (fun k ↦ colimit.ι
          (CofibrantObject.HoCat.resolutionObj (span R.f₁₄ R.f₁₂)) WalkingSpan.left ≫ k)
          (rightTerminalMap_left R).symm).trans <|
        (Category.assoc _ _ _).symm
  · rw [IsColimit.fac]
    with_unfolding_all exact (rightTerminalMap_right R).symm

private lemma rectangleResolution_terminal [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    outerTerminalMap R = (rectangleResolutionIso R).hom ≫ rightTerminalMap R := by
  with_unfolding_all
    have h₁ : outerTerminalMap R = (rectangleResolutionIso R).hom ≫
        (rectanglePasteIsColimit R).desc
        ((Cocone.precompose (rectangleResolutionMap R)).obj
        (compositeSquare R).flip.pushoutCocone) :=
      (IsColimit.coconePointUniqueUpToIso_hom_desc
        (colimit.isColimit (rectangleResolutionSpan R)) (rectanglePasteIsColimit R)
        (r := (Cocone.precompose (rectangleResolutionMap R)).obj
          ((compositeSquare R).flip.pushoutCocone))).symm
    have h₂ : (rectangleResolutionIso R).hom ≫ (rectanglePasteIsColimit R).desc
        ((Cocone.precompose (rectangleResolutionMap R)).obj
        (compositeSquare R).flip.pushoutCocone) =
        (rectangleResolutionIso R).hom ≫ rightTerminalMap R :=
      congrArg (fun k ↦ (rectangleResolutionIso R).hom ≫ k) (rectanglePaste_desc R)
    exact h₁.trans h₂

private lemma weakEquivalence_rectangleResolution_terminal_iff [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (R : HorizontalRectangle C) :
    WeakEquivalence (outerTerminalMap R) ↔ WeakEquivalence (rightTerminalMap R) := by
  rw [rectangleResolution_terminal]
  simp only [weakEquivalence_iff]
  exact (weakEquivalences C).precomp_iff (rectangleResolutionIso R).hom _
    ((weakEquivalences C).of_isIso _)

/-- The full horizontal pasting law: with the left square homotopy cocartesian, the right
square is homotopy cocartesian exactly when the outer rectangle is. -/
private theorem isHomotopyCocartesianFlipped_right_iff_composite [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hL : IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ (leftSquare R)) :
    IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ (rightSquare R) ↔
      IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ (compositeSquare R) := by
  rw [isHomotopyCocartesianFlipped_iff_pushoutSquareMap L LJ (isCofibrant_rightResolutionSpan R)
    (rightResolutionMap R) (weakEquivalence_rightResolutionMap L LJ R hL)]
  rw [isHomotopyCocartesianFlipped_iff_pushoutSquareMap L LJ (isCofibrant_rectangleResolutionSpan R)
    (rectangleResolutionMap R) (weakEquivalence_rectangleResolutionMap R)]
  exact (weakEquivalence_rectangleResolution_terminal_iff R).symm

private theorem isHomotopyCocartesianFlipped_composite_of_right [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hL : IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ (leftSquare R))
    (hR : IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ (rightSquare R)) :
    IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ (compositeSquare R) :=
  (isHomotopyCocartesianFlipped_right_iff_composite L LJ R hL).1 hR

/-- Cancelling the left square in horizontal pasting. -/
private theorem isHomotopyCocartesianFlipped_right_of_composite [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hL : IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ (leftSquare R))
    (hR : IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ (compositeSquare R)) :
    IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ (rightSquare R) :=
  (isHomotopyCocartesianFlipped_right_iff_composite L LJ R hL).2 hR

end HorizontalRectangle

end CategoryTheory.Square

namespace CategoryTheory.Square

open CategoryTheory Category Limits Localization

open scoped HomotopicalAlgebra.Projective

universe v u vD uD vDJ uDJ vDS uDS

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
  {DS : Type uDS} [Category.{vDS} DS]

/-! ### Weak equivalences and pasting (ModelCategories §3.2.4) -/

/-- A square whose horizontal maps are weak equivalences is homotopy cocartesian. -/
theorem isHomotopyCocartesian_of_weakEquivalence_horizontal [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (h₁₂ : WeakEquivalence S.f₁₂)
    (h₃₄ : WeakEquivalence S.f₃₄) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S :=
  (isHomotopyCocartesian_flip_iff L LJ S).1
    (isHomotopyCocartesianFlipped_of_weakEquivalence_horizontal L LJ h₁₂ h₃₄)

/-- A square whose vertical maps are weak equivalences is homotopy cocartesian. -/
theorem isHomotopyCocartesian_of_weakEquivalence_vertical [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (h₁₃ : WeakEquivalence S.f₁₃)
    (h₂₄ : WeakEquivalence S.f₂₄) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S :=
  (isHomotopyCocartesian_flip_iff L LJ S).1
    (isHomotopyCocartesianFlipped_of_weakEquivalence_vertical L LJ h₁₃ h₂₄)

/-- In a homotopy-cocartesian square, weakness of the top map implies weakness of the bottom. -/
theorem weakEquivalence_bottom_of_isHomotopyCocartesian [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S)
    (h₁₂ : WeakEquivalence S.f₁₂) : WeakEquivalence S.f₃₄ :=
  weakEquivalence_bottom_of_isHomotopyCocartesianFlipped L LJ
    ((isHomotopyCocartesian_flip_iff L LJ S).2 hS) h₁₂

/-- In a homotopy-cocartesian square, weakness of the left map implies weakness of the right. -/
theorem weakEquivalence_right_of_isHomotopyCocartesian [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S)
    (h₁₃ : WeakEquivalence S.f₁₃) : WeakEquivalence S.f₂₄ :=
  weakEquivalence_right_of_isHomotopyCocartesianFlipped L LJ
    ((isHomotopyCocartesian_flip_iff L LJ S).2 hS) h₁₃

namespace HorizontalRectangle

/-- With the left square homotopy cocartesian, the right square is homotopy cocartesian exactly
when the composite rectangle is. -/
theorem isHomotopyCocartesian_right_iff_composite [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hL : IsHomotopyCocartesian (weakEquivalences C) L LJ (leftSquare R)) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (rightSquare R) ↔
      IsHomotopyCocartesian (weakEquivalences C) L LJ (compositeSquare R) := by
  have hL' : IsHomotopyCocartesianFlipped (weakEquivalences C) L LJ (leftSquare R) :=
    (isHomotopyCocartesian_flip_iff L LJ (leftSquare R)).2 hL
  have h := isHomotopyCocartesianFlipped_right_iff_composite L LJ R hL'
  rw [isHomotopyCocartesian_flip_iff, isHomotopyCocartesian_flip_iff] at h
  exact h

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

/-! ### Cofibrant pushout models (ModelCategories §3.2.3) -/

/-- An ordinary colimit cocone on a projectively cofibrant span is a homotopy colimit. -/
theorem isHomotopyCocartesian_of_isColimit [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (hc : IsColimit S.flip.pushoutCocone)
    (hS : IsCofibrant (span S.f₁₃ S.f₁₂)) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S :=
  (isHomotopyCocartesian_flip_iff L LJ S).1
    (isHomotopyCocartesianFlipped_of_isColimit L LJ hc hS)

/-- Cofibrant pushout squares are homotopy cocartesian. -/
theorem IsCofibrantPushout.isHomotopyCocartesian [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (h : IsCofibrantPushout S) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S :=
  (isHomotopyCocartesian_flip_iff L LJ S).1 (h.isHomotopyCocartesianFlipped L LJ)

/-- A homotopy-cocartesian square has an actual weak-equivalence resolution by a cofibrant
pushout square. -/
theorem exists_cofibrantPushout_weakEquivalence [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : Square C} (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S) :
    ∃ P : Square C, IsCofibrantPushout P ∧ ∃ φ : P ⟶ S, WeakEquivalence φ :=
  exists_cofibrantPushout_weakEquivalence_flipped L LJ
    ((isHomotopyCocartesian_flip_iff L LJ S).2 hS)

/-- A square is homotopy cocartesian exactly when it is isomorphic, in a localized category of
commutative squares, to a cofibrant pushout square. -/
theorem isHomotopyCocartesian_iff_iso_cofibrantPushout [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (LS : Square C ⥤ DS) [LS.IsLocalization (weakEquivalences (Square C))]
    (S : Square C) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S ↔
      ∃ P : Square C, IsCofibrantPushout P ∧ Nonempty (LS.obj S ≅ LS.obj P) := by
  constructor
  · intro hS
    obtain ⟨P, hP, φ, hφ⟩ := exists_cofibrantPushout_weakEquivalence L LJ hS
    exact ⟨P, hP, ⟨(Localization.isoOfHom LS (weakEquivalences (Square C)) φ
      ((weakEquivalence_iff _).1 hφ)).symm⟩⟩
  · rintro ⟨P, hP, ⟨e⟩⟩
    let _ : IsCofibrant P := hP.isCofibrant_projective
    let R := FibrantObject.HoCat.resolutionObj S
    let i : S ⟶ R := FibrantObject.HoCat.iResolutionObj S
    have hi : WeakEquivalence i := by
      dsimp [i, R]
      infer_instance
    let _ : IsIso (LS.map i) := Localization.inverts LS
      (weakEquivalences (Square C)) i ((weakEquivalence_iff _).1 hi)
    let m : LS.obj P ⟶ LS.obj R := e.inv ≫ LS.map i
    have hm : IsIso m := by
      dsimp [m]
      infer_instance
    obtain ⟨f, hf⟩ := (map_surjective_of_isLocalization LS P R) m
    have hLf : IsIso (LS.map f) := by
      rw [hf]
      exact hm
    have hfW : WeakEquivalence f := (weakEquivalence_iff_isIso_map LS f).2 hLf
    have hf := (Projective.weakEquivalence_square_iff f).1 hfW
    have hi' := (Projective.weakEquivalence_square_iff i).1 hi
    have hR : IsHomotopyCocartesian (weakEquivalences C) L LJ R := by
      apply (isHomotopyCocartesian_iff_of_weakEquivalence (weakEquivalences C) L LJ f
        hf.1.1 hf.2.1 hf.1.2 hf.2.2).1
      exact hP.isHomotopyCocartesian L LJ
    exact (isHomotopyCocartesian_iff_of_weakEquivalence (weakEquivalences C) L LJ i
      hi'.1.1 hi'.2.1 hi'.1.2 hi'.2.2).2 hR

end CategoryTheory.Square
