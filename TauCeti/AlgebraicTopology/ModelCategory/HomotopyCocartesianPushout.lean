/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedColimits
public import TauCeti.AlgebraicTopology.ModelCategory.HomotopySquare
public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Span

/-!
# Homotopy-cocartesian pushout squares

This file proves ModelCategories §3.2.3 from the projective span model structure, the
homotopy-colimit invariance results of §3.1.2, and the cofibrant-resolution criteria of §3.1.4.
It does not use the later pasting and gluing results.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization
open CategoryTheory.Functor

universe v u vD uD vDJ uDJ vDS uDS

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
  {DS : Type uDS} [Category.{vDS} DS]

/-- The map of nonterminal spans induced by a map of commutative squares. -/
abbrev spanMap {S T : CommutativeSquare C} (φ : S ⟶ T) : span S ⟶ span T :=
  spanHomMk φ.left.left φ.right.left φ.left.right
    (congrArg (fun k ↦ k.left) φ.w).symm φ.left.w.symm

/-- Transpose a square by exchanging its two middle corners and its two pairs of opposite sides. -/
def transpose (S : CommutativeSquare C) : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj (Square.flip (Square.fromArrowArrowFunctor'.obj S))

@[simp]
lemma transpose_transpose (S : CommutativeSquare C) : transpose (transpose S) = S := by
  cases S
  rfl

/-- The functorial action of transposition on squares. -/
def transposeFunctor : CommutativeSquare C ⥤ CommutativeSquare C :=
  Square.fromArrowArrowFunctor' ⋙ Square.flipFunctor ⋙ Square.toArrowArrowFunctor'

/-- A pushout square whose sides are cofibrations between cofibrant objects. -/
structure IsCofibrantPushout (S : CommutativeSquare C) [ModelCategory C] : Prop where
  isPushout : IsPushout S.hom.left S.left.hom S.right.hom S.hom.right
  cofibrant₁ : IsCofibrant S.left.left
  cofibrant₂ : IsCofibrant S.left.right
  cofibrant₃ : IsCofibrant S.right.left
  cofibrant₄ : IsCofibrant S.right.right
  cofibration₁₂ : Cofibration S.left.hom
  cofibration₁₃ : Cofibration S.hom.left
  cofibration₂₄ : Cofibration S.hom.right
  cofibration₃₄ : Cofibration S.right.hom

lemma IsCofibrantPushout.isCofibrant_span [ModelCategory C] {S : CommutativeSquare C}
    (h : IsCofibrantPushout S) : IsCofibrant (span S) := by
  rw [Projective.isCofibrant_span_iff]
  exact ⟨⟨h.cofibrant₁, h.cofibrant₃, h.cofibrant₂⟩,
    h.cofibration₁₃, h.cofibration₁₂⟩

private theorem colimConstAdjSpanIsQuillen [ModelCategory C]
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

private theorem isHomotopyColimitCocone_of_isColimit_span [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {F : WalkingSpan ⥤ C} (hF : IsCofibrant F) (c : Cocone F) (hc : IsColimit c) :
    IsHomotopyColimitCocone (weakEquivalences C) L LJ c := by
  let _ := colimConstAdjSpanIsQuillen (C := C)
  apply (Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L LJ Projective.weakEquivalences_span_def (𝟙 F) inferInstance hF c).2
  have hq : colimit.desc F ((Cocone.precompose (𝟙 F)).obj c) =
      ((colimit.isColimit F).coconePointUniqueUpToIso hc).hom := by
    apply colimit.hom_ext
    intro j
    simp
  rw [hq, weakEquivalence_iff]
  exact (weakEquivalences C).of_isIso _

/-- An ordinary colimit cocone on a projectively cofibrant span is a homotopy colimit. -/
theorem isHomotopyCocartesian_of_isColimit [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (hc : IsColimit (cocone S))
    (hS : IsCofibrant (span S)) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S :=
  isHomotopyColimitCocone_of_isColimit_span L LJ hS (cocone S) hc

/-- Cofibrant pushout squares are homotopy cocartesian. -/
theorem IsCofibrantPushout.isHomotopyCocartesian [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (h : IsCofibrantPushout S) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S :=
  isHomotopyCocartesian_of_isColimit L LJ h.isPushout.isColimit h.isCofibrant_span

lemma weakEquivalence_spanMap [ModelCategory C]
    {S T : CommutativeSquare C} (φ : S ⟶ T) (hφ : WeakEquivalence φ) :
    WeakEquivalence (spanMap φ) := by
  rw [Projective.weakEquivalence_span_iff]
  rw [Projective.weakEquivalence_square_iff] at hφ
  rcases hφ with ⟨⟨h₁, h₃⟩, h₂, _h₄⟩
  rintro (_ | _ | _)
  · simpa [spanMap, spanHomMk] using h₁
  · simpa [spanMap, spanHomMk] using h₂
  · simpa [spanMap, spanHomMk] using h₃

lemma cocone_precompose_spanMap {S T : CommutativeSquare C} (φ : S ⟶ T) :
    (Cocone.precompose (spanMap φ)).obj (cocone T) =
      (cocone S).extend φ.right.right := by
  have hbottom₀ := congrArg (fun k : S.left ⟶ T.right ↦ k.right) φ.w
  have hbottom : φ.left.right ≫ T.hom.right = S.hom.right ≫ φ.right.right := by
    simpa only [Arrow.comp_right] using hbottom₀
  simp only [cocone, spanMap, Cocone.precompose, Cocone.extend, Cocone.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_⟩
  apply NatTrans.ext
  funext j
  rcases j with (_ | _ | _)
  · simp [spanHomMk, Category.assoc, hbottom]
  · simp [spanHomMk]
  · simpa [spanHomMk] using hbottom

/-- Homotopy-cocartesianness is invariant under a levelwise weak equivalence of squares. -/
theorem isHomotopyCocartesian_iff_of_weakEquivalence [ModelCategory C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S T : CommutativeSquare C} (φ : S ⟶ T) (hφ : WeakEquivalence φ) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S ↔
      IsHomotopyCocartesian (weakEquivalences C) L LJ T := by
  have hs := weakEquivalence_spanMap φ hφ
  rw [Projective.weakEquivalence_span_iff] at hs
  have hspan : ∀ j, weakEquivalences C ((spanMap φ).app j) :=
    fun j ↦ (weakEquivalence_iff _).1 (hs j)
  have hterminal : weakEquivalences C φ.right.right :=
    (weakEquivalence_iff _).1 ((Projective.weakEquivalence_square_iff φ).1 hφ).2.2
  unfold IsHomotopyCocartesian
  rw [← isHomotopyColimitCocone_extend_iff (weakEquivalences C) L LJ
    (cocone S) φ.right.right hterminal]
  rw [← cocone_precompose_spanMap φ]
  exact isHomotopyColimitCocone_precompose_iff (weakEquivalences C) L LJ
    (spanMap φ) hspan (cocone T)

private abbrev standardSpanResolution [ModelCategory C] (S : CommutativeSquare C) :=
  CofibrantObject.HoCat.resolutionObj (span S)

private noncomputable abbrev resolvedSpan [ModelCategory C] (S : CommutativeSquare C) :
    WalkingSpan ⥤ C :=
  Limits.span ((standardSpanResolution S).map WalkingSpan.Hom.fst)
    ((standardSpanResolution S).map WalkingSpan.Hom.snd)

private noncomputable abbrev resolvedSpanMap [ModelCategory C] (S : CommutativeSquare C) :
    resolvedSpan S ⟶ span S :=
  (diagramIsoSpan (standardSpanResolution S)).inv ≫
    CofibrantObject.HoCat.pResolutionObj (span S)

private lemma resolvedSpan_isCofibrant [ModelCategory C] (S : CommutativeSquare C) :
    IsCofibrant (resolvedSpan S) := by
  rw [Projective.isCofibrant_span_iff]
  exact (Projective.isCofibrant_span_iff (standardSpanResolution S)).1 inferInstance

private lemma weakEquivalence_resolvedSpanMap [ModelCategory C] (S : CommutativeSquare C) :
    WeakEquivalence (resolvedSpanMap S) := by
  change WeakEquivalence ((diagramIsoSpan (standardSpanResolution S)).inv ≫
    CofibrantObject.HoCat.pResolutionObj (span S))
  infer_instance

private noncomputable abbrev pushoutResolution [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (S : CommutativeSquare C) : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj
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
    [HasColimitsOfShape WalkingSpan C] (S : CommutativeSquare C) :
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
    [HasColimitsOfShape WalkingSpan C] (S : CommutativeSquare C) :
    colimit (resolvedSpan S) ⟶ S.right.right :=
  colimit.desc (resolvedSpan S) ((Cocone.precompose (resolvedSpanMap S)).obj (cocone S))

private noncomputable abbrev pushoutResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (S : CommutativeSquare C) :
    pushoutResolution S ⟶ S := by
  simp only [pushoutResolution]
  exact CategoryTheory.Arrow.homMk
    (CategoryTheory.Arrow.homMk ((resolvedSpanMap S).app WalkingSpan.zero)
      ((resolvedSpanMap S).app WalkingSpan.right)
      ((resolvedSpanMap S).naturality WalkingSpan.Hom.snd).symm)
    (CategoryTheory.Arrow.homMk ((resolvedSpanMap S).app WalkingSpan.left)
      (resolutionColimitMap S)
      (colimit.ι_desc ((Cocone.precompose (resolvedSpanMap S)).obj (cocone S))
        WalkingSpan.left).symm)
    (by
      apply CategoryTheory.Arrow.hom_ext
      · exact ((resolvedSpanMap S).naturality WalkingSpan.Hom.fst).symm
      · exact (colimit.ι_desc ((Cocone.precompose (resolvedSpanMap S)).obj (cocone S))
          WalkingSpan.right).symm)

private lemma weakEquivalence_resolutionColimitMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S) :
    WeakEquivalence (resolutionColimitMap S) := by
  let _ := colimConstAdjSpanIsQuillen (C := C)
  exact (Quillen.isHomotopyColimitCocone_iff_forall_cofibrant_resolution
    L LJ Projective.weakEquivalences_span_def (cocone S)).1 hS (resolvedSpanMap S)
    (resolvedSpan_isCofibrant S) (weakEquivalence_resolvedSpanMap S)

private lemma weakEquivalence_pushoutResolutionMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S) :
    WeakEquivalence (pushoutResolutionMap S) := by
  rw [Projective.weakEquivalence_square_iff]
  simp only [pushoutResolutionMap]
  have hρ := (Projective.weakEquivalence_span_iff (resolvedSpanMap S)).1
    (weakEquivalence_resolvedSpanMap S)
  exact ⟨⟨hρ WalkingSpan.zero, hρ WalkingSpan.right⟩, hρ WalkingSpan.left,
    weakEquivalence_resolutionColimitMap L LJ hS⟩

/-- A homotopy-cocartesian square has an actual weak-equivalence resolution by a cofibrant
pushout square. -/
theorem exists_cofibrantPushout_weakEquivalence [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S) :
    ∃ P : CommutativeSquare C, IsCofibrantPushout P ∧ ∃ φ : P ⟶ S, WeakEquivalence φ :=
  ⟨pushoutResolution S, pushoutResolution_isCofibrantPushout S,
    pushoutResolutionMap S, weakEquivalence_pushoutResolutionMap L LJ hS⟩

lemma IsCofibrantPushout.transpose [ModelCategory C] {S : CommutativeSquare C}
    (h : IsCofibrantPushout S) : IsCofibrantPushout (transpose S) := by
  exact
    { isPushout := h.isPushout.flip
      cofibrant₁ := h.cofibrant₁
      cofibrant₂ := h.cofibrant₃
      cofibrant₃ := h.cofibrant₂
      cofibrant₄ := h.cofibrant₄
      cofibration₁₂ := h.cofibration₁₃
      cofibration₁₃ := h.cofibration₁₂
      cofibration₂₄ := h.cofibration₃₄
      cofibration₃₄ := h.cofibration₂₄ }

@[simp]
lemma transposeFunctor_obj (S : CommutativeSquare C) :
    transposeFunctor.obj S = transpose S := rfl

lemma weakEquivalence_transposeFunctor_map [ModelCategory C]
    {S T : CommutativeSquare C} (φ : S ⟶ T) (hφ : WeakEquivalence φ) :
    WeakEquivalence (transposeFunctor.map φ) := by
  rw [Projective.weakEquivalence_square_iff] at hφ ⊢
  exact ⟨⟨hφ.1.1, hφ.2.1⟩, hφ.1.2, hφ.2.2⟩

/-- Homotopy-cocartesianness passes to the actual transpose of a square. -/
theorem isHomotopyCocartesian_transpose [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (transpose S) := by
  obtain ⟨P, hP, φ, hφ⟩ := exists_cofibrantPushout_weakEquivalence L LJ hS
  have hφ' := weakEquivalence_transposeFunctor_map φ hφ
  apply (isHomotopyCocartesian_iff_of_weakEquivalence L LJ
    (transposeFunctor.map φ) hφ').1
  exact hP.transpose.isHomotopyCocartesian L LJ

/-- A square is homotopy cocartesian exactly when its actual transpose is. -/
theorem isHomotopyCocartesian_transpose_iff [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (S : CommutativeSquare C) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S ↔
      IsHomotopyCocartesian (weakEquivalences C) L LJ (transpose S) :=
  ⟨isHomotopyCocartesian_transpose L LJ, fun h ↦ by
    simpa only [transpose_transpose] using isHomotopyCocartesian_transpose L LJ h⟩

private noncomputable def initialArrowLeftIsInitial [ModelCategory C] :
    IsInitial ((⊥_ (Arrow C)).left) :=
  initialIsInitial.isInitialObj Arrow.leftFunc (⊥_ (Arrow C))

private noncomputable def initialArrowRightIsInitial [ModelCategory C] :
    IsInitial ((⊥_ (Arrow C)).right) :=
  initialIsInitial.isInitialObj Arrow.rightFunc (⊥_ (Arrow C))

private noncomputable def initialArrowLatchingData [ModelCategory C] (f : Arrow C) :
    ArrowLatchingData (initial.to f) where
  P := f.left
  inl := (initialArrowRightIsInitial (C := C)).to f.left
  inr := 𝟙 _
  isPushout := by
    have h0 := initialArrowLeftIsInitial (C := C)
    have hR := initialArrowRightIsInitial (C := C)
    let e := h0.uniqueUpToIso hR
    have he : (⊥_ (Arrow C)).hom = e.hom := h0.hom_ext _ _
    let _ : IsIso ((⊥_ (Arrow C)).hom) := by
      rw [he]
      infer_instance
    exact IsPushout.of_horiz_isIso ⟨h0.hom_ext _ _⟩
  corner := f.hom
  inl_corner := by
    exact (initialArrowRightIsInitial (C := C)).hom_ext _ _
  inr_corner := by simp

private lemma isCofibrant_arrow_of [ModelCategory C] (f : Arrow C)
    (hf : IsCofibrant f.left) (h : Cofibration f.hom) : IsCofibrant f := by
  change Cofibration (initial.to f)
  rw [cofibration_iff, Projective.cofibrations_arrow_eq_relative]
  refine (Projective.arrowRelative_iff_data (cofibrations C)
    (initialArrowLatchingData f)).2 ⟨?_, (cofibration_iff _).1 h⟩
  exact (cofibration_iff _).1 ((isCofibrant_iff_of_isInitial ((initial.to f).left)
    (initialArrowLeftIsInitial (C := C))).1 hf)

/-- A cofibrant pushout square is projectively cofibrant in the iterated arrow model structure. -/
lemma IsCofibrantPushout.isCofibrant_projective [ModelCategory C]
    {S : CommutativeSquare C} (h : IsCofibrantPushout S) : IsCofibrant S := by
  apply isCofibrant_arrow_of S (isCofibrant_arrow_of S.left h.cofibrant₁ h.cofibration₁₂)
  rw [cofibration_iff, Projective.cofibrations_arrow_eq_relative]
  let d : ArrowLatchingData S.hom :=
    { P := S.right.right
      inl := S.hom.right
      inr := S.right.hom
      isPushout := h.isPushout.flip
      corner := 𝟙 _
      inl_corner := by simp
      inr_corner := by simp }
  exact (Projective.arrowRelative_iff_data (cofibrations C) d).2
    ⟨(cofibration_iff _).1 h.cofibration₁₃, (cofibrations C).of_isIso _⟩

/-- A square is homotopy cocartesian exactly when it is genuinely isomorphic, in a localized
category of commutative squares, to a cofibrant pushout square. -/
theorem isHomotopyCocartesian_iff_iso_cofibrantPushout [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (LS : CommutativeSquare C ⥤ DS)
    [LS.IsLocalization (weakEquivalences (CommutativeSquare C))]
    (S : CommutativeSquare C) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S ↔
      ∃ P : CommutativeSquare C, IsCofibrantPushout P ∧
        Nonempty (LS.obj S ≅ LS.obj P) := by
  constructor
  · intro hS
    obtain ⟨P, hP, φ, hφ⟩ := exists_cofibrantPushout_weakEquivalence L LJ hS
    exact ⟨P, hP, ⟨(Localization.isoOfHom LS (weakEquivalences (CommutativeSquare C)) φ
      ((weakEquivalence_iff _).1 hφ)).symm⟩⟩
  · rintro ⟨P, hP, ⟨e⟩⟩
    let _ : IsCofibrant P := hP.isCofibrant_projective
    let R := FibrantObject.HoCat.resolutionObj S
    let i : S ⟶ R := FibrantObject.HoCat.iResolutionObj S
    have hi : WeakEquivalence i := by
      dsimp [i, R]
      infer_instance
    let _ : IsIso (LS.map i) := Localization.inverts LS
      (weakEquivalences (CommutativeSquare C)) i ((weakEquivalence_iff _).1 hi)
    let m : LS.obj P ⟶ LS.obj R := e.inv ≫ LS.map i
    have hm : IsIso m := by
      dsimp [m]
      infer_instance
    obtain ⟨f, hf⟩ := (map_surjective_of_isLocalization LS P R) m
    have hLf : IsIso (LS.map f) := by
      rw [hf]
      exact hm
    have hfW : WeakEquivalence f := (weakEquivalence_iff_isIso_map LS f).2 hLf
    have hR : IsHomotopyCocartesian (weakEquivalences C) L LJ R :=
      (isHomotopyCocartesian_iff_of_weakEquivalence L LJ f hfW).1
        (hP.isHomotopyCocartesian L LJ)
    exact (isHomotopyCocartesian_iff_of_weakEquivalence L LJ i hi).2 hR

end HomotopicalAlgebra.Projective.CommutativeSquare
