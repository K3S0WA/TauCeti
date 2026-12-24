/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPushout

/-!
# Weak equivalences and pasting for homotopy-cocartesian squares

This file proves ModelCategories §3.2.4. Parallel weak equivalences force a square to be
homotopy cocartesian, and a weak equivalence out of its initial corner can be cancelled.
For an explicit horizontal rectangle, homotopy-cocartesianness of its left square identifies
the corresponding property of its right square with that of the full rectangle.

The arguments use cofibrant resolutions of spans, composition of their cocones, and ordinary
pushout pasting. They do not use the later gluing or duality results.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

private noncomputable abbrev standardResolution [ModelCategory C]
    (S : CommutativeSquare C) :=
  CofibrantObject.HoCat.resolutionObj (span S)

/-- The standard resolution of a square's nonterminal span, presented as an actual span. -/
private noncomputable abbrev resolvedSpan [ModelCategory C] (S : CommutativeSquare C) :
    WalkingSpan ⥤ C :=
  Limits.span ((standardResolution S).map WalkingSpan.Hom.fst)
    ((standardResolution S).map WalkingSpan.Hom.snd)

/-- The levelwise weak equivalence from the presented resolution to the original span. -/
private noncomputable abbrev resolvedSpanMap [ModelCategory C] (S : CommutativeSquare C) :
    resolvedSpan S ⟶ span S :=
  (diagramIsoSpan (standardResolution S)).inv ≫
    CofibrantObject.HoCat.pResolutionObj (span S)

private lemma resolvedSpan_isCofibrant [ModelCategory C] (S : CommutativeSquare C) :
    IsCofibrant (resolvedSpan S) := by
  rw [Projective.isCofibrant_span_iff]
  exact (Projective.isCofibrant_span_iff (standardResolution S)).1 inferInstance

private lemma resolvedSpanMap_weakEquivalence [ModelCategory C]
    (S : CommutativeSquare C) : WeakEquivalence (resolvedSpanMap S) := by
  change WeakEquivalence ((diagramIsoSpan (standardResolution S)).inv ≫
    CofibrantObject.HoCat.pResolutionObj (span S))
  infer_instance

private noncomputable abbrev resolvedDesc [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (S : CommutativeSquare C) :
    colimit (resolvedSpan S) ⟶ S.right.right :=
  colimit.desc (resolvedSpan S)
    ((Cocone.precompose (resolvedSpanMap S)).obj (cocone S))

private theorem colimConstAdjSpanIsQuillen [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] :
    (colimConstAdj (J := WalkingSpan) (C := C)).IsQuillen := by
  let _ : IsRightQuillen (Functor.const WalkingSpan : C ⥤ (WalkingSpan ⥤ C)) := by
    apply IsRightQuillen.of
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

private lemma weakEquivalence_comp' [ModelCategory C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : WeakEquivalence f) (hg : WeakEquivalence g) :
    WeakEquivalence (f ≫ g) := by
  rw [weakEquivalence_iff] at hf hg ⊢
  exact (weakEquivalences C).comp_mem _ _ hf hg

private lemma weakEquivalence_colimit_right [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] {R : WalkingSpan ⥤ C} (hR : IsCofibrant R)
    (hf : WeakEquivalence (R.map WalkingSpan.Hom.fst)) :
    WeakEquivalence (colimit.ι R WalkingSpan.right) := by
  have hc := ((Projective.isCofibrant_span_iff R).1 hR).2.1
  rw [weakEquivalence_iff]
  exact (MorphismProperty.of_isPushout
    (IsPushout.of_isColimit_cocone (colimit.isColimit R)).flip
    (show trivialCofibrations C (R.map WalkingSpan.Hom.fst) from
      ⟨(cofibration_iff _).1 hc, (weakEquivalence_iff _).1 hf⟩)).2

private lemma weakEquivalence_resolved_fst [ModelCategory C]
    {S : CommutativeSquare C} (ha : WeakEquivalence S.hom.left) :
    WeakEquivalence ((resolvedSpan S).map WalkingSpan.Hom.fst) := by
  let τ := resolvedSpanMap S
  have hτ := (Projective.weakEquivalence_span_iff τ).1
    (resolvedSpanMap_weakEquivalence S)
  have hnat : (resolvedSpan S).map WalkingSpan.Hom.fst ≫ τ.app WalkingSpan.left =
      τ.app WalkingSpan.zero ≫ S.hom.left := τ.naturality WalkingSpan.Hom.fst
  have hcomp : WeakEquivalence
      ((resolvedSpan S).map WalkingSpan.Hom.fst ≫ τ.app WalkingSpan.left) := by
    rw [hnat]
    exact weakEquivalence_comp' _ _ (hτ _) ha
  rw [weakEquivalence_iff]
  exact (weakEquivalences C).of_postcomp _ _
    ((weakEquivalence_iff _).1 (hτ WalkingSpan.left)) ((weakEquivalence_iff _).1 hcomp)

private lemma weakEquivalence_resolvedDesc_of_vertical [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] {S : CommutativeSquare C}
    (ha : WeakEquivalence S.hom.left) (hb : WeakEquivalence S.hom.right) :
    WeakEquivalence (resolvedDesc S) := by
  let τ := resolvedSpanMap S
  have hτ := (Projective.weakEquivalence_span_iff τ).1
    (resolvedSpanMap_weakEquivalence S)
  have hi : WeakEquivalence (colimit.ι (resolvedSpan S) WalkingSpan.right) :=
    weakEquivalence_colimit_right (resolvedSpan_isCofibrant S)
      (weakEquivalence_resolved_fst ha)
  have hleg : colimit.ι (resolvedSpan S) WalkingSpan.right ≫ resolvedDesc S =
      τ.app WalkingSpan.right ≫ S.hom.right := colimit.ι_desc _ WalkingSpan.right
  rw [weakEquivalence_iff]
  apply (weakEquivalences C).of_precomp _ _ ((weakEquivalence_iff _).1 hi)
  rw [hleg]
  exact (weakEquivalence_iff _).1 (weakEquivalence_comp' _ _ (hτ _) hb)

/-- A square whose two vertical sides are weak equivalences is homotopy cocartesian. -/
theorem isHomotopyCocartesian_of_vertical_weakEquivalence [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (ha : WeakEquivalence S.hom.left)
    (hb : WeakEquivalence S.hom.right) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S := by
  let _ := colimConstAdjSpanIsQuillen (C := C)
  apply (Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L LJ Projective.weakEquivalences_span_def (resolvedSpanMap S)
    (resolvedSpanMap_weakEquivalence S) (resolvedSpan_isCofibrant S) (cocone S)).2
  exact weakEquivalence_resolvedDesc_of_vertical ha hb

/-- A square whose two horizontal sides are weak equivalences is homotopy cocartesian. -/
theorem isHomotopyCocartesian_of_horizontal_weakEquivalence [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (hf : WeakEquivalence S.left.hom)
    (hg : WeakEquivalence S.right.hom) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S := by
  apply (isHomotopyCocartesian_transpose_iff L LJ S).2
  exact isHomotopyCocartesian_of_vertical_weakEquivalence L LJ hf hg

/-- In a homotopy-cocartesian square, a weak equivalence on the left vertical side cancels. -/
theorem weakEquivalence_right_of_isHomotopyCocartesian [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S)
    (ha : WeakEquivalence S.hom.left) : WeakEquivalence S.hom.right := by
  let τ := resolvedSpanMap S
  have hτ := (Projective.weakEquivalence_span_iff τ).1
    (resolvedSpanMap_weakEquivalence S)
  let _ := colimConstAdjSpanIsQuillen (C := C)
  have hq : WeakEquivalence (resolvedDesc S) :=
    (Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
      L LJ Projective.weakEquivalences_span_def τ (resolvedSpanMap_weakEquivalence S)
      (resolvedSpan_isCofibrant S) (cocone S)).1 hS
  have hi : WeakEquivalence (colimit.ι (resolvedSpan S) WalkingSpan.right) :=
    weakEquivalence_colimit_right (resolvedSpan_isCofibrant S)
      (weakEquivalence_resolved_fst ha)
  have hleg : colimit.ι (resolvedSpan S) WalkingSpan.right ≫ resolvedDesc S =
      τ.app WalkingSpan.right ≫ S.hom.right := colimit.ι_desc _ WalkingSpan.right
  have hcomp : WeakEquivalence (τ.app WalkingSpan.right ≫ S.hom.right) := by
    rw [← hleg]
    exact weakEquivalence_comp' _ _ hi hq
  rw [weakEquivalence_iff]
  exact (weakEquivalences C).of_precomp _ _
    ((weakEquivalence_iff _).1 (hτ WalkingSpan.right)) ((weakEquivalence_iff _).1 hcomp)

/-- The initial top edge also cancels against the terminal bottom edge. -/
theorem weakEquivalence_bottom_of_isHomotopyCocartesian [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S)
    (hf : WeakEquivalence S.left.hom) : WeakEquivalence S.right.hom := by
  have hT := (isHomotopyCocartesian_transpose_iff L LJ S).1 hS
  exact weakEquivalence_right_of_isHomotopyCocartesian L LJ hT hf

/-- Two horizontally adjacent commutative squares and their full composite rectangle. -/
structure HorizontalRectangle (C : Type u) [Category.{v} C] where
  /-- The initial corner. -/
  X₁ : C
  /-- The top middle corner. -/
  X₂ : C
  /-- The top terminal corner. -/
  X₃ : C
  /-- The bottom left corner. -/
  X₄ : C
  /-- The bottom middle corner. -/
  X₅ : C
  /-- The terminal corner. -/
  X₆ : C
  /-- The top edge of the left square. -/
  f₁₂ : X₁ ⟶ X₂
  /-- The top edge of the right square. -/
  f₂₃ : X₂ ⟶ X₃
  /-- The left edge of the left square. -/
  f₁₄ : X₁ ⟶ X₄
  /-- The shared vertical edge. -/
  f₂₅ : X₂ ⟶ X₅
  /-- The right edge of the right square. -/
  f₃₆ : X₃ ⟶ X₆
  /-- The bottom edge of the left square. -/
  f₄₅ : X₄ ⟶ X₅
  /-- The bottom edge of the right square. -/
  f₅₆ : X₅ ⟶ X₆
  /-- Commutativity of the left square. -/
  fac₁ : f₁₂ ≫ f₂₅ = f₁₄ ≫ f₄₅
  /-- Commutativity of the right square. -/
  fac₂ : f₂₃ ≫ f₃₆ = f₂₅ ≫ f₅₆

namespace HorizontalRectangle

variable (R : HorizontalRectangle C)

/-- The square containing the initial corner of a horizontal rectangle. -/
abbrev left : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj
    { X₁ := R.X₁, X₂ := R.X₂, X₃ := R.X₄, X₄ := R.X₅
      f₁₂ := R.f₁₂, f₁₃ := R.f₁₄, f₂₄ := R.f₂₅, f₃₄ := R.f₄₅
      fac := R.fac₁ }

/-- The square on the right of a horizontal rectangle. -/
abbrev right : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj
    { X₁ := R.X₂, X₂ := R.X₃, X₃ := R.X₅, X₄ := R.X₆
      f₁₂ := R.f₂₃, f₁₃ := R.f₂₅, f₂₄ := R.f₃₆, f₃₄ := R.f₅₆
      fac := R.fac₂ }

/-- The explicit composite square of a horizontal rectangle. -/
abbrev paste : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj
    { X₁ := R.X₁, X₂ := R.X₃, X₃ := R.X₄, X₄ := R.X₆
      f₁₂ := R.f₁₂ ≫ R.f₂₃, f₁₃ := R.f₁₄, f₂₄ := R.f₃₆, f₃₄ := R.f₄₅ ≫ R.f₅₆
      fac := by
        calc
          (R.f₁₂ ≫ R.f₂₃) ≫ R.f₃₆ = R.f₁₂ ≫ R.f₂₃ ≫ R.f₃₆ := Category.assoc _ _ _
          _ = R.f₁₂ ≫ R.f₂₅ ≫ R.f₅₆ := by rw [R.fac₂]
          _ = (R.f₁₂ ≫ R.f₂₅) ≫ R.f₅₆ := (Category.assoc _ _ _).symm
          _ = (R.f₁₄ ≫ R.f₄₅) ≫ R.f₅₆ := by rw [R.fac₁]
          _ = R.f₁₄ ≫ R.f₄₅ ≫ R.f₅₆ := Category.assoc _ _ _ }

@[simp] lemma paste_top : R.paste.left.hom = R.f₁₂ ≫ R.f₂₃ := rfl
@[simp] lemma paste_left : R.paste.hom.left = R.f₁₄ := rfl
@[simp] lemma paste_right : R.paste.hom.right = R.f₃₆ := rfl
@[simp] lemma paste_bottom : R.paste.right.hom = R.f₄₅ ≫ R.f₅₆ := rfl

section Resolved

variable [ModelCategory C] {P : CommutativeSquare C} (φ : P ⟶ R.left)
  (d : MapFactorizationData (cofibrations C) (trivialFibrations C)
    (φ.left.right ≫ R.f₂₃))

/-- The resolved span of the right square, with the resolved shared edge on the left. -/
private def resolvedRightSpan : WalkingSpan ⥤ C :=
  Limits.span P.hom.right d.i

/-- The resolved span of the full rectangle. -/
private def resolvedPasteSpan : WalkingSpan ⥤ C :=
  Limits.span P.hom.left (P.left.hom ≫ d.i)

private def resolvedRightMap : resolvedRightSpan R φ d ⟶ span R.right :=
  spanHomMk φ.left.right φ.right.right d.p
    (congrArg (fun k : P.left ⟶ R.left.right ↦ k.right) φ.w).symm d.fac

private def resolvedPasteMap : resolvedPasteSpan R φ d ⟶ span R.paste :=
  spanHomMk φ.left.left φ.right.left d.p
    (congrArg (fun k : P.left ⟶ R.left.right ↦ k.left) φ.w).symm (by
      change (P.left.hom ≫ d.i) ≫ d.p = φ.left.left ≫ R.f₁₂ ≫ R.f₂₃
      calc
        (P.left.hom ≫ d.i) ≫ d.p = P.left.hom ≫ d.i ≫ d.p := Category.assoc _ _ _
        _ = P.left.hom ≫ φ.left.right ≫ R.f₂₃ := by rw [d.fac]
        _ = (P.left.hom ≫ φ.left.right) ≫ R.f₂₃ := (Category.assoc _ _ _).symm
        _ = (φ.left.left ≫ R.f₁₂) ≫ R.f₂₃ := by
          rw [← φ.left.w]
          rfl
        _ = φ.left.left ≫ R.f₁₂ ≫ R.f₂₃ := Category.assoc _ _ _)

private lemma weakEquivalence_resolvedRightMap (hφ : WeakEquivalence φ) :
    WeakEquivalence (resolvedRightMap R φ d) := by
  rw [Projective.weakEquivalence_span_iff]
  have h := (Projective.weakEquivalence_square_iff φ).1 hφ
  have hp : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  rintro (_ | _ | _)
  · exact h.1.2
  · exact h.2.2
  · exact hp

private lemma weakEquivalence_resolvedPasteMap (hφ : WeakEquivalence φ) :
    WeakEquivalence (resolvedPasteMap R φ d) := by
  rw [Projective.weakEquivalence_span_iff]
  have h := (Projective.weakEquivalence_square_iff φ).1 hφ
  have hp : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  rintro (_ | _ | _)
  · exact h.1.1
  · exact h.2.1
  · exact hp

private lemma isCofibrant_factorizationIntermediate (hP : IsCofibrantPushout P) :
    IsCofibrant d.Z := by
  let _ : Cofibration d.i := (cofibration_iff _).2 d.hi
  let _ : IsCofibrant P.left.right := hP.cofibrant₂
  exact isCofibrant_of_cofibration d.i

private lemma resolvedRightSpan_isCofibrant (hP : IsCofibrantPushout P) :
    IsCofibrant (resolvedRightSpan R φ d) := by
  rw [Projective.isCofibrant_span_iff]
  exact ⟨⟨hP.cofibrant₂, hP.cofibrant₄, isCofibrant_factorizationIntermediate R φ d hP⟩,
    hP.cofibration₂₄, (cofibration_iff _).2 d.hi⟩

private lemma resolvedPasteSpan_isCofibrant (hP : IsCofibrantPushout P) :
    IsCofibrant (resolvedPasteSpan R φ d) := by
  rw [Projective.isCofibrant_span_iff]
  have hc : Cofibration (P.left.hom ≫ d.i) := (cofibration_iff _).2
    ((cofibrations C).comp_mem _ _ ((cofibration_iff _).1 hP.cofibration₁₂) d.hi)
  exact ⟨⟨hP.cofibrant₁, hP.cofibrant₃, isCofibrant_factorizationIntermediate R φ d hP⟩,
    hP.cofibration₁₃, hc⟩

/-- The map from the resolved rectangle span to the resolved right-square span. -/
private def resolvedRectangleMap : resolvedPasteSpan R φ d ⟶ resolvedRightSpan R φ d :=
  spanHomMk P.left.hom P.right.hom (𝟙 d.Z) P.hom.w (by
    change (P.left.hom ≫ d.i) ≫ 𝟙 d.Z = P.left.hom ≫ d.i
    simp)

/-- The pasted resolved cocone is a colimit, by ordinary horizontal pushout pasting. -/
private noncomputable def isColimit_precompose_resolvedRectangleMap
    [HasColimitsOfShape WalkingSpan C]
    (hP : IsCofibrantPushout P) :
    IsColimit ((Cocone.precompose (resolvedRectangleMap R φ d)).obj
      (colimit.cocone (resolvedRightSpan R φ d))) := by
  let U := resolvedRightSpan R φ d
  have hU : IsPushout (U.map WalkingSpan.Hom.fst) (U.map WalkingSpan.Hom.snd)
      (colimit.ι U WalkingSpan.left) (colimit.ι U WalkingSpan.right) :=
    IsPushout.of_isColimit_cocone (colimit.isColimit U)
  have hp : IsPushout P.left.hom P.hom.left P.hom.right P.right.hom := hP.isPushout.flip
  have hUp : IsPushout d.i P.hom.right (colimit.ι U WalkingSpan.right)
      (colimit.ι U WalkingSpan.left) := hU.flip
  let h := (hp.paste_horiz hUp).flip
  apply IsColimit.ofIsoColimit h.isColimit
  refine Cocone.ext (c := h.cocone)
    (c' := (Cocone.precompose (resolvedRectangleMap R φ d)).obj
      (colimit.cocone (resolvedRightSpan R φ d))) (Iso.refl _) ?_
  rintro (_ | _ | _)
  all_goals simp only [U, resolvedRectangleMap, resolvedPasteSpan, resolvedRightSpan, spanHomMk,
    PushoutCocone.ι_app_left, PushoutCocone.ι_app_right, span_zero, span_left, span_right,
    Cocone.precompose_obj_pt, PushoutCocone.condition_zero, Iso.refl_hom, Category.id_comp,
    Category.comp_id, Cocone.precompose_obj_ι, NatTrans.comp_app, Functor.const_obj_obj]
  case none =>
    change P.hom.left ≫ (IsPushout.cocone h).inl =
      P.left.hom ≫ P.hom.right ≫ colimit.ι U WalkingSpan.left
    rw [IsPushout.cocone_inl h,
      ← Category.assoc P.hom.left P.right.hom (colimit.ι U WalkingSpan.left),
      ← Category.assoc P.left.hom P.hom.right (colimit.ι U WalkingSpan.left), ← P.hom.w]
  case some.left =>
    change (P.right.hom ≫ colimit.ι U WalkingSpan.left) =
      P.right.hom ≫ colimit.ι U WalkingSpan.left
    rfl
  case some.right =>
    change colimit.ι U WalkingSpan.right = colimit.ι U WalkingSpan.right
    rfl

private lemma isIso_colim_map_resolvedRectangleMap [HasColimitsOfShape WalkingSpan C]
    (hP : IsCofibrantPushout P) : IsIso (colim.map (resolvedRectangleMap R φ d)) := by
  let W := resolvedPasteSpan R φ d
  let hc := isColimit_precompose_resolvedRectangleMap R φ d hP
  let e := (colimit.isColimit W).coconePointUniqueUpToIso hc
  have he : colim.map (resolvedRectangleMap R φ d) = e.hom := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_map]
    exact (IsColimit.comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit W) hc j).symm
  rw [he]
  infer_instance

/-- The induced map from the resolved right-square colimit to the original terminal corner. -/
private noncomputable abbrev resolvedRightDesc :
    colimit (resolvedRightSpan R φ d) ⟶ R.X₆ :=
  colimit.desc (resolvedRightSpan R φ d)
    ((Cocone.precompose (resolvedRightMap R φ d)).obj (cocone R.right))

/-- The induced map from the resolved full-rectangle colimit to the same terminal corner. -/
private noncomputable abbrev resolvedPasteDesc :
    colimit (resolvedPasteSpan R φ d) ⟶ R.X₆ :=
  colimit.desc (resolvedPasteSpan R φ d)
    ((Cocone.precompose (resolvedPasteMap R φ d)).obj (cocone R.paste))

/-- The zero leg of the resolved rectangle cocone agrees with the pasted cocone. -/
private lemma resolvedCocone_zero :
    ((Cocone.precompose (resolvedRectangleMap R φ d)).obj
      ((Cocone.precompose (resolvedRightMap R φ d)).obj (cocone R.right))).ι.app
        WalkingSpan.zero =
      ((Cocone.precompose (resolvedPasteMap R φ d)).obj (cocone R.paste)).ι.app
        WalkingSpan.zero := by
  simp only [resolvedRectangleMap, resolvedRightMap, resolvedPasteMap, resolvedRightSpan,
    resolvedPasteSpan, cocone, spanHomMk, Cocone.precompose, PushoutCocone.mk, right,
    NatTrans.comp_app, Square.toArrowArrowFunctor'_obj_hom_left,
    Square.toArrowArrowFunctor'_obj_hom_right, Square.toArrowArrowFunctor'_obj_right_hom]
  have h₁ : φ.left.right ≫ R.f₂₅ = P.hom.right ≫ φ.right.right :=
    congrArg (fun k : P.left ⟶ R.left.right ↦ k.right) φ.w
  have h₃ : P.right.hom ≫ φ.right.right = φ.right.left ≫ R.f₄₅ := φ.right.w.symm
  have h₄ : P.hom.left ≫ φ.right.left = φ.left.left ≫ R.f₁₄ :=
    (congrArg (fun k : P.left ⟶ R.left.right ↦ k.left) φ.w).symm
  have e₁ : (P.left.hom ≫ φ.left.right) ≫ R.f₂₅ =
      (P.left.hom ≫ P.hom.right) ≫ φ.right.right :=
    (Category.assoc P.left.hom φ.left.right R.f₂₅).trans
      ((P.left.hom ≫= h₁).trans
        (Category.assoc P.left.hom P.hom.right φ.right.right).symm)
  have h₂ : P.left.hom ≫ P.hom.right = P.hom.left ≫ P.right.hom := P.hom.w.symm
  have e₂ : (P.left.hom ≫ P.hom.right) ≫ φ.right.right =
      (P.hom.left ≫ P.right.hom) ≫ φ.right.right :=
    h₂ =≫ φ.right.right
  have e₃ : (P.hom.left ≫ P.right.hom) ≫ φ.right.right =
      (P.hom.left ≫ φ.right.left) ≫ R.f₄₅ :=
    (Category.assoc P.hom.left P.right.hom φ.right.right).trans
      ((P.hom.left ≫= h₃).trans
        (Category.assoc P.hom.left φ.right.left R.f₄₅).symm)
  have e₄ : (P.hom.left ≫ φ.right.left) ≫ R.f₄₅ =
      (φ.left.left ≫ R.f₁₄) ≫ R.f₄₅ :=
    h₄ =≫ R.f₄₅
  change P.left.hom ≫ φ.left.right ≫ (R.f₂₅ ≫ R.f₅₆) =
    φ.left.left ≫ R.f₁₄ ≫ R.f₄₅ ≫ R.f₅₆
  exact (Category.assoc P.left.hom φ.left.right (R.f₂₅ ≫ R.f₅₆)).symm.trans
    ((Category.assoc (P.left.hom ≫ φ.left.right) R.f₂₅ R.f₅₆).symm.trans
      (((e₁.trans (e₂.trans (e₃.trans e₄))) =≫ R.f₅₆).trans
        ((Category.assoc (φ.left.left ≫ R.f₁₄) R.f₄₅ R.f₅₆).trans
          (Category.assoc φ.left.left R.f₁₄ (R.f₄₅ ≫ R.f₅₆)))))

/-- Cocone composition identifies the two induced maps through the pasted colimit isomorphism. -/
private lemma colim_map_comp_resolvedRightDesc [HasColimitsOfShape WalkingSpan C] :
    colim.map (resolvedRectangleMap R φ d) ≫ resolvedRightDesc R φ d =
      resolvedPasteDesc R φ d := by
  dsimp only [resolvedRightDesc, resolvedPasteDesc]
  rw [← colimMap_eq]
  refine (colimit.map_desc
    ((Cocone.precompose (resolvedRightMap R φ d)).obj (cocone R.right))
    (resolvedRectangleMap R φ d)).trans ?_
  let W := resolvedPasteSpan R φ d
  let c₁ := (Cocone.precompose (resolvedRectangleMap R φ d)).obj
    ((Cocone.precompose (resolvedRightMap R φ d)).obj (cocone R.right))
  let c₂ := (Cocone.precompose (resolvedPasteMap R φ d)).obj (cocone R.paste)
  change colimit.desc W c₁ = colimit.desc W c₂
  apply colimit.hom_ext
  intro j
  refine ((colimit.isColimit W).fac c₁ j).trans ?_
  refine Eq.trans ?_ ((colimit.isColimit W).fac c₂ j).symm
  rcases j with (_ | _ | _)
  all_goals simp only [c₁, c₂, resolvedRectangleMap, resolvedRightMap, resolvedPasteMap,
    resolvedRightSpan, resolvedPasteSpan, cocone, spanHomMk, Cocone.precompose,
    PushoutCocone.mk, right, NatTrans.comp_app, Square.toArrowArrowFunctor'_obj_hom_left,
    Square.toArrowArrowFunctor'_obj_hom_right, Square.toArrowArrowFunctor'_obj_right_hom]
  case none =>
    exact resolvedCocone_zero R φ d
  case some.left =>
    have h₃ : P.right.hom ≫ φ.right.right = φ.right.left ≫ R.f₄₅ := φ.right.w.symm
    have e₃ : (P.right.hom ≫ φ.right.right) ≫ R.f₅₆ =
        (φ.right.left ≫ R.f₄₅) ≫ R.f₅₆ :=
      h₃ =≫ R.f₅₆
    change P.right.hom ≫ φ.right.right ≫ R.f₅₆ = φ.right.left ≫ R.f₄₅ ≫ R.f₅₆
    exact (Category.assoc P.right.hom φ.right.right R.f₅₆).symm.trans
      (e₃.trans (Category.assoc φ.right.left R.f₄₅ R.f₅₆))
  case some.right =>
    change 𝟙 d.Z ≫ ((resolvedRightMap R φ d ≫ (cocone R.right).ι).app
      WalkingSpan.right) = (resolvedPasteMap R φ d ≫ (cocone R.paste).ι).app WalkingSpan.right
    simp only [NatTrans.comp_app]
    change 𝟙 d.Z ≫ (d.p ≫ R.f₃₆) = d.p ≫ R.f₃₆
    exact Category.id_comp _

private lemma weakEquivalence_rightDesc_iff_paste [HasColimitsOfShape WalkingSpan C]
    (hP : IsCofibrantPushout P) :
    WeakEquivalence (resolvedRightDesc R φ d) ↔ WeakEquivalence (resolvedPasteDesc R φ d) := by
  let _ := isIso_colim_map_resolvedRectangleMap R φ d hP
  have hi : WeakEquivalence (colim.map (resolvedRectangleMap R φ d)) := by
    rw [weakEquivalence_iff]
    exact (weakEquivalences C).of_isIso _
  have hmap := colim_map_comp_resolvedRightDesc R φ d
  constructor
  · intro h
    rw [← hmap]
    exact weakEquivalence_comp' _ _ hi h
  · intro h
    rw [weakEquivalence_iff] at h ⊢
    apply (weakEquivalences C).of_precomp _ _ ((weakEquivalence_iff _).1 hi)
    rw [hmap]
    exact h

end Resolved

/-- The full horizontal pasting law, under its stated left-square hypothesis. -/
theorem isHomotopyCocartesian_right_iff_paste [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hR : IsHomotopyCocartesian (weakEquivalences C) L LJ R.left) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ R.right ↔
      IsHomotopyCocartesian (weakEquivalences C) L LJ R.paste := by
  let _ := colimConstAdjSpanIsQuillen (C := C)
  obtain ⟨P, hP, φ, hφ⟩ := exists_cofibrantPushout_weakEquivalence L LJ hR
  let d := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C)
    (φ.left.right ≫ R.f₂₃)
  unfold IsHomotopyCocartesian
  rw [Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L LJ Projective.weakEquivalences_span_def (resolvedRightMap R φ d)
    (weakEquivalence_resolvedRightMap R φ d hφ) (resolvedRightSpan_isCofibrant R φ d hP)
    (cocone R.right)]
  rw [Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L LJ Projective.weakEquivalences_span_def (resolvedPasteMap R φ d)
    (weakEquivalence_resolvedPasteMap R φ d hφ) (resolvedPasteSpan_isCofibrant R φ d hP)
    (cocone R.paste)]
  exact weakEquivalence_rightDesc_iff_paste R φ d hP

end HorizontalRectangle

end HomotopicalAlgebra.Projective.CommutativeSquare
