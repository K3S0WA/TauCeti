/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.Homotopy.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square

/-!
# Homotopy cocartesian and cartesian squares

A commutative square is homotopy cocartesian when its pushout cocone exhibits the terminal corner
as a homotopy colimit of the span formed by the other three corners. It is homotopy cartesian when
its pullback cone exhibits the initial corner as a homotopy limit of the cospan formed by the other
three corners. These are Cisinski's definitions 2.3.22; no ordinary pushout or pullback is assumed.

The properties are independent of the choices of localization and are invariant under levelwise
weak equivalences of squares. They are also invariant under flipping the square, proved by
reindexing the span or cospan along the equivalence that exchanges its two outer objects.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge Studies in Advanced
  Mathematics 180, Cambridge University Press, 2019, Definition 2.3.22.
-/

public section

noncomputable section

namespace CategoryTheory.Square

open CategoryTheory Category Limits Localization

universe v u vD uD vDJ uDJ

variable {C : Type u} [Category.{v} C] {D : Type uD} [Category.{vD} D]
  {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- A commutative square is homotopy cocartesian when its terminal corner is a homotopy colimit of
its nonterminal span. -/
def IsHomotopyCocartesian (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory WalkingSpan)]
    (sq : Square C) : Prop :=
  IsHomotopyColimitCocone W L LJ sq.pushoutCocone

/-- A commutative square is homotopy cartesian when its initial corner is a homotopy limit of its
nonterminal cospan. -/
def IsHomotopyCartesian (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (WalkingCospan ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory WalkingCospan)]
    (sq : Square C) : Prop :=
  IsHomotopyLimitCone W L LJ sq.pullbackCone

/-- Homotopy-cocartesianness is the homotopy-colimit Hom bijection at every target. -/
theorem isHomotopyCocartesian_iff {W : MorphismProperty C} {L : C ⥤ D} [L.IsLocalization W]
    {LJ : (WalkingSpan ⥤ C) ⥤ DJ} [LJ.IsLocalization (W.functorCategory WalkingSpan)]
    {sq : Square C} : IsHomotopyCocartesian W L LJ sq ↔
      ∀ Y : D, Function.Bijective (homotopyColimitMap W L LJ sq.pushoutCocone (Y := Y)) :=
  Iff.rfl

/-- Homotopy-cartesianness is the homotopy-limit Hom bijection at every source. -/
theorem isHomotopyCartesian_iff {W : MorphismProperty C} {L : C ⥤ D} [L.IsLocalization W]
    {LJ : (WalkingCospan ⥤ C) ⥤ DJ} [LJ.IsLocalization (W.functorCategory WalkingCospan)]
    {sq : Square C} : IsHomotopyCartesian W L LJ sq ↔
      ∀ Y : D, Function.Bijective (homotopyLimitMap W L LJ sq.pullbackCone (Y := Y)) :=
  Iff.rfl

universe vD₁ uD₁ vD₂ uD₂ vDJ₁ uDJ₁ vDJ₂ uDJ₂

/-- Homotopy-cocartesianness is independent of the choices of localization. -/
theorem isHomotopyCocartesian_of_localization_iff {W : MorphismProperty C}
    {D₁ : Type uD₁} [Category.{vD₁} D₁] {D₂ : Type uD₂} [Category.{vD₂} D₂]
    {DJ₁ : Type uDJ₁} [Category.{vDJ₁} DJ₁] {DJ₂ : Type uDJ₂} [Category.{vDJ₂} DJ₂]
    (L₁ : C ⥤ D₁) [L₁.IsLocalization W] (L₂ : C ⥤ D₂) [L₂.IsLocalization W]
    (LJ₁ : (WalkingSpan ⥤ C) ⥤ DJ₁) [LJ₁.IsLocalization (W.functorCategory WalkingSpan)]
    (LJ₂ : (WalkingSpan ⥤ C) ⥤ DJ₂) [LJ₂.IsLocalization (W.functorCategory WalkingSpan)]
    (sq : Square C) : IsHomotopyCocartesian W L₁ LJ₁ sq ↔ IsHomotopyCocartesian W L₂ LJ₂ sq :=
  isHomotopyColimitCocone_iff W L₁ L₂ LJ₁ LJ₂ sq.pushoutCocone

/-- Homotopy-cartesianness is independent of the choices of localization. -/
theorem isHomotopyCartesian_of_localization_iff {W : MorphismProperty C}
    {D₁ : Type uD₁} [Category.{vD₁} D₁] {D₂ : Type uD₂} [Category.{vD₂} D₂]
    {DJ₁ : Type uDJ₁} [Category.{vDJ₁} DJ₁] {DJ₂ : Type uDJ₂} [Category.{vDJ₂} DJ₂]
    (L₁ : C ⥤ D₁) [L₁.IsLocalization W] (L₂ : C ⥤ D₂) [L₂.IsLocalization W]
    (LJ₁ : (WalkingCospan ⥤ C) ⥤ DJ₁) [LJ₁.IsLocalization (W.functorCategory WalkingCospan)]
    (LJ₂ : (WalkingCospan ⥤ C) ⥤ DJ₂) [LJ₂.IsLocalization (W.functorCategory WalkingCospan)]
    (sq : Square C) : IsHomotopyCartesian W L₁ LJ₁ sq ↔ IsHomotopyCartesian W L₂ LJ₂ sq :=
  isHomotopyLimitCone_iff W L₁ L₂ LJ₁ LJ₂ sq.pullbackCone

/-- The map of nonterminal spans induced by a map of commutative squares. -/
private abbrev spanMap {S T : Square C} (φ : S ⟶ T) : span S.f₁₂ S.f₁₃ ⟶ span T.f₁₂ T.f₁₃ :=
  spanHomMk φ.τ₁ φ.τ₂ φ.τ₃ φ.comm₁₂ φ.comm₁₃

/-- The map of nonterminal cospans induced by a map of commutative squares. -/
private abbrev cospanMap {S T : Square C} (φ : S ⟶ T) : cospan S.f₂₄ S.f₃₄ ⟶ cospan T.f₂₄ T.f₃₄ :=
  cospanHomMk φ.τ₄ φ.τ₂ φ.τ₃ φ.comm₂₄ φ.comm₃₄

/-- Precomposing a target pushout cocone by the span map extends the source cocone by the map of
terminal corners. -/
private lemma precompose_spanMap {S T : Square C} (φ : S ⟶ T) :
    (Cocone.precompose (spanMap φ)).obj T.pushoutCocone = S.pushoutCocone.extend φ.τ₄ := by
  have h₂₄ := φ.comm₂₄
  have h₃₄ := φ.comm₃₄
  simp only [Square.pushoutCocone, spanMap, Cocone.precompose, Cocone.extend, Cocone.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_⟩
  apply NatTrans.ext
  funext j
  rcases j with (_ | _ | _)
  · simp [spanHomMk, Category.assoc, h₂₄]
  · simp [spanHomMk]
  · simpa [spanHomMk] using h₃₄

/-- Postcomposing a target pullback cone by the cospan map extends the source cone by the map of
initial corners. -/
private lemma postcompose_cospanMap {S T : Square C} (φ : S ⟶ T) :
    (Cone.postcompose (cospanMap φ)).obj T.pullbackCone = S.pullbackCone.extend φ.τ₁ := by
  have h₂₄ := φ.comm₂₄
  have h₃₄ := φ.comm₃₄
  simp only [Square.pullbackCone, cospanMap, Cone.postcompose, Cone.extend, Cone.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_⟩
  apply NatTrans.ext
  funext j
  rcases j with (_ | _ | _)
  · simp [cospanHomMk, h₂₄]
  · simp [cospanHomMk, h₃₄]
  · simp [cospanHomMk]

/-- Homotopy-cocartesianness is invariant under levelwise weak equivalences of squares. -/
theorem isHomotopyCocartesian_iff_of_weakEquivalence {W : MorphismProperty C}
    {L : C ⥤ D} [L.IsLocalization W]
    {LJ : (WalkingSpan ⥤ C) ⥤ DJ} [LJ.IsLocalization (W.functorCategory WalkingSpan)]
    {S T : Square C} (φ : S ⟶ T) (hφ₁ : W φ.τ₁) (hφ₂ : W φ.τ₂) (hφ₃ : W φ.τ₃)
    (hφ₄ : W φ.τ₄) : IsHomotopyCocartesian W L LJ S ↔ IsHomotopyCocartesian W L LJ T := by
  unfold IsHomotopyCocartesian
  rw [← isHomotopyColimitCocone_extend_iff W L LJ S.pushoutCocone φ.τ₄ hφ₄,
    ← precompose_spanMap φ]
  exact isHomotopyColimitCocone_precompose_iff W L LJ (spanMap φ)
    (fun j ↦ by rcases j with (_ | _ | _) <;> exacts [hφ₁, hφ₂, hφ₃]) T.pushoutCocone

/-- Homotopy-cartesianness is invariant under levelwise weak equivalences of squares. -/
theorem isHomotopyCartesian_iff_of_weakEquivalence {W : MorphismProperty C}
    {L : C ⥤ D} [L.IsLocalization W]
    {LJ : (WalkingCospan ⥤ C) ⥤ DJ} [LJ.IsLocalization (W.functorCategory WalkingCospan)]
    {S T : Square C} (φ : S ⟶ T) (hφ₁ : W φ.τ₁) (hφ₂ : W φ.τ₂) (hφ₃ : W φ.τ₃)
    (hφ₄ : W φ.τ₄) : IsHomotopyCartesian W L LJ S ↔ IsHomotopyCartesian W L LJ T := by
  unfold IsHomotopyCartesian
  rw [← isHomotopyLimitCone_extend_iff W L LJ S.pullbackCone φ.τ₁ hφ₁,
    ← postcompose_cospanMap φ]
  exact isHomotopyLimitCone_postcompose_iff W L LJ (cospanMap φ)
    (fun j ↦ by rcases j with (_ | _ | _) <;> exacts [hφ₂, hφ₃, hφ₄]) T.pullbackCone


/-! ### Reindexing along an equivalence of index categories -/

universe vJ uJ vJ' uJ'

variable {J : Type uJ} [Category.{vJ} J] {J' : Type uJ'} [Category.{vJ'} J']

/-- Precomposition with an equivalence of index categories, as a morphism of localizers for
objectwise weak equivalences. -/
private def reindexLocalizerMorphism (W : MorphismProperty C) (e : J ≌ J') :
    LocalizerMorphism (W.functorCategory J') (W.functorCategory J) where
  functor := (Functor.whiskeringLeft J J' C).obj e.functor
  map _ _ _ hτ := fun j ↦ hτ (e.functor.obj j)

private instance reindex_functor_isEquivalence (W : MorphismProperty C) (e : J ≌ J') :
    (reindexLocalizerMorphism W e).functor.IsEquivalence := by
  dsimp [reindexLocalizerMorphism]
  infer_instance

/-- Precomposition with an equivalence of index categories is a localized equivalence. -/
private instance reindex_isLocalizedEquivalence (W : MorphismProperty C) (e : J ≌ J') :
    (reindexLocalizerMorphism W e).IsLocalizedEquivalence := by
  apply LocalizerMorphism.IsLocalizedEquivalence.of_equivalence
  intro F G τ hτ
  refine ⟨_, _, e.inverse.whiskerLeft τ, ?_, ⟨?_⟩⟩
  · intro j
    exact hτ (e.inverse.obj j)
  · exact ((Functor.mapArrowFunctor _ _).mapIso e.unitIso.symm).app (Arrow.mk τ)

/-- The constant-diagram localizer induced by precomposition, followed by the reindexed
localization, lifts the same functor as the ordinary constant-diagram localizer. -/
private noncomputable def reindexCompositeConstIso (W : MorphismProperty C)
    (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]
    {DJ' : Type uDJ} [Category.{vDJ} DJ']
    (LJ' : (J' ⥤ C) ⥤ DJ') [LJ'.IsLocalization (W.functorCategory J')]
    (e : J ≌ J') :
    L ⋙ (homotopyConst W L LJ' ⋙ (reindexLocalizerMorphism W e).localizedFunctor LJ' LJ) ≅
      (((constLocalizerMorphism J' W).functor ⋙ (reindexLocalizerMorphism W e).functor) ⋙ LJ) := by
  letI := LocalizerMorphism.liftingCompLocalizedFunctor
    (constLocalizerMorphism J' W) (reindexLocalizerMorphism W e) L LJ' LJ
  exact Localization.Lifting.iso L W _ _

/-- Compatibility of the localized constant-diagram functors with reindexing. -/
private noncomputable def reindexConstIso (W : MorphismProperty C)
    (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]
    {DJ' : Type uDJ} [Category.{vDJ} DJ']
    (LJ' : (J' ⥤ C) ⥤ DJ') [LJ'.IsLocalization (W.functorCategory J')]
    (e : J ≌ J') :
    homotopyConst W L LJ' ⋙ (reindexLocalizerMorphism W e).localizedFunctor LJ' LJ ≅
      homotopyConst W L LJ :=
  reindexCompositeConstIso W L LJ LJ' e ≪≫ (homotopyConstFac W L LJ).symm

/-- The comparison between a reindexed localized diagram and its original. -/
private noncomputable def reindexDiagramIso (W : MorphismProperty C)
    (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]
    {DJ' : Type uDJ} [Category.{vDJ} DJ']
    (LJ' : (J' ⥤ C) ⥤ DJ') [LJ'.IsLocalization (W.functorCategory J')]
    (e : J ≌ J') (F : J ⥤ C) :
    ((reindexLocalizerMorphism W e).localizedFunctor LJ' LJ).obj (LJ'.obj (e.functor ⋙ F)) ≅
      LJ.obj F :=
  (Localization.Lifting.iso LJ' (W.functorCategory J')
    ((reindexLocalizerMorphism W e).functor ⋙ LJ)
    ((reindexLocalizerMorphism W e).localizedFunctor LJ' LJ)).app F

/-- At a point of `C`, the reindexed diagram comparison and the composite constant comparison
leave only the constant factor of the new index category. -/
private lemma reindex_cancel (W : MorphismProperty C)
    (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]
    {DJ' : Type uDJ} [Category.{vDJ} DJ']
    (LJ' : (J' ⥤ C) ⥤ DJ') [LJ'.IsLocalization (W.functorCategory J')]
    (e : J ≌ J') (X : C) :
    (reindexDiagramIso W LJ LJ' e).inv.app ((Functor.const J).obj X) ≫
      (reindexCompositeConstIso W L LJ LJ' e).inv.app X =
        (homotopyConstFac W L LJ').inv.app X := by
  simp [reindexDiagramIso, reindexCompositeConstIso,
    LocalizerMorphism.liftingCompLocalizedFunctor, Category.assoc]

/-- Transport of the localized diagram Hom types used by a homotopy-colimit universal property. -/
private def reindexColimitDiagramHomEquiv (W : MorphismProperty C)
    (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]
    {DJ' : Type uDJ} [Category.{vDJ} DJ']
    (LJ' : (J' ⥤ C) ⥤ DJ') [LJ'.IsLocalization (W.functorCategory J')]
    (e : J ≌ J') (F : J ⥤ C) (Y : D) :
    (LJ'.obj (e.functor ⋙ F) ⟶ (homotopyConst W L LJ').obj Y) ≃
      (LJ.obj F ⟶ (homotopyConst W L LJ).obj Y) :=
  (Functor.FullyFaithful.ofFullyFaithful
    ((reindexLocalizerMorphism W e).localizedFunctor LJ' LJ)).homEquiv.trans
    (Iso.homCongr (reindexDiagramIso W LJ LJ' e).app F
      ((reindexConstIso W L LJ LJ' e).symm.app Y))

/-- The Hom map of a reindexed cocone is the transported Hom map of the original cocone. -/
private lemma reindexColimitMap (W : MorphismProperty C)
    (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]
    {DJ' : Type uDJ} [Category.{vDJ} DJ']
    (LJ' : (J' ⥤ C) ⥤ DJ') [LJ'.IsLocalization (W.functorCategory J')]
    (e : J ≌ J') {F : J ⥤ C} (c : Cocone F) {Y : D} (f : L.obj c.pt ⟶ Y) :
    homotopyColimitMap W L LJ' (c.whisker e.functor) f =
      reindexColimitDiagramHomEquiv W L LJ LJ' e F Y (homotopyColimitMap W L LJ c f) := by
  simp [reindexColimitDiagramHomEquiv, reindexConstIso, reindexCompositeConstIso,
    reindexDiagramIso, reindexLocalizerMorphism, homotopyColimitMap,
    homotopyColimitCoconeι, Category.assoc, reindex_cancel]

/-- Homotopy-colimit cocones are invariant under equivalences of index categories. -/
theorem isHomotopyColimitCocone_reindex_iff (W : MorphismProperty C)
    (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]
    {DJ' : Type uDJ} [Category.{vDJ} DJ']
    (LJ' : (J' ⥤ C) ⥤ DJ') [LJ'.IsLocalization (W.functorCategory J')]
    (e : J ≌ J') {F : J ⥤ C} (c : Cocone F) :
    IsHomotopyColimitCocone W L LJ c ↔ IsHomotopyColimitCocone W L LJ' (c.whisker e.functor) := by
  apply forall_congr' fun Y ↦ ?_
  exact (Equiv.bijective_iff_of_intertwine (Equiv.refl _)
    (reindexColimitDiagramHomEquiv W L LJ LJ' e F Y)
    (reindexColimitMap W L LJ LJ' e c)).symm

/-- Transport of the localized diagram Hom types used by a homotopy-limit universal property. -/
private def reindexLimitDiagramHomEquiv (W : MorphismProperty C)
    (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]
    {DJ' : Type uDJ} [Category.{vDJ} DJ']
    (LJ' : (J' ⥤ C) ⥤ DJ') [LJ'.IsLocalization (W.functorCategory J')]
    (e : J ≌ J') (F : J ⥤ C) (Y : D) :
    ((homotopyConst W L LJ').obj Y ⟶ LJ'.obj (e.functor ⋙ F)) ≃
      ((homotopyConst W L LJ).obj Y ⟶ LJ.obj F) :=
  (Functor.FullyFaithful.ofFullyFaithful
    ((reindexLocalizerMorphism W e).localizedFunctor LJ' LJ)).homEquiv.trans
    (Iso.homCongr ((reindexConstIso W L LJ LJ' e).app Y)
      (reindexDiagramIso W LJ LJ' e).app F)

/-- The Hom map of a reindexed cone is the transported Hom map of the original cone. -/
private lemma reindexLimitMap (W : MorphismProperty C)
    (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]
    {DJ' : Type uDJ} [Category.{vDJ} DJ']
    (LJ' : (J' ⥤ C) ⥤ DJ') [LJ'.IsLocalization (W.functorCategory J')]
    (e : J ≌ J') {F : J ⥤ C} (c : Cone F) {Y : D} (f : Y ⟶ L.obj c.pt) :
    homotopyLimitMap W L LJ' (c.whisker e.functor) f =
      reindexLimitDiagramHomEquiv W L LJ LJ' e F Y (homotopyLimitMap W L LJ c f) := by
  simp [reindexLimitDiagramHomEquiv, reindexConstIso, reindexCompositeConstIso,
    reindexDiagramIso, reindexLocalizerMorphism, homotopyLimitMap,
    homotopyLimitConeπ, Category.assoc, reindex_cancel]

/-- Homotopy-limit cones are invariant under equivalences of index categories. -/
theorem isHomotopyLimitCone_reindex_iff (W : MorphismProperty C)
    (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]
    {DJ' : Type uDJ} [Category.{vDJ} DJ']
    (LJ' : (J' ⥤ C) ⥤ DJ') [LJ'.IsLocalization (W.functorCategory J')]
    (e : J ≌ J') {F : J ⥤ C} (c : Cone F) :
    IsHomotopyLimitCone W L LJ c ↔ IsHomotopyLimitCone W L LJ' (c.whisker e.functor) := by
  apply forall_congr' fun Y ↦ ?_
  exact (Equiv.bijective_iff_of_intertwine (Equiv.refl _)
    (reindexLimitDiagramHomEquiv W L LJ LJ' e F Y)
    (reindexLimitMap W L LJ LJ' e c)).symm

/-! ### Flipping a square -/

/-- The involutive equivalence exchanging the two outer objects of a walking span. -/
private def walkingSpanSwap : WalkingSpan ≌ WalkingSpan :=
  WidePushoutShape.equivalenceOfEquiv WalkingPair WalkingPair.swap

/-- The involutive equivalence exchanging the two outer objects of a walking cospan. -/
private def walkingCospanSwap : WalkingCospan ≌ WalkingCospan :=
  WidePullbackShape.equivalenceOfEquiv WalkingPair WalkingPair.swap

/-- Reindexing a span by `walkingSpanSwap` exchanges its two legs. -/
private lemma walkingSpanSwap_span (sq : Square C) :
    walkingSpanSwap.functor ⋙ span sq.f₁₂ sq.f₁₃ = span sq.f₁₃ sq.f₁₂ := by
  apply Functor.ext
  · intro j
    cases j <;> rfl
  · intro X Y f
    cases f <;> rfl

/-- Reindexing a cospan by `walkingCospanSwap` exchanges its two legs. -/
private lemma walkingCospanSwap_cospan (sq : Square C) :
    walkingCospanSwap.functor ⋙ cospan sq.f₂₄ sq.f₃₄ = cospan sq.f₃₄ sq.f₂₄ := by
  apply Functor.ext
  · intro j
    cases j <;> rfl
  · intro X Y f
    cases f <;> rfl

/-- Reindexing a pushout cocone by `walkingSpanSwap` gives the cocone of the flipped square. -/
private lemma walkingSpanSwap_pushoutCocone (sq : Square C) :
    sq.pushoutCocone.whisker walkingSpanSwap = sq.flip.pushoutCocone := by
  cases sq
  rfl

/-- Reindexing a pullback cone by `walkingCospanSwap` gives the cone of the flipped square. -/
private lemma walkingCospanSwap_pullbackCone (sq : Square C) :
    sq.pullbackCone.whisker walkingCospanSwap = sq.flip.pullbackCone := by
  cases sq
  rfl

/-- Homotopy-cocartesianness is invariant under flipping the square. -/
theorem isHomotopyCocartesian_flip_iff {W : MorphismProperty C}
    {L : C ⥤ D} [L.IsLocalization W]
    {LJ : (WalkingSpan ⥤ C) ⥤ DJ} [LJ.IsLocalization (W.functorCategory WalkingSpan)]
    (sq : Square C) : IsHomotopyCocartesian W L LJ sq.flip ↔ IsHomotopyCocartesian W L LJ sq := by
  unfold IsHomotopyCocartesian
  simpa only [walkingSpanSwap_pushoutCocone] using
    (isHomotopyColimitCocone_reindex_iff W L LJ LJ walkingSpanSwap sq.pushoutCocone).symm

/-- Homotopy-cartesianness is invariant under flipping the square. -/
theorem isHomotopyCartesian_flip_iff {W : MorphismProperty C}
    {L : C ⥤ D} [L.IsLocalization W]
    {LJ : (WalkingCospan ⥤ C) ⥤ DJ} [LJ.IsLocalization (W.functorCategory WalkingCospan)]
    (sq : Square C) : IsHomotopyCartesian W L LJ sq.flip ↔ IsHomotopyCartesian W L LJ sq := by
  unfold IsHomotopyCartesian
  simpa only [walkingCospanSwap_pullbackCone] using
    (isHomotopyLimitCone_reindex_iff W L LJ LJ walkingCospanSwap sq.pullbackCone).symm

end CategoryTheory.Square
