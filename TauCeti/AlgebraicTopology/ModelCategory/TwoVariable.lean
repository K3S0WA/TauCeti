/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Brown
public import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives
public import TauCeti.CategoryTheory.Localization.SeparateBifunctor
public import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Product

/-!
# Left derived bifunctors on model categories

Brown's lemma applies in each variable of a bifunctor when the other variable is cofibrant. The
resulting separate inversion witnesses lift through the two constructed localizations. Consequently
the product of the cofibrant derivability structures derives the bifunctor after localization of
its target. Every left derived bifunctor is then characterized by invertibility of its counit at
pairs of cofibrant objects.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Propositions 2.2.7 and 2.3.3.
-/

@[expose] public section

open CategoryTheory MorphismProperty
open CategoryTheory.Functor

namespace HomotopicalAlgebra

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {C₁ : Type u₁} {C₂ : Type u₂} {E : Type u₃} {H : Type u₄}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} E] [Category.{v₄} H]
  [ModelCategory C₁] [ModelCategory C₂]
  (F : C₁ ⥤ C₂ ⥤ E) (W_E : MorphismProperty E)
  [W_E.ContainsIdentities] [W_E.HasTwoOutOfThreeProperty]
  (L_E : E ⥤ H) [L_E.IsLocalization W_E]

/-- The product of the cofibrant localizer morphisms derives the uncurried bifunctor followed by
localization. The two inputs are Brown's restricted preservation hypotheses in the second and
first variables respectively. -/
theorem CofibrantObject.prod_localizerMorphism_derives_uncurry_comp
    (hF₁ : ∀ (X₁ : C₁), IsCofibrant X₁ →
      ∀ ⦃X Y : C₂⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.obj X₁).map f))
    (hF₂ : ∀ (X₂ : C₂), IsCofibrant X₂ →
      ∀ ⦃X Y : C₁⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.flip.obj X₂).map f)) :
    ((CofibrantObject.localizerMorphism C₁).prod
      (CofibrantObject.localizerMorphism C₂)).Derives (uncurry.obj F ⋙ L_E) := by
  let Φ₁ := CofibrantObject.localizerMorphism C₁
  let Φ₂ := CofibrantObject.localizerMorphism C₂
  let F₀ := (((whiskeringLeft₂ H).obj Φ₁.functor).obj Φ₂.functor).obj
    (F ⋙ (whiskeringRight C₂ E H).obj L_E)
  have h₂ (X₁ : CofibrantObject C₁) :
      (weakEquivalences (CofibrantObject C₂)).IsInvertedBy (F₀.obj X₁) := by
    have h := CofibrantObject.localizerMorphism_derives_comp
      (F.obj X₁.obj) W_E L_E (hF₁ X₁.obj X₁.property)
    exact h
  have h₁ (X₂ : CofibrantObject C₂) :
      (weakEquivalences (CofibrantObject C₁)).IsInvertedBy (F₀.flip.obj X₂) := by
    have h := CofibrantObject.localizerMorphism_derives_comp
      (F.flip.obj X₂.obj) W_E L_E (hF₂ X₂.obj X₂.property)
    exact h
  have h := Localization.isInvertedBy₂_of_separate (F := F₀)
    (W₁ := weakEquivalences (CofibrantObject C₁))
    (W₂ := weakEquivalences (CofibrantObject C₂)) h₁ h₂
  let e : (Φ₁.prod Φ₂).functor ⋙ uncurry.obj F ⋙ L_E ≅ uncurry.obj F₀ :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (by rintro ⟨X₁, X₂⟩ ⟨Y₁, Y₂⟩ ⟨f₁, f₂⟩; simp [F₀, Φ₁, Φ₂,
        LocalizerMorphism.prod, uncurry])
  exact (IsInvertedBy.iff_of_iso _ e).2 h

/-- Postcomposed-bifunctor form of derivation by the product of the cofibrant localizer
morphisms. -/
theorem CofibrantObject.prod_localizerMorphism_derives_postcomp
    (hF₁ : ∀ (X₁ : C₁), IsCofibrant X₁ →
      ∀ ⦃X Y : C₂⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.obj X₁).map f))
    (hF₂ : ∀ (X₂ : C₂), IsCofibrant X₂ →
      ∀ ⦃X Y : C₁⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.flip.obj X₂).map f)) :
    ((CofibrantObject.localizerMorphism C₁).prod
      (CofibrantObject.localizerMorphism C₂)).Derives
        (uncurry.obj (F ⋙ (whiskeringRight C₂ E H).obj L_E)) := by
  let h := CofibrantObject.prod_localizerMorphism_derives_uncurry_comp
    F W_E L_E hF₁ hF₂
  let Φ := (CofibrantObject.localizerMorphism C₁).prod
    (CofibrantObject.localizerMorphism C₂)
  let e : uncurry.obj (F ⋙ (whiskeringRight C₂ E H).obj L_E) ≅
      uncurry.obj F ⋙ L_E := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩; simp [uncurry])
  exact (IsInvertedBy.iff_of_iso _ (Functor.isoWhiskerLeft Φ.functor e)).2 h

/-- The canonical left derived bifunctor on the constructed localizations, obtained from the
product derivability witness. -/
noncomputable def CofibrantObject.leftDerived₂
    (hF₁ : ∀ (X₁ : C₁), IsCofibrant X₁ →
      ∀ ⦃X Y : C₂⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.obj X₁).map f))
    (hF₂ : ∀ (X₂ : C₂), IsCofibrant X₂ →
      ∀ ⦃X Y : C₁⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.flip.obj X₂).map f)) :
    (weakEquivalences C₁).Localization ⥤ (weakEquivalences C₂).Localization ⥤ H := by
  let h := CofibrantObject.prod_localizerMorphism_derives_postcomp F W_E L_E hF₁ hF₂
  let _ := h.hasPointwiseLeftDerivedFunctor
  let _ : (F ⋙ (whiskeringRight C₂ E H).obj L_E).HasLeftDerivedFunctor₂
      (weakEquivalences C₁) (weakEquivalences C₂) :=
    Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor _ _
  exact Functor.leftDerived₂ (F ⋙ (whiskeringRight C₂ E H).obj L_E)
    (weakEquivalences C₁).Q (weakEquivalences C₂).Q
    (weakEquivalences C₁) (weakEquivalences C₂)

/-- The canonical counit of `CofibrantObject.leftDerived₂`. -/
noncomputable def CofibrantObject.leftDerivedCounit₂
    (hF₁ : ∀ (X₁ : C₁), IsCofibrant X₁ →
      ∀ ⦃X Y : C₂⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.obj X₁).map f))
    (hF₂ : ∀ (X₂ : C₂), IsCofibrant X₂ →
      ∀ ⦃X Y : C₁⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.flip.obj X₂).map f)) :
    (((whiskeringLeft₂ H).obj (weakEquivalences C₁).Q).obj
      (weakEquivalences C₂).Q).obj (CofibrantObject.leftDerived₂ F W_E L_E hF₁ hF₂) ⟶
        F ⋙ (whiskeringRight C₂ E H).obj L_E := by
  let h := CofibrantObject.prod_localizerMorphism_derives_postcomp F W_E L_E hF₁ hF₂
  let _ := h.hasPointwiseLeftDerivedFunctor
  let _ : (F ⋙ (whiskeringRight C₂ E H).obj L_E).HasLeftDerivedFunctor₂
      (weakEquivalences C₁) (weakEquivalences C₂) :=
    Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor _ _
  exact Functor.leftDerivedCounit₂ (F ⋙ (whiskeringRight C₂ E H).obj L_E)
    (weakEquivalences C₁).Q (weakEquivalences C₂).Q
    (weakEquivalences C₁) (weakEquivalences C₂)

/-- The named canonical pair is a left derived bifunctor. -/
theorem CofibrantObject.leftDerived₂_isLeftDerivedFunctor₂
    (hF₁ : ∀ (X₁ : C₁), IsCofibrant X₁ →
      ∀ ⦃X Y : C₂⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.obj X₁).map f))
    (hF₂ : ∀ (X₂ : C₂), IsCofibrant X₂ →
      ∀ ⦃X Y : C₁⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.flip.obj X₂).map f)) :
    (CofibrantObject.leftDerived₂ F W_E L_E hF₁ hF₂).IsLeftDerivedFunctor₂
      (CofibrantObject.leftDerivedCounit₂ F W_E L_E hF₁ hF₂)
      (weakEquivalences C₁) (weakEquivalences C₂) := by
  let h := CofibrantObject.prod_localizerMorphism_derives_postcomp F W_E L_E hF₁ hF₂
  let _ := h.hasPointwiseLeftDerivedFunctor
  let _ : (F ⋙ (whiskeringRight C₂ E H).obj L_E).HasLeftDerivedFunctor₂
      (weakEquivalences C₁) (weakEquivalences C₂) :=
    Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor _ _
  -- Under the same existence instance, these are Mathlib's canonical derived pair.
  dsimp [CofibrantObject.leftDerived₂, CofibrantObject.leftDerivedCounit₂]
  infer_instance

/-- The localized bifunctor has a left derived bifunctor with respect to the weak equivalences in
both variables. -/
theorem CofibrantObject.hasLeftDerivedFunctor₂_postcomp
    (hF₁ : ∀ (X₁ : C₁), IsCofibrant X₁ →
      ∀ ⦃X Y : C₂⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.obj X₁).map f))
    (hF₂ : ∀ (X₂ : C₂), IsCofibrant X₂ →
      ∀ ⦃X Y : C₁⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.flip.obj X₂).map f)) :
    (F ⋙ (whiskeringRight C₂ E H).obj L_E).HasLeftDerivedFunctor₂
      (weakEquivalences C₁) (weakEquivalences C₂) := by
  let h := CofibrantObject.prod_localizerMorphism_derives_postcomp F W_E L_E hF₁ hF₂
  let _ := h.hasPointwiseLeftDerivedFunctor
  exact Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor _ _

section Criterion

variable {D₁ : Type u₅} {D₂ : Type u₆} [Category.{v₅} D₁] [Category.{v₆} D₂]
  {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂}
  [L₁.IsLocalization (weakEquivalences C₁)] [L₂.IsLocalization (weakEquivalences C₂)]
  {LF : D₁ ⥤ D₂ ⥤ H}
  (α : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj LF ⟶
    F ⋙ (whiskeringRight C₂ E H).obj L_E)

/-- A candidate is a left derived bifunctor exactly when its counit is invertible at every pair of
cofibrant objects. Both implications apply to an arbitrary candidate `(LF, α)`. -/
theorem CofibrantObject.isLeftDerivedFunctor₂_iff_isIso_of_isCofibrant
    (hF₁ : ∀ (X₁ : C₁), IsCofibrant X₁ →
      ∀ ⦃X Y : C₂⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.obj X₁).map f))
    (hF₂ : ∀ (X₂ : C₂), IsCofibrant X₂ →
      ∀ ⦃X Y : C₁⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
        Cofibration f → WeakEquivalence f → W_E ((F.flip.obj X₂).map f)) :
    LF.IsLeftDerivedFunctor₂ α (weakEquivalences C₁) (weakEquivalences C₂) ↔
      ∀ (X₁ : C₁) (X₂ : C₂), IsCofibrant X₁ → IsCofibrant X₂ →
        IsIso ((α.app X₁).app X₂) := by
  let h := CofibrantObject.prod_localizerMorphism_derives_postcomp F W_E L_E hF₁ hF₂
  rw [Functor.IsLeftDerivedFunctor₂, h.isLeftDerivedFunctor_iff_isIso]
  -- Evaluation on the product localizer reduces to the underlying pair of objects.
  dsimp [whiskeringLeft₂HomEquiv, LocalizerMorphism.prod]
  constructor
  · intro hα X₁ X₂ hX₁ hX₂
    let _ : IsCofibrant X₁ := hX₁
    let _ : IsCofibrant X₂ := hX₂
    exact hα (CofibrantObject.mk X₁, CofibrantObject.mk X₂)
  · rintro hα ⟨X₁, X₂⟩
    exact hα X₁.obj X₂.obj X₁.property X₂.property

end Criterion

end HomotopicalAlgebra
