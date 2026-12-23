/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Brown
public import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives
public import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Product

/-!
# Deriving bifunctors on cofibrant objects

A bifunctor between model categories, followed by a localization of its target, is derived by the
product of the cofibrant derivability structures when each fixed cofibrant variable satisfies
Brown's hypothesis. Consequently it has a left derived bifunctor, and every candidate left derived
bifunctor is characterized by its components at pairs of cofibrant objects.
-/

public section

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {C₁ : Type u₁} [Category.{v₁} C₁] [ModelCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [ModelCategory C₂]
  {E : Type u₃} [Category.{v₃} E] {H : Type u₄} [Category.{v₄} H]
  (F : C₁ ⥤ C₂ ⥤ E) (W_E : MorphismProperty E)
  [W_E.ContainsIdentities] [W_E.HasTwoOutOfThreeProperty]
  (L_E : E ⥤ H) [L_E.IsLocalization W_E]

/-- Brown's hypothesis in each variable makes the product of the cofibrant localizer morphisms
derive the uncurried bifunctor followed by localization. -/
theorem CofibrantObject.prod_localizerMorphism_derives_uncurry_comp
    (hF₁ : ∀ (X₁ : C₁), IsCofibrant X₁ → ∀ ⦃X₂ Y₂ : C₂⦄ (f : X₂ ⟶ Y₂),
      IsCofibrant X₂ → IsCofibrant Y₂ → Cofibration f → WeakEquivalence f →
        W_E ((F.obj X₁).map f))
    (hF₂ : ∀ (X₂ : C₂), IsCofibrant X₂ → ∀ ⦃X₁ Y₁ : C₁⦄ (f : X₁ ⟶ Y₁),
      IsCofibrant X₁ → IsCofibrant Y₁ → Cofibration f → WeakEquivalence f →
        W_E ((F.flip.obj X₂).map f)) :
    ((CofibrantObject.localizerMorphism C₁).prod
      (CofibrantObject.localizerMorphism C₂)).Derives (Functor.uncurry.obj F ⋙ L_E) := by
  intro X Y f hf
  have hf₁ : WeakEquivalence f.1.hom :=
    (weakEquivalence_iff_of_objectProperty _ f.1).1 ((weakEquivalence_iff f.1).2 hf.1)
  have hf₂ : WeakEquivalence f.2.hom :=
    (weakEquivalence_iff_of_objectProperty _ f.2).1 ((weakEquivalence_iff f.2).2 hf.2)
  have h₁ : W_E ((F.map f.1.hom).app X.2.obj) := by
    let _ := hf₁
    exact map_mem_of_weakEquivalence_of_isCofibrant (F.flip.obj X.2.obj) W_E
      (fun {_ _} g hX hY hCof hwe ↦ hF₂ X.2.obj X.2.property g hX hY hCof hwe) f.1.hom
  have h₂ : W_E ((F.obj Y.1.obj).map f.2.hom) := by
    let _ := hf₂
    exact map_mem_of_weakEquivalence_of_isCofibrant (F.obj Y.1.obj) W_E
      (fun {_ _} g hX hY hCof hwe ↦ hF₁ Y.1.obj Y.1.property g hX hY hCof hwe) f.2.hom
  have := Localization.inverts L_E W_E _ h₁
  have := Localization.inverts L_E W_E _ h₂
  change IsIso (L_E.map ((F.map f.1.hom).app X.2.obj ≫ (F.obj Y.1.obj).map f.2.hom))
  rw [L_E.map_comp]
  infer_instance

/-- The product cofibrant localizer also derives the bifunctor postcomposed by localization. -/
theorem CofibrantObject.prod_localizerMorphism_derives_uncurry_postcompose
    (hF₁ : ∀ (X₁ : C₁), IsCofibrant X₁ → ∀ ⦃X₂ Y₂ : C₂⦄ (f : X₂ ⟶ Y₂),
      IsCofibrant X₂ → IsCofibrant Y₂ → Cofibration f → WeakEquivalence f →
        W_E ((F.obj X₁).map f))
    (hF₂ : ∀ (X₂ : C₂), IsCofibrant X₂ → ∀ ⦃X₁ Y₁ : C₁⦄ (f : X₁ ⟶ Y₁),
      IsCofibrant X₁ → IsCofibrant Y₁ → Cofibration f → WeakEquivalence f →
        W_E ((F.flip.obj X₂).map f)) :
    ((CofibrantObject.localizerMorphism C₁).prod
      (CofibrantObject.localizerMorphism C₂)).Derives
        (Functor.uncurry.obj (F ⋙ (Functor.whiskeringRight C₂ E H).obj L_E)) :=
  (MorphismProperty.IsInvertedBy.iff_of_iso _
    (Functor.isoWhiskerLeft _ (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩; simp) :
        Functor.uncurry.obj (F ⋙ (Functor.whiskeringRight C₂ E H).obj L_E) ≅
          Functor.uncurry.obj F ⋙ L_E))).2
    (CofibrantObject.prod_localizerMorphism_derives_uncurry_comp F W_E L_E hF₁ hF₂)

/-- Under Brown's hypothesis in each variable, the postcomposed bifunctor has a left derived
bifunctor with respect to the weak equivalences in the two source model categories. -/
theorem hasLeftDerivedFunctor₂_of_cofibrant
    (hF₁ : ∀ (X₁ : C₁), IsCofibrant X₁ → ∀ ⦃X₂ Y₂ : C₂⦄ (f : X₂ ⟶ Y₂),
      IsCofibrant X₂ → IsCofibrant Y₂ → Cofibration f → WeakEquivalence f →
        W_E ((F.obj X₁).map f))
    (hF₂ : ∀ (X₂ : C₂), IsCofibrant X₂ → ∀ ⦃X₁ Y₁ : C₁⦄ (f : X₁ ⟶ Y₁),
      IsCofibrant X₁ → IsCofibrant Y₁ → Cofibration f → WeakEquivalence f →
        W_E ((F.flip.obj X₂).map f)) :
    (F ⋙ (Functor.whiskeringRight C₂ E H).obj L_E).HasLeftDerivedFunctor₂
      (weakEquivalences C₁) (weakEquivalences C₂) := by
  have h := CofibrantObject.prod_localizerMorphism_derives_uncurry_postcompose F W_E L_E hF₁ hF₂
  let _ := h.hasPointwiseLeftDerivedFunctor
  exact Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor _ _

/-- A candidate left derived bifunctor is characterized exactly by its components at pairs of
cofibrant objects. -/
theorem isLeftDerivedFunctor₂_iff_isIso_app_app_of_isCofibrant
    {D₁ : Type u₅} [Category.{v₅} D₁] {D₂ : Type u₆} [Category.{v₆} D₂]
    (L₁ : C₁ ⥤ D₁) [L₁.IsLocalization (weakEquivalences C₁)]
    (L₂ : C₂ ⥤ D₂) [L₂.IsLocalization (weakEquivalences C₂)]
    (LF : D₁ ⥤ D₂ ⥤ H)
    (α : (((Functor.whiskeringLeft₂ H).obj L₁).obj L₂).obj LF ⟶
      F ⋙ (Functor.whiskeringRight C₂ E H).obj L_E)
    (hF₁ : ∀ (X₁ : C₁), IsCofibrant X₁ → ∀ ⦃X₂ Y₂ : C₂⦄ (f : X₂ ⟶ Y₂),
      IsCofibrant X₂ → IsCofibrant Y₂ → Cofibration f → WeakEquivalence f →
        W_E ((F.obj X₁).map f))
    (hF₂ : ∀ (X₂ : C₂), IsCofibrant X₂ → ∀ ⦃X₁ Y₁ : C₁⦄ (f : X₁ ⟶ Y₁),
      IsCofibrant X₁ → IsCofibrant Y₁ → Cofibration f → WeakEquivalence f →
        W_E ((F.flip.obj X₂).map f)) :
    LF.IsLeftDerivedFunctor₂ α (weakEquivalences C₁) (weakEquivalences C₂) ↔
      ∀ (X₁ : C₁) (X₂ : C₂), IsCofibrant X₁ → IsCofibrant X₂ →
        IsIso ((α.app X₁).app X₂) := by
  have h := CofibrantObject.prod_localizerMorphism_derives_uncurry_postcompose F W_E L_E hF₁ hF₂
  rw [Functor.IsLeftDerivedFunctor₂, h.isLeftDerivedFunctor_iff_isIso]
  constructor
  · intro hα X₁ X₂ hX₁ hX₂
    let _ : IsCofibrant X₁ := hX₁
    let _ : IsCofibrant X₂ := hX₂
    -- The localizer inclusions evaluate cofibrant wrappers to their underlying objects.
    change IsIso ((α.app ((CofibrantObject.localizerMorphism C₁).functor.obj
      (CofibrantObject.mk X₁))).app ((CofibrantObject.localizerMorphism C₂).functor.obj
        (CofibrantObject.mk X₂)))
    exact hα (CofibrantObject.mk X₁, CofibrantObject.mk X₂)
  · intro hα X
    rcases X with ⟨X₁, X₂⟩
    change IsIso ((α.app X₁.obj).app X₂.obj)
    exact hα X₁.obj X₂.obj X₁.property X₂.property

end HomotopicalAlgebra
