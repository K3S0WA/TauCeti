/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Brown

import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant

/-!
# Composition of left derived functors

For functors between model categories which preserve cofibrant objects and send trivial
cofibrations between cofibrant objects to weak equivalences, composition is compatible with left
derivation. The counit for the composite is obtained by whiskering the two given counits. Its
component at `X` is `LF'.map (α.app X) ≫ α'.app (F.obj X)`.

Brown's lemma supplies the derivability input for the composite, and invertibility of the two
counits on cofibrant objects proves that this composite counit is a left derived counit. The
result specializes to the canonical total left derived functors and their canonical counits.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.6.
* M. Hovey, *Model categories*, Theorem 1.3.7.
-/

public section

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra

universe v₁ v₂ v₃ w₁ w₂ w₃ u₁ u₂ u₃ z₁ z₂ z₃

section Counit

variable {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃]
  {H₁ : Type z₁} [Category.{w₁} H₁]
  {H₂ : Type z₂} [Category.{w₂} H₂]
  {H₃ : Type z₃} [Category.{w₃} H₃]

/-- The counit for the composite of two left derived functors. Given
`α : L₁ ⋙ LF ⟶ F ⋙ L₂` and `α' : L₂ ⋙ LF' ⟶ F' ⋙ L₃`, this is
a natural transformation `L₁ ⋙ (LF ⋙ LF') ⟶ (F ⋙ F') ⋙ L₃`. At `X`, it is
`LF'.map (α.app X) ≫ α'.app (F.obj X)`. -/
def leftDerivedCompCounit
    (L₁ : C₁ ⥤ H₁) (F : C₁ ⥤ C₂) (F' : C₂ ⥤ C₃)
    (L₂ : C₂ ⥤ H₂) (L₃ : C₃ ⥤ H₃)
    (LF : H₁ ⥤ H₂) (LF' : H₂ ⥤ H₃)
    (α : L₁ ⋙ LF ⟶ F ⋙ L₂) (α' : L₂ ⋙ LF' ⟶ F' ⋙ L₃) :
    L₁ ⋙ (LF ⋙ LF') ⟶ (F ⋙ F') ⋙ L₃ :=
  (Functor.associator L₁ LF LF').inv ≫ Functor.whiskerRight α LF' ≫
    (Functor.associator F L₂ LF').hom ≫ Functor.whiskerLeft F α' ≫
    (Functor.associator F F' L₃).inv

@[reassoc (attr := simp)]
lemma leftDerivedCompCounit_app
    (L₁ : C₁ ⥤ H₁) (F : C₁ ⥤ C₂) (F' : C₂ ⥤ C₃)
    (L₂ : C₂ ⥤ H₂) (L₃ : C₃ ⥤ H₃)
    (LF : H₁ ⥤ H₂) (LF' : H₂ ⥤ H₃)
    (α : L₁ ⋙ LF ⟶ F ⋙ L₂) (α' : L₂ ⋙ LF' ⟶ F' ⋙ L₃) (X : C₁) :
    (leftDerivedCompCounit L₁ F F' L₂ L₃ LF LF' α α').app X =
      LF'.map (α.app X) ≫ α'.app (F.obj X) := by
  simp [leftDerivedCompCounit]

end Counit

section LeftDerived

variable {C₁ : Type u₁} [Category.{v₁} C₁] [ModelCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [ModelCategory C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [ModelCategory C₃]
  {H₁ : Type z₁} [Category.{w₁} H₁]
  {H₂ : Type z₂} [Category.{w₂} H₂]
  {H₃ : Type z₃} [Category.{w₃} H₃]

/-- The common restricted-Brown input: a functor sending cofibrations which are weak equivalences
between cofibrant objects to weak equivalences is derived on cofibrant objects after composition
with a localization. -/
private lemma cofibrantObject_derives_comp_of_preserves
    (F : C₁ ⥤ C₂) (L₂ : C₂ ⥤ H₂) [L₂.IsLocalization (weakEquivalences C₂)]
    (hF : ∀ ⦃X Y : C₁⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → weakEquivalences C₂ (F.map f)) :
    (CofibrantObject.localizerMorphism C₁).Derives (F ⋙ L₂) :=
  CofibrantObject.localizerMorphism_derives_comp F (weakEquivalences C₂) L₂ hF

/-- Composition of left derived functors for functors preserving cofibrant objects and trivial
cofibrations between them. Explicitly, `hF_obj` and `hF'_obj` assert preservation of cofibrant
objects, while `hF` and `hF'` assert that a cofibration and weak equivalence between cofibrant
objects is sent to a weak equivalence. The localizers `L₁`, `L₂`, `L₃` are arbitrary, and
`(LF, α)` and `(LF', α')` are left derived pairs. The composite pair has the named counit
`leftDerivedCompCounit`. -/
theorem isLeftDerivedFunctor_comp_of_preserves
    (F : C₁ ⥤ C₂) (F' : C₂ ⥤ C₃)
    (hF_obj : ∀ X, IsCofibrant X → IsCofibrant (F.obj X))
    (hF : ∀ ⦃X Y : C₁⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → weakEquivalences C₂ (F.map f))
    (_hF'_obj : ∀ X, IsCofibrant X → IsCofibrant (F'.obj X))
    (hF' : ∀ ⦃X Y : C₂⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → weakEquivalences C₃ (F'.map f))
    (L₁ : C₁ ⥤ H₁) [L₁.IsLocalization (weakEquivalences C₁)]
    (L₂ : C₂ ⥤ H₂) [L₂.IsLocalization (weakEquivalences C₂)]
    (L₃ : C₃ ⥤ H₃) [L₃.IsLocalization (weakEquivalences C₃)]
    (LF : H₁ ⥤ H₂) (LF' : H₂ ⥤ H₃)
    (α : L₁ ⋙ LF ⟶ F ⋙ L₂) (α' : L₂ ⋙ LF' ⟶ F' ⋙ L₃)
    [LF.IsLeftDerivedFunctor α (weakEquivalences C₁)]
    [LF'.IsLeftDerivedFunctor α' (weakEquivalences C₂)] :
    (LF ⋙ LF').IsLeftDerivedFunctor
      (leftDerivedCompCounit L₁ F F' L₂ L₃ LF LF' α α') (weakEquivalences C₁) := by
  let h₁ := cofibrantObject_derives_comp_of_preserves F L₂ hF
  let h₂ := cofibrantObject_derives_comp_of_preserves F' L₃ hF'
  let hcomp : (CofibrantObject.localizerMorphism C₁).Derives ((F ⋙ F') ⋙ L₃) :=
    cofibrantObject_derives_comp_of_preserves (F ⋙ F') L₃ (fun {X Y} f hX hY hf hwe ↦ by
      let _ : IsCofibrant (F.obj X) := hF_obj X hX
      let _ : IsCofibrant (F.obj Y) := hF_obj Y hY
      let _ : WeakEquivalence (F.map f) := (weakEquivalence_iff _).2 (hF f hX hY hf hwe)
      exact map_mem_of_weakEquivalence_of_isCofibrant F' (weakEquivalences C₃) hF'
        (F.map f))
  apply hcomp.isLeftDerivedFunctor_of_isIso
  intro X
  -- The cofibrant localizer's functor is the full-subcategory inclusion.
  change IsIso ((leftDerivedCompCounit L₁ F F' L₂ L₃ LF LF' α α').app X.obj)
  let _ : IsIso (α.app X.obj) := h₁.isIso' α X
  let _ : IsCofibrant (F.obj X.obj) := hF_obj X.obj X.property
  let _ : IsIso (α'.app (F.obj X.obj)) :=
    h₂.isIso' α' (CofibrantObject.mk (F.obj X.obj))
  rw [leftDerivedCompCounit_app]
  infer_instance

/-- The identity functor is a concrete example for the generic hypotheses: preservation of
cofibrant objects is literally the identity on propositions, and the restricted map hypothesis is
the given weak equivalence above. No Quillen-functor assumption is used. -/
example {C : Type u₁} [Category.{v₁} C] [ModelCategory C] :
    let W := weakEquivalences C
    (𝟭 W.Localization ⋙ 𝟭 W.Localization).IsLeftDerivedFunctor
      (leftDerivedCompCounit W.Q (𝟭 C) (𝟭 C) W.Q W.Q _ _ (𝟙 W.Q) (𝟙 W.Q)) W := by
  dsimp only
  let _ : (𝟭 (weakEquivalences C).Localization).IsLeftDerivedFunctor
      (𝟙 (weakEquivalences C).Q) (weakEquivalences C) :=
    Functor.isLeftDerivedFunctor_of_inverts (weakEquivalences C) _ (Iso.refl _)
  exact isLeftDerivedFunctor_comp_of_preserves (𝟭 C) (𝟭 C) (fun _ hX ↦ hX)
    (fun {_ _} _ _ _ _ hwe ↦ (weakEquivalence_iff _).1 hwe) (fun _ hX ↦ hX)
    (fun {_ _} _ _ _ _ hwe ↦ (weakEquivalence_iff _).1 hwe)
    (weakEquivalences C).Q (weakEquivalences C).Q (weakEquivalences C).Q _ _ _ _

/-- The canonical total left derived functors compose under the same hypotheses as in
`isLeftDerivedFunctor_comp_of_preserves`: both functors preserve cofibrant objects and send
cofibrations which are weak equivalences between cofibrant objects to weak equivalences. Brown's
lemma supplies the two existence instances needed for the canonical constructions. The
conclusion uses precisely the two standard total-left-derived counits and their named composite
`leftDerivedCompCounit`. -/
theorem isLeftDerivedFunctor_totalLeftDerived_comp_of_preserves
    (F : C₁ ⥤ C₂) (F' : C₂ ⥤ C₃)
    (hF_obj : ∀ X, IsCofibrant X → IsCofibrant (F.obj X))
    (hF : ∀ ⦃X Y : C₁⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → weakEquivalences C₂ (F.map f))
    (_hF'_obj : ∀ X, IsCofibrant X → IsCofibrant (F'.obj X))
    (hF' : ∀ ⦃X Y : C₂⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → weakEquivalences C₃ (F'.map f))
    (L₁ : C₁ ⥤ H₁) [L₁.IsLocalization (weakEquivalences C₁)]
    (L₂ : C₂ ⥤ H₂) [L₂.IsLocalization (weakEquivalences C₂)]
    (L₃ : C₃ ⥤ H₃) [L₃.IsLocalization (weakEquivalences C₃)] :
    let _ : (F ⋙ L₂).HasLeftDerivedFunctor (weakEquivalences C₁) := by
      let h := CofibrantObject.localizerMorphism_derives_comp F
        (weakEquivalences C₂) L₂ hF
      let _ := h.hasPointwiseLeftDerivedFunctor
      exact Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor
        (F ⋙ L₂) (weakEquivalences C₁)
    let _ : (F' ⋙ L₃).HasLeftDerivedFunctor (weakEquivalences C₂) := by
      let h := CofibrantObject.localizerMorphism_derives_comp F'
        (weakEquivalences C₃) L₃ hF'
      let _ := h.hasPointwiseLeftDerivedFunctor
      exact Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor
        (F' ⋙ L₃) (weakEquivalences C₂)
    ((F ⋙ L₂).totalLeftDerived L₁ (weakEquivalences C₁) ⋙
      (F' ⋙ L₃).totalLeftDerived L₂ (weakEquivalences C₂)).IsLeftDerivedFunctor
        (leftDerivedCompCounit L₁ F F' L₂ L₃ _ _
          ((F ⋙ L₂).totalLeftDerivedCounit L₁ (weakEquivalences C₁))
          ((F' ⋙ L₃).totalLeftDerivedCounit L₂ (weakEquivalences C₂)))
        (weakEquivalences C₁) := by
  exact isLeftDerivedFunctor_comp_of_preserves F F' hF_obj hF _hF'_obj hF' L₁ L₂ L₃ _ _ _ _

end LeftDerived

end HomotopicalAlgebra
