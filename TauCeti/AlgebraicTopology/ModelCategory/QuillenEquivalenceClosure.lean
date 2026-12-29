/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.QuillenEquivalence

/-!
# Closure properties of Quillen equivalences

A left Quillen functor induces a localizer morphism between the categories of cofibrant objects.
Its composite with the cofibrant inclusion is the restricted localizer morphism defining a Quillen
equivalence. Localization uniqueness identifies the induced functor of a composite localizer
morphism with the composite of the induced functors. Two-out-of-three for equivalences of
categories then gives all three closure cases for composable Quillen adjunctions.

The identity adjunction between model structures with the same weak equivalences is also a
Quillen equivalence whenever it is Quillen, by the direct adjunct criterion.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Functor

namespace CategoryTheory.LocalizerMorphism

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C₁ : Type u₁} [Category.{v₁} C₁] {W₁ : MorphismProperty C₁}
  {C₂ : Type u₂} [Category.{v₂} C₂] {W₂ : MorphismProperty C₂}
  {C₃ : Type u₃} [Category.{v₃} C₃] {W₃ : MorphismProperty C₃}

noncomputable section

/-- The induced functor of a composite localizer morphism is the composite of the induced
functors, by the uniqueness of localization lifts. -/
private noncomputable def localizedFunctorCompIso (Φ : LocalizerMorphism W₁ W₂)
    (Ψ : LocalizerMorphism W₂ W₃) :
    (Φ.comp Ψ).localizedFunctor W₁.Q W₃.Q ≅
      Φ.localizedFunctor W₁.Q W₂.Q ⋙ Ψ.localizedFunctor W₂.Q W₃.Q := by
  let KΦ := Φ.localizedFunctor W₁.Q W₂.Q
  let KΨ := Ψ.localizedFunctor W₂.Q W₃.Q
  let K := (Φ.comp Ψ).localizedFunctor W₁.Q W₃.Q
  let _ : Localization.Lifting W₁.Q W₁
      ((Φ.functor ⋙ W₂.Q) ⋙ KΨ) (KΦ ⋙ KΨ) := inferInstance
  let e : (Φ.functor ⋙ W₂.Q) ⋙ KΨ ≅ (Φ.functor ⋙ Ψ.functor) ⋙ W₃.Q :=
    calc
      _ ≅ Φ.functor ⋙ (W₂.Q ⋙ KΨ) := Functor.associator _ _ _
      _ ≅ Φ.functor ⋙ (Ψ.functor ⋙ W₃.Q) :=
        Functor.isoWhiskerLeft _ (CatCommSq.iso Ψ.functor W₂.Q W₃.Q KΨ).symm
      _ ≅ (Φ.functor ⋙ Ψ.functor) ⋙ W₃.Q := (Functor.associator _ _ _).symm
  let _ : Localization.Lifting W₁.Q W₁ ((Φ.comp Ψ).functor ⋙ W₃.Q) (KΦ ⋙ KΨ) :=
    Localization.Lifting.ofIsos W₁.Q W₁ e (Iso.refl _)
  exact Localization.liftNatIso W₁.Q W₁ ((Φ.comp Ψ).functor ⋙ W₃.Q)
    ((Φ.comp Ψ).functor ⋙ W₃.Q) K (KΦ ⋙ KΨ) (Iso.refl _)

/-- Cancel a localized equivalence on the left of a composite localized equivalence. -/
private lemma isLocalizedEquivalence_of_comp_left (Φ : LocalizerMorphism W₁ W₂)
    (Ψ : LocalizerMorphism W₂ W₃)
    [Φ.IsLocalizedEquivalence] [(Φ.comp Ψ).IsLocalizedEquivalence] :
    Ψ.IsLocalizedEquivalence := by
  let KΦ := Φ.localizedFunctor W₁.Q W₂.Q
  let KΨ := Ψ.localizedFunctor W₂.Q W₃.Q
  let K := (Φ.comp Ψ).localizedFunctor W₁.Q W₃.Q
  let _ : KΦ.IsEquivalence := inferInstance
  let _ : K.IsEquivalence := inferInstance
  let _ : (KΦ ⋙ KΨ).IsEquivalence :=
    Functor.isEquivalence_of_iso (localizedFunctorCompIso Φ Ψ)
  exact ⟨Functor.isEquivalence_of_comp_left KΦ KΨ⟩

/-- Cancel a localized equivalence on the right of a composite localized equivalence. -/
private lemma isLocalizedEquivalence_of_comp_right (Φ : LocalizerMorphism W₁ W₂)
    (Ψ : LocalizerMorphism W₂ W₃)
    [Ψ.IsLocalizedEquivalence] [(Φ.comp Ψ).IsLocalizedEquivalence] :
    Φ.IsLocalizedEquivalence := by
  let KΦ := Φ.localizedFunctor W₁.Q W₂.Q
  let KΨ := Ψ.localizedFunctor W₂.Q W₃.Q
  let K := (Φ.comp Ψ).localizedFunctor W₁.Q W₃.Q
  let _ : KΨ.IsEquivalence := inferInstance
  let _ : K.IsEquivalence := inferInstance
  let _ : (KΦ ⋙ KΨ).IsEquivalence :=
    Functor.isEquivalence_of_iso (localizedFunctorCompIso Φ Ψ)
  exact ⟨Functor.isEquivalence_of_comp_right KΦ KΨ⟩

end

end CategoryTheory.LocalizerMorphism

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

universe v v' v'' u u' u''

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {E : Type u''} [Category.{v''} E] [ModelCategory E]
  {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}

noncomputable section

/-- The left adjoint of a Quillen adjunction as a localizer morphism between the full
subcategories of cofibrant objects. -/
def cofibrantLocalizerMorphismToCofibrant (adj : F ⊣ G) [IsLeftQuillen F] :
    LocalizerMorphism (weakEquivalences (CofibrantObject C))
      (weakEquivalences (CofibrantObject D)) where
  functor := (cofibrantObjects D).lift (CofibrantObject.ι ⋙ F) (fun X ↦ by
    let _ := adj.leftAdjoint_preservesColimits
    have hX : IsCofibrant X.obj := X.property
    rw [isCofibrant_iff] at hX
    let _ : Cofibration (initial.to X.obj) := hX
    -- The lifted object is `F` applied to the underlying cofibrant object.
    change IsCofibrant (F.obj X.obj)
    rw [isCofibrant_iff_of_isInitial (F.map (initial.to X.obj))
      (initialIsInitial.isInitialObj F (⊥_ C))]
    infer_instance)
  map X Y f hf := by
    exact adj.cofibrantLocalizerMorphism.map f hf

/-- Postcomposing the cofibrant-object localizer with the cofibrant inclusion recovers the
restricted localizer morphism which defines Quillen equivalences. -/
theorem cofibrantLocalizerMorphismToCofibrant_comp_localizerMorphism
    (adj : F ⊣ G) [IsLeftQuillen F] :
    adj.cofibrantLocalizerMorphismToCofibrant.comp (CofibrantObject.localizerMorphism D) =
      adj.cofibrantLocalizerMorphism := by
  rfl

/-- The cofibrant-object localizers compose to the restricted localizer of the composite
adjunction. Both underlying functors are the same by construction. -/
theorem cofibrantLocalizerMorphismToCofibrant_comp (adj₁ : F ⊣ G) (adj₂ : H ⊣ I)
    [IsLeftQuillen F] [IsLeftQuillen H] :
    adj₁.cofibrantLocalizerMorphismToCofibrant.comp adj₂.cofibrantLocalizerMorphism =
      (adj₁.comp adj₂).cofibrantLocalizerMorphism := by
  rfl

/-- A Quillen equivalence induces an equivalence after localizing both categories of cofibrant
objects, not only after including the target cofibrant objects in the whole target category. -/
theorem IsQuillenEquivalence.isLocalizedEquivalence_toCofibrant {adj : F ⊣ G}
    [IsLeftQuillen F] (h : adj.IsQuillenEquivalence) :
    adj.cofibrantLocalizerMorphismToCofibrant.IsLocalizedEquivalence := by
  let A := adj.cofibrantLocalizerMorphismToCofibrant
  let J := CofibrantObject.localizerMorphism D
  have hc : (A.comp J).IsLocalizedEquivalence := by
    rw [adj.cofibrantLocalizerMorphismToCofibrant_comp_localizerMorphism]
    exact h.isLocalizedEquivalence
  let _ : (A.comp J).IsLocalizedEquivalence := hc
  exact LocalizerMorphism.isLocalizedEquivalence_of_comp_right A J

/-- An equivalence between the localized categories of cofibrant objects induces a Quillen
equivalence after postcomposition with the target's cofibrant inclusion. -/
theorem isQuillenEquivalence_of_isLocalizedEquivalence_toCofibrant {adj : F ⊣ G}
    [IsLeftQuillen F] (h : adj.cofibrantLocalizerMorphismToCofibrant.IsLocalizedEquivalence) :
    adj.IsQuillenEquivalence := by
  let A := adj.cofibrantLocalizerMorphismToCofibrant
  let J := CofibrantObject.localizerMorphism D
  let _ : A.IsLocalizedEquivalence := h
  have hc : (A.comp J).IsLocalizedEquivalence := inferInstance
  rwa [adj.cofibrantLocalizerMorphismToCofibrant_comp_localizerMorphism] at hc

/-- Quillen equivalences are closed under composition of Quillen adjunctions. -/
theorem IsQuillenEquivalence.comp {adj₁ : F ⊣ G} {adj₂ : H ⊣ I}
    [IsLeftQuillen F] [IsLeftQuillen H]
    (h₁ : adj₁.IsQuillenEquivalence) (h₂ : adj₂.IsQuillenEquivalence) :
    (adj₁.comp adj₂).IsQuillenEquivalence := by
  let A := adj₁.cofibrantLocalizerMorphismToCofibrant
  let B := adj₂.cofibrantLocalizerMorphism
  let _ : A.IsLocalizedEquivalence := h₁.isLocalizedEquivalence_toCofibrant
  let _ : B.IsLocalizedEquivalence := h₂.isLocalizedEquivalence
  have hc : (A.comp B).IsLocalizedEquivalence := inferInstance
  rwa [adj₁.cofibrantLocalizerMorphismToCofibrant_comp adj₂] at hc

/-- If a Quillen adjunction and its composite with a second Quillen adjunction are Quillen
equivalences, then the second adjunction is a Quillen equivalence. -/
theorem IsQuillenEquivalence.of_comp_left {adj₁ : F ⊣ G} {adj₂ : H ⊣ I}
    [IsLeftQuillen F] [IsLeftQuillen H]
    (h₁ : adj₁.IsQuillenEquivalence) (hc : (adj₁.comp adj₂).IsQuillenEquivalence) :
    adj₂.IsQuillenEquivalence := by
  let A := adj₁.cofibrantLocalizerMorphismToCofibrant
  let B := adj₂.cofibrantLocalizerMorphism
  let _ : A.IsLocalizedEquivalence := h₁.isLocalizedEquivalence_toCofibrant
  have hcomp : (A.comp B).IsLocalizedEquivalence := by
    rwa [adj₁.cofibrantLocalizerMorphismToCofibrant_comp adj₂]
  let _ : (A.comp B).IsLocalizedEquivalence := hcomp
  exact LocalizerMorphism.isLocalizedEquivalence_of_comp_left A B

/-- If the second of two Quillen adjunctions and their composite are Quillen equivalences, then
the first adjunction is a Quillen equivalence. -/
theorem IsQuillenEquivalence.of_comp_right {adj₁ : F ⊣ G} {adj₂ : H ⊣ I}
    [IsLeftQuillen F] [IsLeftQuillen H]
    (h₂ : adj₂.IsQuillenEquivalence) (hc : (adj₁.comp adj₂).IsQuillenEquivalence) :
    adj₁.IsQuillenEquivalence := by
  let A := adj₁.cofibrantLocalizerMorphismToCofibrant
  let B := adj₂.cofibrantLocalizerMorphism
  let _ : B.IsLocalizedEquivalence := h₂.isLocalizedEquivalence
  have hcomp : (A.comp B).IsLocalizedEquivalence := by
    rwa [adj₁.cofibrantLocalizerMorphismToCofibrant_comp adj₂]
  let _ : (A.comp B).IsLocalizedEquivalence := hcomp
  apply isQuillenEquivalence_of_isLocalizedEquivalence_toCofibrant
  exact LocalizerMorphism.isLocalizedEquivalence_of_comp_right A B

/-- The identity adjunction between two model structures with equal weak equivalences is a
Quillen equivalence whenever the identity functor is left Quillen between them. -/
theorem isQuillenEquivalence_id_of_weakEquivalences_eq {C : Type u} [Category.{v} C]
    (M₁ M₂ : ModelCategory C)
    (hW : @weakEquivalences C _ (@ModelCategory.categoryWithWeakEquivalences C _ M₁) =
      @weakEquivalences C _ (@ModelCategory.categoryWithWeakEquivalences C _ M₂))
    [hQ : @IsLeftQuillen C _ C _
      M₁.categoryWithCofibrations M₁.categoryWithWeakEquivalences
      M₂.categoryWithCofibrations M₂.categoryWithWeakEquivalences (𝟭 C)] :
    @Adjunction.IsQuillenEquivalence C _ M₁ C _ M₂ (𝟭 C) (𝟭 C)
      Adjunction.id hQ := by
  apply (@Adjunction.isQuillenEquivalence_iff_weakEquivalence_homEquiv
    C _ M₁ C _ M₂ (𝟭 C) (𝟭 C) Adjunction.id hQ).2
  intro X Y _hX _hY f
  have hf : ((Adjunction.id : (𝟭 C) ⊣ (𝟭 C)).homEquiv X Y) f = f := by
    rw [Adjunction.homEquiv_apply]
    simp
  rw [hf, weakEquivalence_iff, weakEquivalence_iff]
  -- Expose the two model structures before transporting weakness along `hW`.
  change (@weakEquivalences C _ (@ModelCategory.categoryWithWeakEquivalences C _ M₂)) f ↔
    (@weakEquivalences C _ (@ModelCategory.categoryWithWeakEquivalences C _ M₁)) f
  rw [hW]

end

end CategoryTheory.Adjunction
