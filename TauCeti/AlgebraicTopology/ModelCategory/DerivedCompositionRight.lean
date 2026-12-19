/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Brown

import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureFibrant

/-!
# Composition of right derived functors

If two functors between model categories preserve fibrant objects and send trivial fibrations
between fibrant objects to weak equivalences, then the composite of right derived functors of
the two functors is a right derived functor of their composite.  The result applies to arbitrary
right derived pairs, and in particular to the canonical total right derived functors.

The transformation witnessing the composite is assembled from the two given units.  Its component
at `X` is `β'.app (G₁.obj X) ≫ RG'.map (β.app X)`.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.6.
-/

public section

open CategoryTheory

namespace HomotopicalAlgebra

universe v₁ v₂ v₃ w₁ w₂ w₃ u₁ u₂ u₃ t₁ t₂ t₃ v v' v'' u u' u''

/-- The unit exhibiting the composite of two right derived functors as a right derived functor
of the composite.  Here `β : G₁ ⋙ L₂ ⟶ L₁ ⋙ RG` and
`β' : G₂ ⋙ L₃ ⟶ L₂ ⋙ RG'` are the units of the two factors.

The outer associators express the displayed source and target functors without changing their
objects or morphisms. -/
def rightDerivedCompUnit
    {D₁ : Type u₁} [Category.{v₁} D₁] {D₂ : Type u₂} [Category.{v₂} D₂]
    {D₃ : Type u₃} [Category.{v₃} D₃]
    {H₁ : Type t₁} [Category.{w₁} H₁] {H₂ : Type t₂} [Category.{w₂} H₂]
    {H₃ : Type t₃} [Category.{w₃} H₃]
    (G₁ : D₁ ⥤ D₂) (G₂ : D₂ ⥤ D₃)
    (L₁ : D₁ ⥤ H₁) (L₂ : D₂ ⥤ H₂) (L₃ : D₃ ⥤ H₃)
    (RG : H₁ ⥤ H₂) (RG' : H₂ ⥤ H₃)
    (β : G₁ ⋙ L₂ ⟶ L₁ ⋙ RG) (β' : G₂ ⋙ L₃ ⟶ L₂ ⋙ RG') :
    (G₁ ⋙ G₂) ⋙ L₃ ⟶ L₁ ⋙ (RG ⋙ RG') :=
  (Functor.associator G₁ G₂ L₃).hom ≫ Functor.whiskerLeft G₁ β' ≫
    (Functor.associator G₁ L₂ RG').inv ≫ Functor.whiskerRight β RG' ≫
    (Functor.associator L₁ RG RG').hom

/-- The component of `rightDerivedCompUnit` is the second unit followed by the image of the
first unit under the second derived functor. -/
@[simp] lemma rightDerivedCompUnit_app
    {D₁ : Type u₁} [Category.{v₁} D₁] {D₂ : Type u₂} [Category.{v₂} D₂]
    {D₃ : Type u₃} [Category.{v₃} D₃]
    {H₁ : Type t₁} [Category.{w₁} H₁] {H₂ : Type t₂} [Category.{w₂} H₂]
    {H₃ : Type t₃} [Category.{w₃} H₃]
    (G₁ : D₁ ⥤ D₂) (G₂ : D₂ ⥤ D₃)
    (L₁ : D₁ ⥤ H₁) (L₂ : D₂ ⥤ H₂) (L₃ : D₃ ⥤ H₃)
    (RG : H₁ ⥤ H₂) (RG' : H₂ ⥤ H₃)
    (β : G₁ ⋙ L₂ ⟶ L₁ ⋙ RG) (β' : G₂ ⋙ L₃ ⟶ L₂ ⋙ RG') (X : D₁) :
    (rightDerivedCompUnit G₁ G₂ L₁ L₂ L₃ RG RG' β β').app X =
      β'.app (G₁.obj X) ≫ RG'.map (β.app X) := by
  dsimp [rightDerivedCompUnit]
  simp

/-- Brown's fibrant derivability input for a functor preserving trivial fibrations between
fibrant objects, followed by a localization. -/
private lemma fibrantObject_derives_comp_of_preserves
    {D : Type u} [Category.{v} D] [ModelCategory D]
    {C : Type u'} [Category.{v'} C] [ModelCategory C]
    {H : Type u''} [Category.{v''} H]
    (G : D ⥤ C) (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    (hG : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), IsFibrant X → IsFibrant Y →
      Fibration f → WeakEquivalence f → weakEquivalences C (G.map f)) :
    (FibrantObject.localizerMorphism D).Derives (G ⋙ L) :=
  FibrantObject.localizerMorphism_derives_comp G (weakEquivalences C) L
    (fun {_ _} f _ _ _ hf ↦ hG f inferInstance inferInstance inferInstance hf)

/-- Let `G₁ : D₁ ⥤ D₂` and `G₂ : D₂ ⥤ D₃` preserve fibrant objects and
trivial fibrations between fibrant objects, in the sense that the image of every such trivial
fibration is a weak equivalence.  Let `L₁`, `L₂`, and `L₃` be localizations at the respective
weak equivalences.  If `(RG, β)` and `(RG', β')` are right derived functors of `G₁ ⋙ L₂` and
`G₂ ⋙ L₃`, respectively, then `RG ⋙ RG'`, equipped with `rightDerivedCompUnit`, is a right
derived functor of `(G₁ ⋙ G₂) ⋙ L₃`. -/
theorem isRightDerivedFunctor_comp_of_preserves
    {D₁ : Type u₁} [Category.{v₁} D₁] [ModelCategory D₁]
    {D₂ : Type u₂} [Category.{v₂} D₂] [ModelCategory D₂]
    {D₃ : Type u₃} [Category.{v₃} D₃] [ModelCategory D₃]
    {H₁ : Type t₁} [Category.{w₁} H₁] {H₂ : Type t₂} [Category.{w₂} H₂]
    {H₃ : Type t₃} [Category.{w₃} H₃]
    (G₁ : D₁ ⥤ D₂) (G₂ : D₂ ⥤ D₃)
    (L₁ : D₁ ⥤ H₁) [L₁.IsLocalization (weakEquivalences D₁)]
    (L₂ : D₂ ⥤ H₂) [L₂.IsLocalization (weakEquivalences D₂)]
    (L₃ : D₃ ⥤ H₃) [L₃.IsLocalization (weakEquivalences D₃)]
    (RG : H₁ ⥤ H₂) (RG' : H₂ ⥤ H₃)
    (β : G₁ ⋙ L₂ ⟶ L₁ ⋙ RG) (β' : G₂ ⋙ L₃ ⟶ L₂ ⋙ RG')
    [RG.IsRightDerivedFunctor β (weakEquivalences D₁)]
    [RG'.IsRightDerivedFunctor β' (weakEquivalences D₂)]
    (hG₁obj : ∀ X, IsFibrant X → IsFibrant (G₁.obj X))
    (hG₁restricted : ∀ ⦃X Y : D₁⦄ (f : X ⟶ Y), IsFibrant X → IsFibrant Y →
      Fibration f → WeakEquivalence f → weakEquivalences D₂ (G₁.map f))
    (_hG₂obj : ∀ X, IsFibrant X → IsFibrant (G₂.obj X))
    (hG₂restricted : ∀ ⦃X Y : D₂⦄ (f : X ⟶ Y), IsFibrant X → IsFibrant Y →
      Fibration f → WeakEquivalence f → weakEquivalences D₃ (G₂.map f)) :
    (RG ⋙ RG').IsRightDerivedFunctor
      (rightDerivedCompUnit G₁ G₂ L₁ L₂ L₃ RG RG' β β') (weakEquivalences D₁) := by
  let h₁ := fibrantObject_derives_comp_of_preserves G₁ L₂ hG₁restricted
  let h₂ := fibrantObject_derives_comp_of_preserves G₂ L₃ hG₂restricted
  let hcomp : (FibrantObject.localizerMorphism D₁).Derives ((G₁ ⋙ G₂) ⋙ L₃) :=
    fibrantObject_derives_comp_of_preserves (G₁ ⋙ G₂) L₃
      (fun {X Y} f hX hY _ hf ↦ by
        let _ : IsFibrant X := hX
        let _ : IsFibrant Y := hY
        let _ : WeakEquivalence f := hf
        have hG₁f : weakEquivalences D₂ (G₁.map f) :=
          map_mem_of_weakEquivalence_of_isFibrant G₁ (weakEquivalences D₂)
            hG₁restricted f
        let _ : WeakEquivalence (G₁.map f) := (weakEquivalence_iff _).2 hG₁f
        let _ : IsFibrant (G₁.obj X) := hG₁obj X hX
        let _ : IsFibrant (G₁.obj Y) := hG₁obj Y hY
        exact map_mem_of_weakEquivalence_of_isFibrant G₂ (weakEquivalences D₃)
          hG₂restricted (G₁.map f))
  refine hcomp.isRightDerivedFunctor_of_isIso _ (fun X ↦ ?_)
  -- The fibrant-object inclusion evaluates at `X` as the underlying object `X.obj`.
  change IsIso ((rightDerivedCompUnit G₁ G₂ L₁ L₂ L₃ RG RG' β β').app X.obj)
  rw [rightDerivedCompUnit_app]
  have hβ : IsIso (β.app X.obj) :=
    h₁.isIso_of_isRightDerivedFunctor β X
  have hβ' : IsIso (β'.app (G₁.obj X.obj)) := by
    let _ : IsFibrant (G₁.obj X.obj) := hG₁obj X.obj X.property
    exact h₂.isIso_of_isRightDerivedFunctor β' (FibrantObject.mk (G₁.obj X.obj))
  infer_instance

/-- Under the hypotheses of `isRightDerivedFunctor_comp_of_preserves`,
`rightDerivedCompUnit` applied to the canonical total right derived units exhibits the composite
of those functors as right derived.  Brown's lemma supplies the two existence instances required
by `Functor.totalRightDerived`; there is no additional existence hypothesis. -/
theorem isRightDerivedFunctor_totalRightDerived_comp_of_preserves
    {D₁ : Type u₁} [Category.{v₁} D₁] [ModelCategory D₁]
    {D₂ : Type u₂} [Category.{v₂} D₂] [ModelCategory D₂]
    {D₃ : Type u₃} [Category.{v₃} D₃] [ModelCategory D₃]
    {H₁ : Type t₁} [Category.{w₁} H₁] {H₂ : Type t₂} [Category.{w₂} H₂]
    {H₃ : Type t₃} [Category.{w₃} H₃]
    (G₁ : D₁ ⥤ D₂) (G₂ : D₂ ⥤ D₃)
    (L₁ : D₁ ⥤ H₁) [L₁.IsLocalization (weakEquivalences D₁)]
    (L₂ : D₂ ⥤ H₂) [L₂.IsLocalization (weakEquivalences D₂)]
    (L₃ : D₃ ⥤ H₃) [L₃.IsLocalization (weakEquivalences D₃)]
    (hG₁obj : ∀ X, IsFibrant X → IsFibrant (G₁.obj X))
    (hG₁restricted : ∀ ⦃X Y : D₁⦄ (f : X ⟶ Y), IsFibrant X → IsFibrant Y →
      Fibration f → WeakEquivalence f → weakEquivalences D₂ (G₁.map f))
    (hG₂obj : ∀ X, IsFibrant X → IsFibrant (G₂.obj X))
    (hG₂restricted : ∀ ⦃X Y : D₂⦄ (f : X ⟶ Y), IsFibrant X → IsFibrant Y →
      Fibration f → WeakEquivalence f → weakEquivalences D₃ (G₂.map f)) :
    let _ : (G₁ ⋙ L₂).HasRightDerivedFunctor (weakEquivalences D₁) := by
      let h := fibrantObject_derives_comp_of_preserves G₁ L₂ hG₁restricted
      let _ := h.hasPointwiseRightDerivedFunctor
      exact Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor
        (G₁ ⋙ L₂) (weakEquivalences D₁)
    let _ : (G₂ ⋙ L₃).HasRightDerivedFunctor (weakEquivalences D₂) := by
      let h := fibrantObject_derives_comp_of_preserves G₂ L₃ hG₂restricted
      let _ := h.hasPointwiseRightDerivedFunctor
      exact Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor
        (G₂ ⋙ L₃) (weakEquivalences D₂)
    ((G₁ ⋙ L₂).totalRightDerived L₁ (weakEquivalences D₁) ⋙
      (G₂ ⋙ L₃).totalRightDerived L₂ (weakEquivalences D₂)).IsRightDerivedFunctor
        (rightDerivedCompUnit G₁ G₂ L₁ L₂ L₃ _ _
          ((G₁ ⋙ L₂).totalRightDerivedUnit L₁ (weakEquivalences D₁))
          ((G₂ ⋙ L₃).totalRightDerivedUnit L₂ (weakEquivalences D₂)))
        (weakEquivalences D₁) := by
  exact isRightDerivedFunctor_comp_of_preserves G₁ G₂ L₁ L₂ L₃ _ _ _ _
    hG₁obj hG₁restricted hG₂obj hG₂restricted

/-- Identity functors give a concrete application of the generic composition theorem: both
fibrant-object hypotheses hold by assumption on the input object, and both restricted
preservation hypotheses are the given weak-equivalence hypotheses. -/
example
    {D : Type u} [Category.{v} D] [ModelCategory D]
    {H₁ : Type t₁} [Category.{w₁} H₁] {H₂ : Type t₂} [Category.{w₂} H₂]
    {H₃ : Type t₃} [Category.{w₃} H₃]
    (L₁ : D ⥤ H₁) [L₁.IsLocalization (weakEquivalences D)]
    (L₂ : D ⥤ H₂) [L₂.IsLocalization (weakEquivalences D)]
    (L₃ : D ⥤ H₃) [L₃.IsLocalization (weakEquivalences D)]
    (RG : H₁ ⥤ H₂) (RG' : H₂ ⥤ H₃)
    (β : (𝟭 D) ⋙ L₂ ⟶ L₁ ⋙ RG) (β' : (𝟭 D) ⋙ L₃ ⟶ L₂ ⋙ RG')
    [RG.IsRightDerivedFunctor β (weakEquivalences D)]
    [RG'.IsRightDerivedFunctor β' (weakEquivalences D)] :
    (RG ⋙ RG').IsRightDerivedFunctor
      (rightDerivedCompUnit (𝟭 D) (𝟭 D) L₁ L₂ L₃ RG RG' β β')
      (weakEquivalences D) := by
  apply isRightDerivedFunctor_comp_of_preserves (𝟭 D) (𝟭 D) L₁ L₂ L₃
  · exact fun _ hX ↦ hX
  · exact fun {_ _} _ _ _ _ hf ↦ (weakEquivalence_iff _).1 hf
  · exact fun _ hX ↦ hX
  · exact fun {_ _} _ _ _ _ hf ↦ (weakEquivalence_iff _).1 hf

end HomotopicalAlgebra
