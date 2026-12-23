/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.QuillenBifunctor
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# A concrete left Quillen bifunctor and its derived product

For the model structure on types whose weak equivalences are the isomorphisms and whose
cofibrations and fibrations are arbitrary maps, cartesian product is a nonconstant left Quillen
bifunctor. This is explicit non-vacuity evidence for `IsLeftQuillenBifunctor`.

The consumer constructs the canonical total left derived product and its counit. The cofibrant-pair
criterion from ModelCategories §1.3.1 identifies this pair as a left derived bifunctor and shows
that the counit is an isomorphism at every pair of types.

## Checks

* `productIsLeftQuillenBifunctor` checks both initial-object conditions and all three
  pushout-product conditions without an adjunction-of-two-variables assumption.
* `leftDerivedProduct_isLeftDerivedFunctor₂` checks the actual named derived construction.
* `leftDerivedProduct_counit_isIso` checks the derived-two-variable consequence at every pair.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory

namespace HomotopicalAlgebra.QuillenBifunctorConsumer

noncomputable section

/-- The category of types in universe zero. -/
abbrev ConsumerC := Type 0

/-- Every map is a cofibration. -/
local instance consumerCofibrations : CategoryWithCofibrations ConsumerC := ⟨⊤⟩
/-- Every map is a fibration. -/
local instance consumerFibrations : CategoryWithFibrations ConsumerC := ⟨⊤⟩
/-- Isomorphisms are the weak equivalences. -/
local instance consumerWeakEquivalences : CategoryWithWeakEquivalences ConsumerC :=
  ⟨isomorphisms ConsumerC⟩

/-- The model structure on types with isomorphisms as weak equivalences. -/
@[instance_reducible]
noncomputable def isoModelCategory : ModelCategory ConsumerC where
  cm2 := by
    change (isomorphisms ConsumerC).HasTwoOutOfThreeProperty
    infer_instance
  cm3a := by
    change (isomorphisms ConsumerC).IsStableUnderRetracts
    infer_instance
  cm3b := ⟨fun _ _ ↦ by
    change (⊤ : MorphismProperty ConsumerC) _
    exact top_apply _⟩
  cm3c := ⟨fun _ _ ↦ by
    change (⊤ : MorphismProperty ConsumerC) _
    exact top_apply _⟩
  cm4a i p _ _ _ := by
    let _ : IsIso i := mem_weakEquivalences i
    infer_instance
  cm4b i p _ _ _ := by
    let _ : IsIso p := mem_weakEquivalences p
    infer_instance
  cm5a := ⟨fun {X Y} f ↦ ⟨{
    Z := X
    i := 𝟙 X
    p := f
    hi := by
      constructor
      · change (⊤ : MorphismProperty ConsumerC) (𝟙 X)
        exact top_apply _
      · change IsIso (𝟙 X)
        infer_instance
    hp := by
      change (⊤ : MorphismProperty ConsumerC) f
      exact top_apply _ }⟩⟩
  cm5b := ⟨fun {X Y} f ↦ ⟨{
    Z := Y
    i := f
    p := 𝟙 Y
    hi := by
      change (⊤ : MorphismProperty ConsumerC) f
      exact top_apply _
    hp := by
      constructor
      · change (⊤ : MorphismProperty ConsumerC) (𝟙 Y)
        exact top_apply _
      · change IsIso (𝟙 Y)
        infer_instance }⟩⟩

/-- The consumer uses the named isomorphism model structure. -/
local instance consumerModelCategory : ModelCategory ConsumerC := isoModelCategory

/-- The cartesian-product bifunctor. -/
abbrev productBifunctor : ConsumerC ⥤ ConsumerC ⥤ ConsumerC := curriedTensor ConsumerC

/-- Cartesian product preserves initial objects in its first variable. -/
noncomputable def productIsInitialLeft {I : ConsumerC} (hI : IsInitial I) (Y : ConsumerC) :
    IsInitial ((productBifunctor.obj I).obj Y) :=
  IsInitial.isInitialObj (productBifunctor.flip.obj Y) I hI

/-- Cartesian product preserves initial objects in its second variable. -/
noncomputable def productIsInitialRight (X : ConsumerC) {I : ConsumerC} (hI : IsInitial I) :
    IsInitial ((productBifunctor.obj X).obj I) :=
  hI.isInitialObj (productBifunctor.obj X) I

/-- A product pushout-corner is an isomorphism when its first input is one. -/
lemma isIso_pushoutObjObjι_left {X₁ Y₁ : ConsumerC} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : ConsumerC} (f₂ : X₂ ⟶ Y₂) (sq : productBifunctor.PushoutObjObj f₁ f₂)
    [IsIso f₁] : IsIso sq.ι := by
  let _ : IsIso sq.inr := sq.isPushout.isIso_inr_of_isIso
  let _ : IsIso (sq.inr ≫ sq.ι) := by
    rw [sq.inr_ι]
    infer_instance
  exact IsIso.of_isIso_comp_left sq.inr sq.ι

/-- A product pushout-corner is an isomorphism when its second input is one. -/
lemma isIso_pushoutObjObjι_right {X₁ Y₁ : ConsumerC} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : ConsumerC} (f₂ : X₂ ⟶ Y₂) (sq : productBifunctor.PushoutObjObj f₁ f₂)
    [IsIso f₂] : IsIso sq.ι := by
  let _ : IsIso sq.inl := sq.isPushout.isIso_inl_of_isIso
  let _ : IsIso (sq.inl ≫ sq.ι) := by
    rw [sq.inl_ι]
    infer_instance
  exact IsIso.of_isIso_comp_left sq.inl sq.ι

/-- Cartesian product is a left Quillen bifunctor for the isomorphism model structure. -/
local instance productIsLeftQuillenBifunctor :
    IsLeftQuillenBifunctor productBifunctor where
  nonempty_isInitial_obj_left := by
    intro I hI Y
    exact ⟨productIsInitialLeft hI Y⟩
  nonempty_isInitial_obj_right := by
    intro X I hI
    exact ⟨productIsInitialRight X hI⟩
  cofibrations_pushoutObjObjι := by
    intro X₁ Y₁ f₁ X₂ Y₂ f₂ sq _ _
    change (⊤ : MorphismProperty ConsumerC) sq.ι
    exact top_apply _
  trivialCofibrations_pushoutObjObjι_left := by
    intro X₁ Y₁ f₁ X₂ Y₂ f₂ sq hf₁ _
    let _ : IsIso f₁ := hf₁.2
    refine ⟨?_, isIso_pushoutObjObjι_left f₁ f₂ sq⟩
    change (⊤ : MorphismProperty ConsumerC) sq.ι
    exact top_apply _
  trivialCofibrations_pushoutObjObjι_right := by
    intro X₁ Y₁ f₁ X₂ Y₂ f₂ sq _ hf₂
    let _ : IsIso f₂ := hf₂.2
    refine ⟨?_, isIso_pushoutObjObjι_right f₁ f₂ sq⟩
    change (⊤ : MorphismProperty ConsumerC) sq.ι
    exact top_apply _


local notation "W" => weakEquivalences ConsumerC

/-- Identity maps are weak equivalences of the concrete consumer. -/
local instance consumerContainsIdentities : (W).ContainsIdentities := inferInstance

/-- The product bifunctor followed by localization at isomorphisms. -/
abbrev localizedProduct : ConsumerC ⥤ ConsumerC ⥤ (W).Localization :=
  productBifunctor ⋙ (Functor.whiskeringRight ConsumerC ConsumerC (W).Localization).obj (W).Q

/-- The localized product has a left derived bifunctor. -/
local instance productHasLeftDerived : localizedProduct.HasLeftDerivedFunctor₂ W W :=
  hasLeftDerivedFunctor₂_of_isLeftQuillenBifunctor productBifunctor (W).Q

/-- The canonical total left derived cartesian-product bifunctor. -/
noncomputable def leftDerivedProduct : (W).Localization ⥤ (W).Localization ⥤ (W).Localization :=
  Functor.leftDerived₂ localizedProduct (W).Q (W).Q W W

/-- The canonical counit of the total left derived product. -/
noncomputable def leftDerivedProductCounit :
    (((Functor.whiskeringLeft₂ (W).Localization).obj (W).Q).obj (W).Q).obj leftDerivedProduct ⟶
      localizedProduct :=
  Functor.leftDerivedCounit₂ localizedProduct (W).Q (W).Q W W

/-- The canonical derived product and counit form a left derived bifunctor. -/
theorem leftDerivedProduct_isLeftDerivedFunctor₂ :
    Functor.IsLeftDerivedFunctor₂ (F := localizedProduct) (L₁ := (W).Q) (L₂ := (W).Q)
      leftDerivedProduct leftDerivedProductCounit W W := by
  dsimp [leftDerivedProduct, leftDerivedProductCounit]
  infer_instance

/-- Every type is cofibrant for the model structure whose cofibrations are all maps. -/
theorem every_isCofibrant (X : ConsumerC) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff]
  change (⊤ : MorphismProperty ConsumerC) (initial.to X)
  exact top_apply _

/-- The derived-product counit is characterized by its components at cofibrant pairs. -/
theorem leftDerivedProduct_criterion :
    Functor.IsLeftDerivedFunctor₂ (F := localizedProduct) (L₁ := (W).Q) (L₂ := (W).Q)
      leftDerivedProduct leftDerivedProductCounit W W ↔
      ∀ (X Y : ConsumerC), IsCofibrant X → IsCofibrant Y →
        IsIso ((leftDerivedProductCounit.app X).app Y) :=
  isLeftDerivedFunctor₂_iff_isIso_app_app_of_isCofibrant productBifunctor W (W).Q (W).Q (W).Q
    leftDerivedProduct leftDerivedProductCounit
    (fun X hX ↦ IsLeftQuillenBifunctor.weakEquivalences_map_right X hX)
    (fun Y hY ↦ IsLeftQuillenBifunctor.weakEquivalences_map_left Y hY)

/-- The canonical derived-product counit is an isomorphism at every pair of types. -/
theorem leftDerivedProduct_counit_isIso (X Y : ConsumerC) :
    IsIso ((leftDerivedProductCounit.app X).app Y) :=
  leftDerivedProduct_criterion.1 leftDerivedProduct_isLeftDerivedFunctor₂ X Y
    (every_isCofibrant X) (every_isCofibrant Y)

end

end HomotopicalAlgebra.QuillenBifunctorConsumer
