/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.TwoVariable
public import Mathlib.Algebra.Homology.ModelCategory.Injective
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Concrete consumer of derived bifunctors on cofibrant pairs

This module uses bounded-below cochain complexes of abelian groups with their canonical Quillen
model structure. Cofibrations are monomorphisms, so every object is cofibrant. The first-projection
bifunctor satisfies Brown's hypotheses in both variables. Its canonical derived pair is obtained
from `CofibrantObject.leftDerived₂`, and the cofibrant-pair criterion applies at every pair of
objects.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Functor

namespace HomotopicalAlgebra.TwoVariableConsumer

/-- Bounded-below cochain complexes of abelian groups, with modules in universe `0`. -/
abbrev ConsumerC := CochainComplex.Plus (ModuleCat.{0} ℤ)

noncomputable section

/-- The canonical abelian structure on abelian groups. -/
local instance consumerAbelian : Abelian (ModuleCat.{0} ℤ) := ModuleCat.abelian

/-- The preadditive structure induced by `consumerAbelian`. -/
local instance consumerPreadditive : Preadditive (ModuleCat.{0} ℤ) := Abelian.toPreadditive

/-- Quasi-isomorphisms are the weak equivalences of the concrete consumer. -/
local instance consumerWeakEquivalences : CategoryWithWeakEquivalences ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instCategoryWithWeakEquivalences

/-- Monomorphisms are the cofibrations of the concrete consumer. -/
local instance consumerCofibrations : CategoryWithCofibrations ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instCategoryWithCofibrations

/-- The fibrations of the concrete consumer. -/
local instance consumerFibrations : CategoryWithFibrations ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instCategoryWithFibrations

/-- The canonical Quillen model structure on bounded-below cochain complexes of abelian groups. -/
local instance consumerModelCategory : ModelCategory ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instModelCategory

local notation "W" => weakEquivalences ConsumerC

/-- Every bounded-below complex is cofibrant because its map from the initial object is a
monomorphism in this abelian category. -/
theorem isCofibrant_of_consumer (X : ConsumerC) : IsCofibrant X := by
  rw [HomotopicalAlgebra.isCofibrant_iff,
    CochainComplex.Plus.modelCategoryQuillen.cofibration_iff]
  infer_instance

/-- The bifunctor which returns its first input and ignores its second input. -/
def firstProjection : ConsumerC ⥤ ConsumerC ⥤ ConsumerC := Functor.const ConsumerC

/-- In the second variable, the first-projection bifunctor maps every morphism to an identity. -/
theorem brown_firstProjection_right (X₁ : ConsumerC) (_ : IsCofibrant X₁) :
    ∀ ⦃X Y : ConsumerC⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → W ((firstProjection.obj X₁).map f) := by
  intro X Y f _ _ _ _
  -- The second-variable functor is constant at `X₁`.
  change W (𝟙 X₁)
  exact (W).id_mem X₁

/-- In the first variable, the first-projection bifunctor is the identity functor. -/
theorem brown_firstProjection_left (X₂ : ConsumerC) (_ : IsCofibrant X₂) :
    ∀ ⦃X Y : ConsumerC⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → W ((firstProjection.flip.obj X₂).map f) := by
  intro X Y f _ _ _ hwe
  exact (weakEquivalence_iff f).1 hwe

/-- The product cofibrant derivability structure derives the localized first-projection
bifunctor. -/
theorem derives_firstProjection :
    ((CofibrantObject.localizerMorphism ConsumerC).prod
      (CofibrantObject.localizerMorphism ConsumerC)).Derives
        (uncurry.obj firstProjection ⋙ (W).Q) :=
  CofibrantObject.prod_localizerMorphism_derives_uncurry_comp
    firstProjection W (W).Q brown_firstProjection_right brown_firstProjection_left

/-- Existence of the left derived first-projection bifunctor. -/
theorem hasLeftDerivedFunctor₂_firstProjection :
    (firstProjection ⋙ (whiskeringRight ConsumerC ConsumerC (W).Localization).obj
      (W).Q).HasLeftDerivedFunctor₂ W W :=
  CofibrantObject.hasLeftDerivedFunctor₂_postcomp
    firstProjection W (W).Q brown_firstProjection_right brown_firstProjection_left

/-- The actual canonical left derived bifunctor of the concrete first projection. -/
noncomputable def leftDerived : (W).Localization ⥤ (W).Localization ⥤ (W).Localization :=
  CofibrantObject.leftDerived₂ firstProjection W (W).Q
    brown_firstProjection_right brown_firstProjection_left

/-- The canonical counit of the concrete derived pair. -/
noncomputable def counit : (((whiskeringLeft₂ (W).Localization).obj (W).Q).obj (W).Q).obj
    leftDerived ⟶ firstProjection ⋙
      (whiskeringRight ConsumerC ConsumerC (W).Localization).obj (W).Q :=
  CofibrantObject.leftDerivedCounit₂ firstProjection W (W).Q
    brown_firstProjection_right brown_firstProjection_left

/-- The concrete canonical pair is a left derived bifunctor. -/
theorem leftDerived_isLeftDerivedFunctor₂ :
    leftDerived.IsLeftDerivedFunctor₂ counit W W :=
  CofibrantObject.leftDerived₂_isLeftDerivedFunctor₂
    firstProjection W (W).Q brown_firstProjection_right brown_firstProjection_left

/-- The cofibrant-pair criterion computes the concrete canonical counit at every pair, since all
objects of this model category are cofibrant. -/
theorem isIso_counit_app_app (X₁ X₂ : ConsumerC) : IsIso ((counit.app X₁).app X₂) :=
  (CofibrantObject.isLeftDerivedFunctor₂_iff_isIso_of_isCofibrant
    firstProjection W (W).Q counit brown_firstProjection_right brown_firstProjection_left).1
      leftDerived_isLeftDerivedFunctor₂ X₁ X₂ (isCofibrant_of_consumer X₁)
        (isCofibrant_of_consumer X₂)

end

end HomotopicalAlgebra.TwoVariableConsumer
