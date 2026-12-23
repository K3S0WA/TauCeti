/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.ModelStructureIndependence
public import Mathlib.Algebra.Homology.ModelCategory.Injective

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant

/-!
# Concrete consumer of model-structure independence

This module applies every public result of `ModelStructureIndependence` to the identity functor on
bounded-below cochain complexes of abelian groups. Both model-structure arguments are the actual
canonical Quillen structure, and the derived pair is Mathlib's `totalLeftDerived` with its canonical
counit. The final theorem checks both counit conclusions at the initial complex.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.ModelStructureIndependenceConsumer

/-- Bounded-below cochain complexes of abelian groups, with modules in universe `0`. -/
abbrev ConsumerC := CochainComplex.Plus (ModuleCat.{0} ℤ)

noncomputable section

/-- The canonical abelian structure on abelian groups. -/
local instance consumerAbelian : Abelian (ModuleCat.{0} ℤ) := ModuleCat.abelian

/-- The preadditive structure induced by `consumerAbelian`. -/
local instance consumerPreadditive : Preadditive (ModuleCat.{0} ℤ) := Abelian.toPreadditive

section ModelStructure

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
@[instance_reducible]
noncomputable def canonicalModelCategory : ModelCategory ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instModelCategory

end ModelStructure

/-- The concrete consumer uses its named canonical model structure. -/
local instance consumerModelCategory : ModelCategory ConsumerC := canonicalModelCategory

local notation "W" => weakEquivalences ConsumerC

/-- The identity functor on bounded-below cochain complexes satisfies Brown's restricted
preservation hypothesis for the canonical model structure. -/
theorem brown_identity :
    ∀ ⦃X Y : ConsumerC⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → W ((𝟭 ConsumerC).map f) := by
  intro X Y f _ _ _ hwe
  exact (weakEquivalence_iff f).1 hwe

/-- Brown's derivability witness for the identity functor followed by canonical localization. -/
theorem derives_identity :
    (CofibrantObject.localizerMorphism ConsumerC).Derives
      (𝟭 ConsumerC ⋙ (W).Q) :=
  CofibrantObject.localizerMorphism_derives_comp
    (𝟭 ConsumerC) W (W).Q brown_identity

local instance : (𝟭 ConsumerC ⋙ (W).Q).HasPointwiseLeftDerivedFunctor
    W := derives_identity.hasPointwiseLeftDerivedFunctor

local instance : (𝟭 ConsumerC ⋙ (W).Q).HasLeftDerivedFunctor
    W :=
  Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor _ _

/-- The actual canonical total left derived functor of the identity on bounded-below cochain
complexes of abelian groups. -/
noncomputable def leftDerived : (W).Localization ⥤
    (W).Localization :=
  (𝟭 ConsumerC ⋙ (W).Q).totalLeftDerived
    (W).Q W

/-- The canonical counit of `leftDerived`. -/
noncomputable def counit : (W).Q ⋙ leftDerived ⟶
    𝟭 ConsumerC ⋙ (W).Q :=
  (𝟭 ConsumerC ⋙ (W).Q).totalLeftDerivedCounit
    (W).Q W

/-- The canonical pair `(leftDerived, counit)` is a left derived pair. -/
theorem leftDerived_isLeftDerivedFunctor :
    leftDerived.IsLeftDerivedFunctor counit W := by
  dsimp [leftDerived, counit]
  infer_instance

/-- Direct weak-equivalence transport applied to the canonical pair. -/
theorem transport_weakEquivalences_eq :
    leftDerived.IsLeftDerivedFunctor counit W :=
  isLeftDerivedFunctor_of_weakEquivalences_eq (rfl : W = W)
    (W).Q leftDerived counit leftDerived_isLeftDerivedFunctor

/-- Model-structure transport applied with both structures equal to the canonical structure. -/
theorem transport_modelStructure :
    leftDerived.IsLeftDerivedFunctor counit W :=
  isLeftDerivedFunctor_of_modelStructure_weakEquivalences_eq
    canonicalModelCategory canonicalModelCategory rfl (W).Q
    (𝟭 ConsumerC) (W).Q leftDerived counit leftDerived_isLeftDerivedFunctor

/-- The named counit-compatible comparison of the canonical pair with itself. -/
noncomputable def comparison : leftDerived ≅ leftDerived :=
  modelStructureLeftDerivedUnique canonicalModelCategory canonicalModelCategory rfl
    (W).Q (𝟭 ConsumerC) (W).Q leftDerived leftDerived
    counit counit leftDerived_isLeftDerivedFunctor leftDerived_isLeftDerivedFunctor

/-- The concrete comparison satisfies the counit compatibility equation. -/
theorem comparison_fac : Functor.whiskerLeft (W).Q comparison.hom ≫ counit =
    counit :=
  modelStructureLeftDerivedUnique_hom_fac canonicalModelCategory canonicalModelCategory rfl
    (W).Q (𝟭 ConsumerC) (W).Q leftDerived leftDerived
    counit counit leftDerived_isLeftDerivedFunctor leftDerived_isLeftDerivedFunctor

/-- Every counit-compatible comparison with the canonical pair is the named comparison. -/
theorem comparison_unique (e : leftDerived ≅ leftDerived)
    (he : Functor.whiskerLeft (W).Q e.hom ≫ counit = counit) :
    e = comparison :=
  modelStructureLeftDerivedUnique_unique canonicalModelCategory canonicalModelCategory rfl
    (W).Q (𝟭 ConsumerC) (W).Q leftDerived leftDerived
    counit counit leftDerived_isLeftDerivedFunctor leftDerived_isLeftDerivedFunctor e he

/-- The unique counit-compatible comparison for the concrete canonical pair. -/
theorem existsUnique_comparison :
    ∃! e : leftDerived ≅ leftDerived,
      Functor.whiskerLeft (W).Q e.hom ≫ counit = counit :=
  existsUnique_modelStructureLeftDerived canonicalModelCategory canonicalModelCategory rfl
    (W).Q (𝟭 ConsumerC) (W).Q leftDerived leftDerived
    counit counit leftDerived_isLeftDerivedFunctor leftDerived_isLeftDerivedFunctor

/-- The initial bounded-below complex is cofibrant. -/
theorem initial_isCofibrant : IsCofibrant (⊥_ ConsumerC) := by
  rw [isCofibrant_iff, Subsingleton.elim (initial.to (⊥_ ConsumerC)) (𝟙 _)]
  infer_instance

/-- Both counit conclusions of the cofibrant-union theorem hold for the canonical counit at the
initial complex, with both model structures taken to be the canonical one. -/
theorem counit_isIso_initial :
    IsIso (counit.app (⊥_ ConsumerC)) ∧ IsIso (counit.app (⊥_ ConsumerC)) := by
  apply isIso_counits_of_isCofibrant_either
    canonicalModelCategory canonicalModelCategory rfl
    W (W).Q (𝟭 ConsumerC) brown_identity brown_identity
    (W).Q leftDerived leftDerived counit counit
    leftDerived_isLeftDerivedFunctor leftDerived_isLeftDerivedFunctor (⊥_ ConsumerC)
  exact Or.inl initial_isCofibrant

end

end HomotopicalAlgebra.ModelStructureIndependenceConsumer
