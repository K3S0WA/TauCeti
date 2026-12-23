/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.ModelStructureUniqueness
public import Mathlib.Algebra.Homology.ModelCategory.Injective
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Concrete consumer of model-structure uniqueness

This module applies both conclusions of the uniqueness theorem to two explicit model-structure
terms on bounded-below cochain complexes of abelian groups. Both terms are the canonical Quillen
structure, which supplies a non-vacuous instance while the general theorems quantify over arbitrary
pairs of model structures.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.ModelStructureUniquenessConsumer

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

/-- The canonical Quillen model structure used by the concrete consumer. -/
@[instance_reducible]
noncomputable def canonicalModelCategory : ModelCategory ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instModelCategory

/-- The first explicit model-structure argument, deliberately not a global instance. -/
@[irreducible]
noncomputable def firstModelCategory : ModelCategory ConsumerC := canonicalModelCategory

/-- The first argument is the canonical structure by its public defining equation. -/
theorem firstModelCategory_eq_canonical : firstModelCategory = canonicalModelCategory := by
  unfold firstModelCategory
  rfl

/-- The second explicit model-structure argument, also not a global instance. -/
@[irreducible]
noncomputable def secondModelCategory : ModelCategory ConsumerC := canonicalModelCategory

/-- The second argument is the canonical structure by its public defining equation. -/
theorem secondModelCategory_eq_canonical : secondModelCategory = canonicalModelCategory := by
  unfold secondModelCategory
  rfl

/-- The two explicit arguments have equal cofibration properties. -/
theorem cofibrations_eq :
    @cofibrations ConsumerC _ firstModelCategory.categoryWithCofibrations =
      @cofibrations ConsumerC _ secondModelCategory.categoryWithCofibrations := by
  rw [firstModelCategory_eq_canonical, secondModelCategory_eq_canonical]

/-- The two explicit arguments have equal fibrant-object predicates. -/
theorem fibrantObjects_eq :
    @fibrantObjects ConsumerC _ firstModelCategory.categoryWithFibrations
        (@hasLimitsOfShape_of_hasFiniteLimits ConsumerC _ firstModelCategory.cm1a
          (Discrete PEmpty) _ _) =
      @fibrantObjects ConsumerC _ secondModelCategory.categoryWithFibrations
        (@hasLimitsOfShape_of_hasFiniteLimits ConsumerC _ secondModelCategory.cm1a
          (Discrete PEmpty) _ _) := by
  rw [firstModelCategory_eq_canonical, secondModelCategory_eq_canonical]

/-- The weak-equivalence conclusion applied to the two explicit model-structure terms. -/
theorem weakEquivalences_eq :
    @weakEquivalences ConsumerC _ firstModelCategory.categoryWithWeakEquivalences =
      @weakEquivalences ConsumerC _ secondModelCategory.categoryWithWeakEquivalences :=
  ModelCategory.weakEquivalences_eq firstModelCategory secondModelCategory
    cofibrations_eq fibrantObjects_eq

/-- The structure-equality conclusion applied to the two explicit model-structure terms. -/
theorem modelCategory_eq : firstModelCategory = secondModelCategory :=
  ModelCategory.eq_of_cofibrations_eq_of_fibrantObjects_eq
    firstModelCategory secondModelCategory cofibrations_eq fibrantObjects_eq

/-- Both public conclusions hold together for the explicit consumer arguments. -/
theorem weakEquivalences_eq_and_modelCategory_eq :
    @weakEquivalences ConsumerC _ firstModelCategory.categoryWithWeakEquivalences =
        @weakEquivalences ConsumerC _ secondModelCategory.categoryWithWeakEquivalences ∧
      firstModelCategory = secondModelCategory :=
  ⟨weakEquivalences_eq, modelCategory_eq⟩

end

end HomotopicalAlgebra.ModelStructureUniquenessConsumer
