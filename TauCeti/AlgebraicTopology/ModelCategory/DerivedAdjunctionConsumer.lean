/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunction
public import Mathlib.Algebra.Homology.ModelCategory.Injective
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Concrete consumer of the derived Quillen adjunction

The identity adjunction on bounded-below cochain complexes of abelian groups, with the canonical
injective model structure, has canonical total left and right derived pairs. Its derived
adjunction is the one constructed from the Quillen adjunction API, and both compatibility
equations are applied at every complex and jointly at the initial complex.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.DerivedAdjunctionConsumer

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
local notation "adj" => (Adjunction.id : 𝟭 ConsumerC ⊣ 𝟭 ConsumerC)

/-- The actual canonical total left derived functor of the identity. -/
noncomputable def leftDerived : (W).Localization ⥤ (W).Localization :=
  Quillen.totalLeftDerived (W).Q (W).Q (𝟭 ConsumerC)

/-- The canonical counit of `leftDerived`. -/
noncomputable def counit : (W).Q ⋙ leftDerived ⟶ 𝟭 ConsumerC ⋙ (W).Q :=
  Quillen.totalLeftDerivedCounit (W).Q (W).Q (𝟭 ConsumerC)

/-- The actual canonical total right derived functor of the identity. -/
noncomputable def rightDerived : (W).Localization ⥤ (W).Localization :=
  Quillen.totalRightDerived (W).Q (W).Q adj

/-- The canonical unit of `rightDerived`. -/
noncomputable def unit : 𝟭 ConsumerC ⋙ (W).Q ⟶ (W).Q ⋙ rightDerived :=
  Quillen.totalRightDerivedUnit (W).Q (W).Q adj

/-- The canonical derived adjunction between `leftDerived` and `rightDerived`. -/
noncomputable def derivedAdjunction : leftDerived ⊣ rightDerived :=
  Quillen.derived (W).Q (W).Q adj

/-- The concrete canonical total left derived pair is a left derived functor. -/
theorem leftDerived_isLeftDerivedFunctor :
    leftDerived.IsLeftDerivedFunctor counit W :=
  Quillen.isLeftDerivedFunctor_totalLeftDerived (W).Q (W).Q (𝟭 ConsumerC)

/-- The concrete canonical total right derived pair is a right derived functor. -/
theorem rightDerived_isRightDerivedFunctor :
    rightDerived.IsRightDerivedFunctor unit W :=
  Quillen.isRightDerivedFunctor_totalRightDerived (W).Q (W).Q adj

/-- The canonical derived unit is compatible with the identity adjunction's unit. -/
theorem unit_compatibility (X : ConsumerC) :
    derivedAdjunction.unit.app ((W).Q.obj X) ≫ rightDerived.map (counit.app X) =
      (W).Q.map ((adj).unit.app X) ≫ unit.app ((𝟭 ConsumerC).obj X) :=
  Quillen.derived_unit_comp (W).Q (W).Q adj X

/-- The canonical derived counit is compatible with the identity adjunction's counit. -/
theorem counit_compatibility (Y : ConsumerC) :
    leftDerived.map (unit.app Y) ≫ derivedAdjunction.counit.app ((W).Q.obj Y) =
      counit.app ((𝟭 ConsumerC).obj Y) ≫ (W).Q.map ((adj).counit.app Y) :=
  Quillen.derived_map_counit (W).Q (W).Q adj Y

/-- Both compatibility equations hold at the initial bounded-below complex. -/
theorem compatibility_initial :
    derivedAdjunction.unit.app ((W).Q.obj (⊥_ ConsumerC)) ≫
        rightDerived.map (counit.app (⊥_ ConsumerC)) =
      (W).Q.map ((adj).unit.app (⊥_ ConsumerC)) ≫
        unit.app ((𝟭 ConsumerC).obj (⊥_ ConsumerC)) ∧
    leftDerived.map (unit.app (⊥_ ConsumerC)) ≫
        derivedAdjunction.counit.app ((W).Q.obj (⊥_ ConsumerC)) =
      counit.app ((𝟭 ConsumerC).obj (⊥_ ConsumerC)) ≫
        (W).Q.map ((adj).counit.app (⊥_ ConsumerC)) :=
  ⟨unit_compatibility (⊥_ ConsumerC), counit_compatibility (⊥_ ConsumerC)⟩

end

end HomotopicalAlgebra.DerivedAdjunctionConsumer
