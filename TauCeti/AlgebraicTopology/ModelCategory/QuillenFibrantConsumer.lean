/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.QuillenFibrant
public import Mathlib.Algebra.Homology.ModelCategory.Injective
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Concrete consumer of the fibrant-object Quillen criterion

Both directions of the criterion are applied to the identity adjunction on bounded-below cochain
complexes of abelian groups, with the canonical model structure.
-/

public section

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra.QuillenFibrantConsumer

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

/-- The canonical model structure on bounded-below cochain complexes of abelian groups. -/
@[instance_reducible]
noncomputable def canonicalModelCategory : ModelCategory ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instModelCategory

end ModelStructure

/-- The concrete consumer uses its named canonical model structure. -/
local instance consumerModelCategory : ModelCategory ConsumerC := canonicalModelCategory

local notation "adj" => (Adjunction.id : 𝟭 ConsumerC ⊣ 𝟭 ConsumerC)

/-- The identity functor preserves cofibrations in the concrete model category. -/
theorem identity_cofibrations_le :
    cofibrations ConsumerC ≤ (cofibrations ConsumerC).inverseImage (𝟭 ConsumerC) := by
  simp

/-- The identity functor preserves fibrations between fibrant objects. -/
theorem identity_fibrations_of_isFibrant :
    ∀ ⦃X Y : ConsumerC⦄ (p : X ⟶ Y), IsFibrant X → IsFibrant Y →
      fibrations ConsumerC p → fibrations ConsumerC ((𝟭 ConsumerC).map p) := by
  intro X Y p _ _ hp
  exact hp

/-- The reverse implication of the fibrant-object criterion applies to the identity adjunction. -/
theorem identity_quillen_of_restricted : (adj).IsQuillen :=
  ((adj).isQuillen_iff_cofibrations_le_and_fibrations_le_of_isFibrant).2
    ⟨identity_cofibrations_le, identity_fibrations_of_isFibrant⟩

/-- The forward implication of the fibrant-object criterion applies to the identity adjunction. -/
theorem identity_restricted_of_quillen :
    cofibrations ConsumerC ≤ (cofibrations ConsumerC).inverseImage (𝟭 ConsumerC) ∧
      ∀ ⦃X Y : ConsumerC⦄ (p : X ⟶ Y), IsFibrant X → IsFibrant Y →
        fibrations ConsumerC p → fibrations ConsumerC ((𝟭 ConsumerC).map p) :=
  ((adj).isQuillen_iff_cofibrations_le_and_fibrations_le_of_isFibrant).1
    (Adjunction.isQuillen_id ConsumerC)

end

end HomotopicalAlgebra.QuillenFibrantConsumer
