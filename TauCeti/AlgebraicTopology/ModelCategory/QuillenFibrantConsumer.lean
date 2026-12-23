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
# Concrete consumer of the fibrant Quillen criterion

Both directions of the fibrant-object characterization are applied to the identity adjunction on
bounded-below cochain complexes of abelian groups, with its canonical Quillen model structure.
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

/-- The concrete consumer uses its named canonical model structure. -/
local instance consumerModelCategory : ModelCategory ConsumerC := canonicalModelCategory

local notation "idAdj" => (Adjunction.id : (𝟭 ConsumerC) ⊣ (𝟭 ConsumerC))

/-- The identity adjunction on the concrete model category is Quillen by the restricted criterion,
and the forward implication recovers its identity preservation conditions. -/
theorem identity_adjunction_isQuillen_and_conditions : (idAdj).IsQuillen ∧
    cofibrations ConsumerC ≤ (cofibrations ConsumerC).inverseImage (𝟭 ConsumerC) ∧
      ∀ ⦃X Y : ConsumerC⦄ (p : X ⟶ Y), IsFibrant X → IsFibrant Y →
        Fibration p → Fibration ((𝟭 ConsumerC).map p) := by
  have h : cofibrations ConsumerC ≤ (cofibrations ConsumerC).inverseImage (𝟭 ConsumerC) ∧
      ∀ ⦃X Y : ConsumerC⦄ (p : X ⟶ Y), IsFibrant X → IsFibrant Y →
        Fibration p → Fibration ((𝟭 ConsumerC).map p) := by
    constructor
    · intro X Y f hf
      simpa only [MorphismProperty.inverseImage_iff, Functor.id_map] using hf
    · intro X Y p _hX _hY hp
      simpa only [Functor.id_map] using hp
  exact ⟨(idAdj).isQuillen_iff_cofibrations_le_and_map_fibration_of_isFibrant.2 h,
    (idAdj).isQuillen_iff_cofibrations_le_and_map_fibration_of_isFibrant.1
      (Adjunction.isQuillen_id ConsumerC)⟩

end

end HomotopicalAlgebra.QuillenFibrantConsumer
