/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.QuillenEquivalenceClosure
public import TauCeti.AlgebraicTopology.ModelCategory.QuillenEquivalenceConsumer

/-!
# Concrete consumer of Quillen-equivalence closure

The identity adjunction on bounded-below cochain complexes of abelian groups instantiates all
three closure cases. The composite's actual canonical total left and right derived functors are
shown to be equivalences. The two-model-structure identity theorem is also applied with both
explicit terms given by the canonical injective structure and with their weak-equivalence
equality supplied explicitly.
-/

public section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Functor

namespace HomotopicalAlgebra.QuillenEquivalenceClosureConsumer

/-- Bounded-below cochain complexes of abelian groups, with modules in universe `0`. -/
abbrev ConsumerC := DerivedAdjunctionConsumer.ConsumerC

noncomputable section

/-- The canonical injective model structure on bounded-below cochain complexes. -/
local instance consumerModelCategory : ModelCategory ConsumerC :=
  DerivedAdjunctionConsumer.canonicalModelCategory

local notation "W" => weakEquivalences ConsumerC
local notation "adj" => (Adjunction.id : 𝟭 ConsumerC ⊣ 𝟭 ConsumerC)

/-- The identity adjunction on the concrete model category is a Quillen equivalence. -/
theorem identity_isQuillenEquivalence : (adj).IsQuillenEquivalence :=
  QuillenEquivalenceConsumer.identity_isQuillenEquivalence

/-- Closure under composition applied to two identity Quillen adjunctions. -/
theorem composite_isQuillenEquivalence : ((adj).comp adj).IsQuillenEquivalence :=
  identity_isQuillenEquivalence.comp identity_isQuillenEquivalence

/-- Left cancellation applied to the identity adjunction and its composite with itself. -/
theorem of_composite_left : (adj).IsQuillenEquivalence :=
  Adjunction.IsQuillenEquivalence.of_comp_left identity_isQuillenEquivalence
    composite_isQuillenEquivalence

/-- Right cancellation applied to the identity adjunction and its composite with itself. -/
theorem of_composite_right : (adj).IsQuillenEquivalence :=
  Adjunction.IsQuillenEquivalence.of_comp_right identity_isQuillenEquivalence
    composite_isQuillenEquivalence

/-- The actual canonical total left and right derived functors of the composite identity
adjunction are equivalences. -/
theorem composite_derived_isEquivalence :
    (Quillen.totalLeftDerived (W).Q (W).Q (𝟭 ConsumerC ⋙ 𝟭 ConsumerC)).IsEquivalence ∧
      (Quillen.totalRightDerived (W).Q (W).Q ((adj).comp adj)).IsEquivalence :=
  (((adj).comp adj).isQuillenEquivalence_iff_derived_isEquivalence (W).Q (W).Q).1
    composite_isQuillenEquivalence

/-- The identity left adjoint induces an equivalence between the localized cofibrant-object
categories of the concrete model category. -/
theorem identity_isLocalizedEquivalence_toCofibrant :
    (adj).cofibrantLocalizerMorphismToCofibrant.IsLocalizedEquivalence :=
  identity_isQuillenEquivalence.isLocalizedEquivalence_toCofibrant

/-- The explicit two-model-structure identity theorem, with both terms instantiated by the
canonical injective structure and their weak-equivalence equality given by `rfl`. -/
theorem explicit_two_model_structure_identity :
    @Adjunction.IsQuillenEquivalence ConsumerC _
      DerivedAdjunctionConsumer.canonicalModelCategory ConsumerC _
      DerivedAdjunctionConsumer.canonicalModelCategory (𝟭 ConsumerC) (𝟭 ConsumerC)
      Adjunction.id
      (@IsLeftQuillen.id ConsumerC _
        DerivedAdjunctionConsumer.canonicalModelCategory.categoryWithCofibrations
        DerivedAdjunctionConsumer.canonicalModelCategory.categoryWithWeakEquivalences) :=
  Adjunction.isQuillenEquivalence_id_of_weakEquivalences_eq
    DerivedAdjunctionConsumer.canonicalModelCategory
    DerivedAdjunctionConsumer.canonicalModelCategory rfl

end

end HomotopicalAlgebra.QuillenEquivalenceClosureConsumer
