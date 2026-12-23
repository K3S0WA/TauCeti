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

On bounded-below cochain complexes of abelian groups with the canonical injective model
structure, the identity adjunction gives non-vacuous applications of composition and both
cancellation cases. The actual canonical total left derived comparison is constructed and its
counit compatibility is applied. The two-model-structure identity theorem is also applied with
both explicit terms and their weak-equivalence equality.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.QuillenEquivalenceClosureConsumer

/-- Bounded-below cochain complexes of abelian groups, with modules in universe `0`. -/
abbrev ConsumerC := QuillenEquivalenceConsumer.ConsumerC

noncomputable section

/-- The concrete consumer uses the canonical injective model structure. -/
local instance consumerModelCategory : ModelCategory ConsumerC :=
  DerivedAdjunctionConsumer.canonicalModelCategory

local notation "W" => weakEquivalences ConsumerC
local notation "adj" => (Adjunction.id : 𝟭 ConsumerC ⊣ 𝟭 ConsumerC)
local notation "MC" => DerivedAdjunctionConsumer.canonicalModelCategory

/-- The canonical total left derived comparison for the composite of two identity adjunctions. -/
noncomputable def identityTotalLeftDerivedCompIso :
    Quillen.totalLeftDerived (W).Q (W).Q (𝟭 ConsumerC ⋙ 𝟭 ConsumerC) ≅
      Quillen.totalLeftDerived (W).Q (W).Q (𝟭 ConsumerC) ⋙
        Quillen.totalLeftDerived (W).Q (W).Q (𝟭 ConsumerC) :=
  Adjunction.totalLeftDerivedCompIso adj adj (W).Q (W).Q (W).Q

/-- Counit compatibility of the concrete canonical total left derived comparison. -/
theorem identityTotalLeftDerivedCompIso_hom_fac :
    Functor.whiskerLeft (W).Q identityTotalLeftDerivedCompIso.hom ≫
      leftDerivedCompCounit (W).Q (𝟭 ConsumerC) (𝟭 ConsumerC) (W).Q (W).Q _ _
        (Quillen.totalLeftDerivedCounit (W).Q (W).Q (𝟭 ConsumerC))
        (Quillen.totalLeftDerivedCounit (W).Q (W).Q (𝟭 ConsumerC)) =
      Quillen.totalLeftDerivedCounit (W).Q (W).Q (𝟭 ConsumerC ⋙ 𝟭 ConsumerC) :=
  Adjunction.totalLeftDerivedCompIso_hom_fac adj adj (W).Q (W).Q (W).Q

/-- Composition applied to two copies of the concrete identity Quillen equivalence. -/
theorem identity_comp_isQuillenEquivalence : ((adj).comp adj).IsQuillenEquivalence :=
  Adjunction.isQuillenEquivalence_comp adj adj
    QuillenEquivalenceConsumer.identity_isQuillenEquivalence
    QuillenEquivalenceConsumer.identity_isQuillenEquivalence

/-- The left-factor/composite cancellation case applied to the concrete identity adjunction. -/
theorem identity_cancel_second_isQuillenEquivalence : (adj).IsQuillenEquivalence :=
  Adjunction.isQuillenEquivalence_of_comp_left adj adj
    QuillenEquivalenceConsumer.identity_isQuillenEquivalence
    identity_comp_isQuillenEquivalence

/-- The right-factor/composite cancellation case applied to the concrete identity adjunction. -/
theorem identity_cancel_first_isQuillenEquivalence : (adj).IsQuillenEquivalence :=
  Adjunction.isQuillenEquivalence_of_comp_right adj adj
    QuillenEquivalenceConsumer.identity_isQuillenEquivalence
    identity_comp_isQuillenEquivalence

/-- The equality of weak equivalences for the two explicit canonical model-structure terms. -/
theorem canonical_weakEquivalences_eq :
    (letI := MC; weakEquivalences ConsumerC) = (letI := MC; weakEquivalences ConsumerC) :=
  rfl

/-- The explicit two-model-structure identity theorem applied to the canonical model structure. -/
theorem identity_twoModelStructures_isQuillenEquivalence :
    @Adjunction.IsQuillenEquivalence ConsumerC _ MC ConsumerC _ MC
      (𝟭 ConsumerC) (𝟭 ConsumerC) Adjunction.id
      (Adjunction.isQuillen_id ConsumerC).isLeftQuillen :=
  Adjunction.isQuillenEquivalence_id_of_weakEquivalences_eq MC MC
    canonical_weakEquivalences_eq (Adjunction.isQuillen_id ConsumerC)

end

end HomotopicalAlgebra.QuillenEquivalenceClosureConsumer
