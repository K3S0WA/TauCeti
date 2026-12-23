/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.QuillenEquivalence
public import TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunctionConsumer

/-!
# Concrete consumer of Quillen equivalences

The identity adjunction on bounded-below cochain complexes of abelian groups, with the canonical
injective model structure, is a Quillen equivalence. We apply every characterization to its actual
canonical total derived functors and give initial and terminal witnesses.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.QuillenEquivalenceConsumer

/-- Bounded-below cochain complexes of abelian groups, with modules in universe `0`. -/
abbrev ConsumerC := DerivedAdjunctionConsumer.ConsumerC

noncomputable section

/-- The canonical injective model structure on bounded-below cochain complexes. -/
local instance consumerModelCategory : ModelCategory ConsumerC :=
  DerivedAdjunctionConsumer.canonicalModelCategory

local notation "W" => weakEquivalences ConsumerC
local notation "adj" => (Adjunction.id : 𝟭 ConsumerC ⊣ 𝟭 ConsumerC)

/-- The identity adjunction is a Quillen equivalence, proved by the direct adjunct criterion. -/
theorem identity_isQuillenEquivalence : (adj).IsQuillenEquivalence := by
  apply ((adj).isQuillenEquivalence_iff_weakEquivalence_homEquiv).2
  intro X Y _hX _hY f
  have hf' : ((adj).homEquiv X Y) f = f := by
    rw [Adjunction.homEquiv_apply]
    simp
  rw [hf']

/-- The defining localized equivalence of the identity adjunction. -/
theorem identity_isLocalizedEquivalence :
    (adj).cofibrantLocalizerMorphism.IsLocalizedEquivalence :=
  identity_isQuillenEquivalence.isLocalizedEquivalence

/-- The two canonical total derived functors of the identity are equivalences. -/
theorem identity_derived_isEquivalence :
    (Quillen.totalLeftDerived (W).Q (W).Q (𝟭 ConsumerC)).IsEquivalence ∧
      (Quillen.totalRightDerived (W).Q (W).Q adj).IsEquivalence :=
  ((adj).isQuillenEquivalence_iff_derived_isEquivalence (W).Q (W).Q).1
    identity_isQuillenEquivalence

/-- The canonical derived adjunction of the identity as an adjoint equivalence. -/
noncomputable def identityDerivedEquivalence : (W).Localization ≌ (W).Localization :=
  (adj).derivedEquivalence (W).Q (W).Q identity_isQuillenEquivalence

/-- The localizer-induced functor is identified with the canonical total left derived functor. -/
noncomputable def identityLocalizedFunctorIsoTotalLeftDerived :
    (adj).cofibrantLocalizerMorphism.localizedFunctor
        (weakEquivalences (CofibrantObject ConsumerC)).Q (W).Q ≅
      (CofibrantObject.localizerMorphism ConsumerC).localizedFunctor
        (weakEquivalences (CofibrantObject ConsumerC)).Q (W).Q ⋙
          Quillen.totalLeftDerived (W).Q (W).Q (𝟭 ConsumerC) :=
  (adj).localizedFunctorIsoTotalLeftDerived (W).Q (W).Q

/-- The direct adjunct criterion for the identity adjunction. -/
theorem identity_adjunct_criterion {X Y : ConsumerC} (hX : IsCofibrant X) (hY : IsFibrant Y)
    (f : (𝟭 ConsumerC).obj X ⟶ Y) :
    WeakEquivalence f ↔ WeakEquivalence (((adj).homEquiv X Y) f) :=
  ((adj).isQuillenEquivalence_iff_weakEquivalence_homEquiv).1
    identity_isQuillenEquivalence hX hY f

/-- The derived unit of the identity is invertible at localized cofibrant objects. -/
theorem identity_derived_unit (X : ConsumerC) (hX : IsCofibrant X) :
    IsIso ((Quillen.derived (W).Q (W).Q adj).unit.app ((W).Q.obj X)) :=
  (((adj).isQuillenEquivalence_iff_derived_unit_counit (W).Q (W).Q).1
    identity_isQuillenEquivalence).1 X hX

/-- The derived counit of the identity is invertible at localized fibrant objects. -/
theorem identity_derived_counit (Y : ConsumerC) (hY : IsFibrant Y) :
    IsIso ((Quillen.derived (W).Q (W).Q adj).counit.app ((W).Q.obj Y)) :=
  (((adj).isQuillenEquivalence_iff_derived_unit_counit (W).Q (W).Q).1
    identity_isQuillenEquivalence).2 Y hY

/-- Both replacement composites for the identity adjunction are weak equivalences. -/
theorem identity_replacement_weakEquivalences :
    (∀ X : ConsumerC, IsCofibrant X → WeakEquivalence ((adj).fibrantReplacementUnit X)) ∧
      (∀ Y : ConsumerC, IsFibrant Y → WeakEquivalence ((adj).cofibrantReplacementCounit Y)) :=
  ((adj).isQuillenEquivalence_iff_replacement_weakEquivalences).1 identity_isQuillenEquivalence

/-- The initial complex is cofibrant. -/
theorem initial_isCofibrant : IsCofibrant (⊥_ ConsumerC) := by
  rw [isCofibrant_iff_of_isInitial (𝟙 _) initialIsInitial]
  infer_instance

/-- The terminal complex is fibrant. -/
theorem terminal_isFibrant : IsFibrant (⊤_ ConsumerC) := by
  rw [isFibrant_iff_of_isTerminal (𝟙 _) terminalIsTerminal]
  infer_instance

/-- The direct adjunct criterion at the map from the initial to the terminal complex. -/
theorem identity_adjunct_initial_terminal :
    WeakEquivalence (initial.to (⊤_ ConsumerC)) ↔
      WeakEquivalence (((adj).homEquiv (⊥_ ConsumerC) (⊤_ ConsumerC))
        (initial.to (⊤_ ConsumerC))) :=
  identity_adjunct_criterion initial_isCofibrant terminal_isFibrant (initial.to (⊤_ ConsumerC))

/-- The derived unit at the localized initial complex. -/
theorem identity_derived_unit_initial :
    IsIso ((Quillen.derived (W).Q (W).Q adj).unit.app ((W).Q.obj (⊥_ ConsumerC))) :=
  identity_derived_unit (⊥_ ConsumerC) initial_isCofibrant

/-- The derived counit at the localized terminal complex. -/
theorem identity_derived_counit_terminal :
    IsIso ((Quillen.derived (W).Q (W).Q adj).counit.app ((W).Q.obj (⊤_ ConsumerC))) :=
  identity_derived_counit (⊤_ ConsumerC) terminal_isFibrant

end

end HomotopicalAlgebra.QuillenEquivalenceConsumer
