/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.QuillenEquivalence
public import Mathlib.Algebra.Homology.ModelCategory.Injective
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Concrete consumer of the Quillen-equivalence characterizations

The identity adjunction on bounded-below cochain complexes of abelian groups, with its canonical
injective model structure, is a Quillen equivalence. Every characterization is applied using the
actual canonical derived functors and the canonical localizer-induced functor.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.QuillenEquivalenceConsumer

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

/-- The canonical comparison between the localizer-induced identity and its total left derived
functor on the concrete model category. -/
noncomputable def localizedDerivedIso :
    (Quillen.localizerMorphism (𝟭 ConsumerC)).localizedFunctor
        (CofibrantObject.ι ⋙ (W).Q) (W).Q ≅
      Quillen.totalLeftDerived (W).Q (W).Q (𝟭 ConsumerC) :=
  Quillen.localizedFunctorIsoTotalLeftDerived (W).Q (W).Q (𝟭 ConsumerC)

/-- The concrete identity adjunction is a Quillen equivalence. -/
theorem identity_isQuillenEquivalence : (adj).IsQuillenEquivalence :=
  Adjunction.isQuillenEquivalence_id ConsumerC

/-- The defining localized-equivalence condition applies to the concrete identity adjunction. -/
theorem identity_isLocalizedEquivalence :
    (Quillen.localizerMorphism (𝟭 ConsumerC)).IsLocalizedEquivalence := by
  let _ : (adj).IsQuillenEquivalence := identity_isQuillenEquivalence
  exact (adj).isLocalizedEquivalence

/-- The canonical total left derived identity is an equivalence in the concrete consumer. -/
theorem identity_derived_left :
    (Quillen.totalLeftDerived (W).Q (W).Q (𝟭 ConsumerC)).IsEquivalence :=
  ((adj).isQuillenEquivalence_iff_derived_left (W).Q (W).Q).1 identity_isQuillenEquivalence

/-- The canonical total right derived identity is an equivalence in the concrete consumer. -/
theorem identity_derived_right :
    (Quillen.totalRightDerived (W).Q (W).Q adj).IsEquivalence :=
  ((adj).isQuillenEquivalence_iff_derived_right (W).Q (W).Q).1 identity_isQuillenEquivalence

/-- The two sides of the concrete canonical derived adjunction are equivalences. -/
theorem identity_derived_adjunction_equivalence :
    (Quillen.totalLeftDerived (W).Q (W).Q (𝟭 ConsumerC)).IsEquivalence ∧
      (Quillen.totalRightDerived (W).Q (W).Q adj).IsEquivalence :=
  ⟨identity_derived_left, identity_derived_right⟩

/-- The direct adjunct criterion applies to the concrete identity adjunction with the original
map/adjunct orientation. -/
theorem identity_adjunct_criterion :
    ∀ (X Y : ConsumerC), IsCofibrant X → IsFibrant Y →
      ∀ f : (𝟭 ConsumerC).obj X ⟶ Y,
        WeakEquivalence f ↔ WeakEquivalence (((adj).homEquiv X Y) f) :=
  ((adj).isQuillenEquivalence_iff_adjunct).1 identity_isQuillenEquivalence

/-- Both restricted derived unit/counit conditions apply to the concrete identity adjunction. -/
theorem identity_derived_conditions :
    (∀ X : ConsumerC, IsCofibrant X →
      IsIso ((Quillen.derived (W).Q (W).Q adj).unit.app ((W).Q.obj X))) ∧
    (∀ Y : ConsumerC, IsFibrant Y →
      IsIso ((Quillen.derived (W).Q (W).Q adj).counit.app ((W).Q.obj Y))) :=
  ((adj).isQuillenEquivalence_iff_derived_isIso (W).Q (W).Q).1 identity_isQuillenEquivalence

/-- The concrete derived unit is invertible at every localized cofibrant complex. -/
theorem identity_derived_unit (X : ConsumerC) (hX : IsCofibrant X) :
    IsIso ((Quillen.derived (W).Q (W).Q adj).unit.app ((W).Q.obj X)) :=
  identity_derived_conditions.1 X hX

/-- The concrete derived counit is invertible at every localized fibrant complex. -/
theorem identity_derived_counit (Y : ConsumerC) (hY : IsFibrant Y) :
    IsIso ((Quillen.derived (W).Q (W).Q adj).counit.app ((W).Q.obj Y)) :=
  identity_derived_conditions.2 Y hY

/-- Both canonical replacement conditions apply to the concrete identity adjunction. -/
theorem identity_replacement_conditions :
    (∀ X : ConsumerC, IsCofibrant X → WeakEquivalence (Quillen.replacementUnit adj X)) ∧
    (∀ Y : ConsumerC, IsFibrant Y → WeakEquivalence (Quillen.replacementCounit adj Y)) :=
  ((adj).isQuillenEquivalence_iff_replacement).1 identity_isQuillenEquivalence

/-- The concrete replacement-unit composite is a weak equivalence at a cofibrant complex. -/
theorem identity_replacementUnit (X : ConsumerC) (hX : IsCofibrant X) :
    WeakEquivalence (Quillen.replacementUnit adj X) :=
  identity_replacement_conditions.1 X hX

/-- The concrete replacement-counit composite is a weak equivalence at a fibrant complex. -/
theorem identity_replacementCounit (Y : ConsumerC) (hY : IsFibrant Y) :
    WeakEquivalence (Quillen.replacementCounit adj Y) :=
  identity_replacement_conditions.2 Y hY

/-- The concrete localizer/derived comparison is compatible with the canonical derived counits. -/
theorem localizedDerivedIso_hom_fac :
    Functor.whiskerLeft (CofibrantObject.ι ⋙ (W).Q) localizedDerivedIso.hom ≫
      Quillen.cofibrantTotalLeftDerivedCounit (W).Q (W).Q (𝟭 ConsumerC) =
        Quillen.localizedFunctorCounit (W).Q (W).Q (𝟭 ConsumerC) :=
  Quillen.localizedFunctorIsoTotalLeftDerived_hom_fac (W).Q (W).Q (𝟭 ConsumerC)

end

end HomotopicalAlgebra.QuillenEquivalenceConsumer
