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
# Concrete two-variable derived-functor consumer

On bounded-below cochain complexes of abelian groups with the injective model structure, every
object is cofibrant. The bifunctor projecting to its second variable satisfies Brown's hypotheses.
Its canonical left derived bifunctor therefore exists, and the cofibrant-pair criterion shows that
its counit is an isomorphism at every pair of objects.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.TwoVariableConsumer

/-- Bounded-below cochain complexes of abelian groups, with modules in universe `0`. -/
abbrev ConsumerC := CochainComplex.Plus (ModuleCat.{0} ℤ)

noncomputable section

/-- The canonical abelian structure on abelian groups. -/
local instance consumerAbelian : Abelian (ModuleCat.{0} ℤ) := ModuleCat.abelian

/-- The preadditive structure induced by `consumerAbelian`. -/
local instance consumerPreadditive : Preadditive (ModuleCat.{0} ℤ) := Abelian.toPreadditive

/-- The single category structure used by both the model structure and the consumer bifunctor. -/
local instance consumerCategory : Category ConsumerC := inferInstance

/-- Quasi-isomorphisms are the weak equivalences of the concrete consumer. -/
local instance consumerWeakEquivalences : CategoryWithWeakEquivalences ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instCategoryWithWeakEquivalences

/-- Monomorphisms are the cofibrations of the concrete consumer. -/
local instance consumerCofibrations : CategoryWithCofibrations ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instCategoryWithCofibrations

/-- The fibrations of the canonical bounded-below injective model structure. -/
local instance consumerFibrations : CategoryWithFibrations ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instCategoryWithFibrations

/-- The canonical model structure on bounded-below cochain complexes of abelian groups. -/
@[instance_reducible]
noncomputable def canonicalModelCategory : ModelCategory ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instModelCategory

/-- The concrete consumer uses its named canonical model structure. -/
local instance consumerModelCategory : ModelCategory ConsumerC := canonicalModelCategory

/-- Every bounded-below cochain complex is cofibrant for the injective model structure. -/
theorem every_isCofibrant (X : ConsumerC) : IsCofibrant X := by
  rw [HomotopicalAlgebra.isCofibrant_iff,
    CochainComplex.Plus.modelCategoryQuillen.cofibration_iff]
  infer_instance

local instance consumerIsCofibrant (X : ConsumerC) : IsCofibrant X := every_isCofibrant X

local notation "W" => weakEquivalences ConsumerC

/-- A functor satisfying Brown's isomorphism-valued hypothesis on bounded-below complexes sends
every weak equivalence to an isomorphism. -/
theorem isIso_map_of_weakEquivalence {E : Type*} [Category* E] (G : ConsumerC ⥤ E)
    (hG : ∀ ⦃X Y : ConsumerC⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → IsIso (G.map f))
    {X Y : ConsumerC} (f : X ⟶ Y) [WeakEquivalence f] : IsIso (G.map f) :=
  map_mem_of_weakEquivalence_of_isCofibrant G (isomorphisms E)
    (fun {_ _} g _ _ hCof hwe ↦ hG g (every_isCofibrant _) (every_isCofibrant _) hCof hwe) f

/-- Under the same hypothesis, the functor induced by `G` itself on the localization is a left
derived functor, with the canonical localization counit. -/
theorem selfLeftDerived_of_brown {E : Type*} [Category* E] (G : ConsumerC ⥤ E)
    (hG : ∀ ⦃X Y : ConsumerC⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → IsIso (G.map f)) :
    ∃ h : (W).IsInvertedBy G,
      (Localization.lift G h (W).Q).IsLeftDerivedFunctor
        (Localization.fac G h (W).Q).hom W := by
  have h : (W).IsInvertedBy G := by
    intro X Y f hf
    let _ : WeakEquivalence f := (weakEquivalence_iff f).2 hf
    exact isIso_map_of_weakEquivalence G hG f
  exact ⟨h, inferInstance⟩

/-- Identity containment for the concrete weak equivalences. -/
local instance consumerContainsIdentities : (W).ContainsIdentities := inferInstance

/-- The bifunctor projecting a pair to its second object. -/
abbrev projectionBifunctor : ConsumerC ⥤ ConsumerC ⥤ ConsumerC :=
  (Functor.const ConsumerC).obj (𝟭 ConsumerC)

/-- The projection bifunctor followed by canonical localization. -/
abbrev localizedProjection : ConsumerC ⥤ ConsumerC ⥤ (W).Localization :=
  projectionBifunctor ⋙
    (Functor.whiskeringRight ConsumerC ConsumerC (W).Localization).obj (W).Q

/-- The second-variable functors of the projection bifunctor satisfy Brown's hypothesis. -/
theorem brown_fixed_first (X₁ : ConsumerC) (_ : IsCofibrant X₁) :
    ∀ ⦃X₂ Y₂ : ConsumerC⦄ (f : X₂ ⟶ Y₂), IsCofibrant X₂ → IsCofibrant Y₂ →
      Cofibration f → WeakEquivalence f → W ((projectionBifunctor.obj X₁).map f) := by
  intro X₂ Y₂ f _ _ _ hwe
  exact (weakEquivalence_iff f).1 hwe

/-- The first-variable functors of the projection bifunctor satisfy Brown's hypothesis. -/
theorem brown_fixed_second (X₂ : ConsumerC) (_ : IsCofibrant X₂) :
    ∀ ⦃X₁ Y₁ : ConsumerC⦄ (f : X₁ ⟶ Y₁), IsCofibrant X₁ → IsCofibrant Y₁ →
      Cofibration f → WeakEquivalence f → W ((projectionBifunctor.flip.obj X₂).map f) := by
  intro X₁ Y₁ f _ _ _ _
  exact (W).id_mem _

/-- The product cofibrant derivability structure derives the localized projection bifunctor. -/
theorem derives_projection :
    ((CofibrantObject.localizerMorphism ConsumerC).prod
      (CofibrantObject.localizerMorphism ConsumerC)).Derives
        (Functor.uncurry.obj projectionBifunctor ⋙ (W).Q) :=
  CofibrantObject.prod_localizerMorphism_derives_uncurry_comp projectionBifunctor W (W).Q
    brown_fixed_first brown_fixed_second

/-- The localized projection bifunctor has a left derived bifunctor. -/
theorem hasLeftDerived_projection :
    Functor.HasLeftDerivedFunctor₂
      localizedProjection W W :=
  hasLeftDerivedFunctor₂_of_cofibrant projectionBifunctor W (W).Q
    brown_fixed_first brown_fixed_second

local instance consumerHasLeftDerived :
    Functor.HasLeftDerivedFunctor₂
      localizedProjection W W :=
  hasLeftDerived_projection

/-- The actual canonical total left derived bifunctor of the localized projection. -/
noncomputable def leftDerived : (W).Localization ⥤ (W).Localization ⥤ (W).Localization :=
  Functor.leftDerived₂
    localizedProjection
    (W).Q (W).Q W W

/-- The canonical counit of `leftDerived`. -/
noncomputable def counit :
    (((Functor.whiskeringLeft₂ (W).Localization).obj (W).Q).obj (W).Q).obj leftDerived ⟶
      localizedProjection :=
  Functor.leftDerivedCounit₂
    localizedProjection
    (W).Q (W).Q W W

/-- The canonical pair `(leftDerived, counit)` is a left derived bifunctor. -/
theorem leftDerived_isLeftDerivedFunctor₂ :
    Functor.IsLeftDerivedFunctor₂ (F := localizedProjection)
      (L₁ := (W).Q) (L₂ := (W).Q) leftDerived counit W W := by
  dsimp [leftDerived, counit]
  infer_instance

/-- The cofibrant-pair criterion applied to the actual canonical pair. -/
theorem leftDerived_criterion :
    Functor.IsLeftDerivedFunctor₂ (F := localizedProjection)
      (L₁ := (W).Q) (L₂ := (W).Q) leftDerived counit W W ↔
      ∀ (X₁ X₂ : ConsumerC), IsCofibrant X₁ → IsCofibrant X₂ →
        IsIso ((counit.app X₁).app X₂) :=
  isLeftDerivedFunctor₂_iff_isIso_app_app_of_isCofibrant projectionBifunctor W (W).Q
    (W).Q (W).Q leftDerived counit brown_fixed_first brown_fixed_second

/-- Since every object is cofibrant, the canonical counit is an isomorphism at every pair. -/
theorem counit_isIso (X₁ X₂ : ConsumerC) : IsIso ((counit.app X₁).app X₂) :=
  leftDerived_criterion.1 leftDerived_isLeftDerivedFunctor₂ X₁ X₂
    (every_isCofibrant X₁) (every_isCofibrant X₂)

end

end HomotopicalAlgebra.TwoVariableConsumer
