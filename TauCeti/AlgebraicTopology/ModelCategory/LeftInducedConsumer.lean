/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.LeftInduced

/-!
# Ordinary-import consumer of left-induced model structures

This module constructs the standard model structure on `Type w`: weak equivalences are
isomorphisms, while all maps are cofibrations and fibrations. It then applies both directions of
`exists_leftInduced_iff` to the identity adjunction and checks all five classes of the resulting
named left-induced structure. A non-bijective map is checked not to be a weak equivalence.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.LeftInducedConsumer

universe w

/-- Every map factors as itself followed by an identity, giving the `(⊤, isomorphisms)` system. -/
local instance topIsomorphismsFactorization :
    HasFactorization (⊤ : MorphismProperty (Type w)) (isomorphisms (Type w)) where
  nonempty_mapFactorizationData {X Y} f := ⟨{
    Z := Y
    i := f
    p := 𝟙 Y
    fac := by simp
    hi := top_apply f
    hp := inferInstance }⟩

/-- Every map factors as an identity followed by itself, giving the `(isomorphisms, ⊤)` system. -/
local instance isomorphismsTopFactorization :
    HasFactorization (isomorphisms (Type w)) (⊤ : MorphismProperty (Type w)) where
  nonempty_mapFactorizationData {X Y} f := ⟨{
    Z := X
    i := 𝟙 X
    p := f
    fac := by simp
    hi := inferInstance
    hp := top_apply f }⟩

/-- The top morphism class is stable under retracts. -/
local instance topIsStableUnderRetracts :
    (⊤ : MorphismProperty (Type w)).IsStableUnderRetracts where
  of_retract _ _ := top_apply _

/-- The `(⊤, isomorphisms)` weak factorization system on types. -/
local instance topIsomorphismsWFS :
    IsWeakFactorizationSystem (⊤ : MorphismProperty (Type w)) (isomorphisms (Type w)) :=
  IsWeakFactorizationSystem.mk' _ _ (fun _ p _ hp ↦ by
    let _ : IsIso p := hp
    infer_instance)

/-- The `(isomorphisms, ⊤)` weak factorization system on types. -/
local instance isomorphismsTopWFS :
    IsWeakFactorizationSystem (isomorphisms (Type w)) (⊤ : MorphismProperty (Type w)) :=
  IsWeakFactorizationSystem.mk' _ _ (fun i _ hi _ ↦ by
    let _ : IsIso i := hi
    infer_instance)

/-- Isomorphisms are the weak equivalences of the concrete consumer. -/
local instance typeWeakEquivalences : CategoryWithWeakEquivalences (Type w) where
  weakEquivalences := isomorphisms (Type w)

/-- Two out of three for the concrete weak equivalences. -/
local instance typeWeakEquivalencesTwoOutOfThree :
    (weakEquivalences (Type w)).HasTwoOutOfThreeProperty :=
  inferInstanceAs ((isomorphisms (Type w)).HasTwoOutOfThreeProperty)

/-- Every map of types is a cofibration in the concrete consumer. -/
local instance typeCofibrations : CategoryWithCofibrations (Type w) where
  cofibrations := ⊤

/-- Every map of types is a fibration in the concrete consumer. -/
local instance typeFibrations : CategoryWithFibrations (Type w) where
  fibrations := ⊤

/-- Cofibrations in the concrete type structure are arbitrary maps. -/
theorem type_cofibrations : cofibrations (Type w) = ⊤ := rfl

/-- Fibrations in the concrete type structure are arbitrary maps. -/
theorem type_fibrations : fibrations (Type w) = ⊤ := rfl

/-- Weak equivalences in the concrete type structure are isomorphisms. -/
theorem type_weakEquivalences : weakEquivalences (Type w) = isomorphisms (Type w) := rfl

/-- Trivial cofibrations in the concrete type structure are isomorphisms. -/
theorem type_trivialCofibrations :
    trivialCofibrations (Type w) = isomorphisms (Type w) := by
  ext X Y f
  exact ⟨fun hf ↦ hf.2, fun hf ↦ ⟨top_apply f, hf⟩⟩

/-- Trivial fibrations in the concrete type structure are isomorphisms. -/
theorem type_trivialFibrations :
    trivialFibrations (Type w) = isomorphisms (Type w) := by
  ext X Y f
  exact ⟨fun hf ↦ hf.2, fun hf ↦ ⟨top_apply f, hf⟩⟩

/-- The cofibration/trivial-fibration system of the concrete type structure. -/
local instance typeCofibrationsWFS :
    IsWeakFactorizationSystem (cofibrations (Type w)) (trivialFibrations (Type w)) := by
  rw [type_cofibrations, type_trivialFibrations]
  exact topIsomorphismsWFS

/-- The trivial-cofibration/fibration system of the concrete type structure. -/
local instance typeTrivialCofibrationsWFS :
    IsWeakFactorizationSystem (trivialCofibrations (Type w)) (fibrations (Type w)) := by
  rw [type_trivialCofibrations, type_fibrations]
  exact isomorphismsTopWFS

/-- The standard model structure on types with isomorphisms as weak equivalences. -/
@[expose, instance_reducible]
def typeModelCategory : ModelCategory (Type w) := ModelCategory.mk' (Type w)

/-- Install the concrete structure locally for the ordinary-import checks. -/
local instance typeModelCategoryInstance : ModelCategory (Type w) := typeModelCategory

/-- The first left-lifted factorization premise for the identity functor. -/
local instance identityCofibrationFactorization :
    HasFactorization ((cofibrations (Type w)).inverseImage (𝟭 (Type w)))
      ((cofibrations (Type w)).inverseImage (𝟭 (Type w))).rlp := by
  rw [inverseImage_id, type_cofibrations,
    rlp_eq_of_wfs (⊤ : MorphismProperty (Type w)) (isomorphisms (Type w))]
  exact topIsomorphismsFactorization

/-- The second left-lifted factorization premise for the identity functor. -/
local instance identityTrivialCofibrationFactorization :
    HasFactorization ((trivialCofibrations (Type w)).inverseImage (𝟭 (Type w)))
      ((trivialCofibrations (Type w)).inverseImage (𝟭 (Type w))).rlp := by
  rw [inverseImage_id, type_trivialCofibrations,
    rlp_eq_of_wfs (isomorphisms (Type w)) (⊤ : MorphismProperty (Type w))]
  exact isomorphismsTopFactorization

/-- Direct proof of the left acyclicity condition for the identity on the type structure. -/
theorem identity_acyclicity :
    ((cofibrations (Type w)).inverseImage (𝟭 (Type w))).rlp ≤
      (weakEquivalences (Type w)).inverseImage (𝟭 (Type w)) := by
  rw [inverseImage_id, inverseImage_id, type_cofibrations, type_weakEquivalences,
    rlp_eq_of_wfs (⊤ : MorphismProperty (Type w)) (isomorphisms (Type w))]

/-- The full left-induced existence assertion for the identity on the type structure. -/
abbrev IdentityLeftInducedExistence : Prop :=
  ∃ MK : ModelCategory (Type w),
    @weakEquivalences _ _ MK.categoryWithWeakEquivalences =
        (weakEquivalences (Type w)).inverseImage (𝟭 (Type w)) ∧
      @cofibrations _ _ MK.categoryWithCofibrations =
        (cofibrations (Type w)).inverseImage (𝟭 (Type w)) ∧
      @fibrations _ _ MK.categoryWithFibrations =
        ((trivialCofibrations (Type w)).inverseImage (𝟭 (Type w))).rlp ∧
      @trivialCofibrations _ _ MK.categoryWithCofibrations MK.categoryWithWeakEquivalences =
        (trivialCofibrations (Type w)).inverseImage (𝟭 (Type w)) ∧
      @trivialFibrations _ _ MK.categoryWithFibrations MK.categoryWithWeakEquivalences =
        ((cofibrations (Type w)).inverseImage (𝟭 (Type w))).rlp

/-- The original type structure has all five classes prescribed for identity left induction. -/
theorem identity_exists_typeModelCategory : IdentityLeftInducedExistence.{w} := by
  refine ⟨typeModelCategory, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [inverseImage_id]
  · simp only [inverseImage_id]
  · rw [inverseImage_id, type_fibrations, type_trivialCofibrations,
      rlp_eq_of_wfs (isomorphisms (Type w)) (⊤ : MorphismProperty (Type w))]
  · rw [inverseImage_id, type_trivialCofibrations]
  · rw [inverseImage_id, type_trivialFibrations, type_cofibrations,
      rlp_eq_of_wfs (⊤ : MorphismProperty (Type w)) (isomorphisms (Type w))]

/-- The forward direction of the iff recovers acyclicity from the existing type structure. -/
theorem identity_acyclicity_of_exists :
    ((cofibrations (Type w)).inverseImage (𝟭 (Type w))).rlp ≤
      (weakEquivalences (Type w)).inverseImage (𝟭 (Type w)) :=
  (exists_leftInduced_iff (𝟭 (Type w))).1 identity_exists_typeModelCategory

/-- The backward direction of the iff constructs a left-induced structure from acyclicity. -/
theorem identity_exists_leftInduced : IdentityLeftInducedExistence.{w} :=
  (exists_leftInduced_iff (𝟭 (Type w))).2 identity_acyclicity

/-- The named left-induced structure on types along the identity functor. -/
@[expose, instance_reducible]
def identityLeftInduced : ModelCategory (Type w) :=
  ModelCategory.leftInduced (𝟭 (Type w)) identity_acyclicity

/-- Its weak equivalences are created by the identity. -/
theorem identityLeftInduced_weakEquivalences :
    @weakEquivalences _ _ identityLeftInduced.categoryWithWeakEquivalences =
      (weakEquivalences (Type w)).inverseImage (𝟭 (Type w)) :=
  ModelCategory.weakEquivalences_leftInduced (𝟭 (Type w)) identity_acyclicity

/-- Its cofibrations are created by the identity. -/
theorem identityLeftInduced_cofibrations :
    @cofibrations _ _ identityLeftInduced.categoryWithCofibrations =
      (cofibrations (Type w)).inverseImage (𝟭 (Type w)) :=
  ModelCategory.cofibrations_leftInduced (𝟭 (Type w)) identity_acyclicity

/-- Its fibrations are the prescribed right lifting class. -/
theorem identityLeftInduced_fibrations :
    @fibrations _ _ identityLeftInduced.categoryWithFibrations =
      ((trivialCofibrations (Type w)).inverseImage (𝟭 (Type w))).rlp :=
  ModelCategory.fibrations_leftInduced (𝟭 (Type w)) identity_acyclicity

/-- Its trivial cofibrations are created by the identity. -/
theorem identityLeftInduced_trivialCofibrations :
    @trivialCofibrations _ _ identityLeftInduced.categoryWithCofibrations
        identityLeftInduced.categoryWithWeakEquivalences =
      (trivialCofibrations (Type w)).inverseImage (𝟭 (Type w)) :=
  ModelCategory.trivialCofibrations_leftInduced (𝟭 (Type w)) identity_acyclicity

/-- Its trivial fibrations are the prescribed right lifting class. -/
theorem identityLeftInduced_trivialFibrations :
    @trivialFibrations _ _ identityLeftInduced.categoryWithFibrations
        identityLeftInduced.categoryWithWeakEquivalences =
      ((cofibrations (Type w)).inverseImage (𝟭 (Type w))).rlp :=
  ModelCategory.trivialFibrations_leftInduced (𝟭 (Type w)) identity_acyclicity

/-- The map from `Bool` to a point, which is not bijective. -/
def boolUnit : Bool → PUnit.{1} := fun _ ↦ PUnit.unit

/-- The concrete model structure is nondegenerate: `boolUnit` is not a weak equivalence. -/
theorem boolUnit_not_weakEquivalence :
    ¬ WeakEquivalence (C := Type 0) (X := Bool) (Y := PUnit) (TypeCat.ofHom boolUnit) := by
  rw [weakEquivalence_iff, type_weakEquivalences]
  intro h
  have hb : Function.Bijective boolUnit := (bijective_iff_isIso_ofHom boolUnit).2 h
  have heq : true = false := hb.injective rfl
  simp at heq

end HomotopicalAlgebra.LeftInducedConsumer
