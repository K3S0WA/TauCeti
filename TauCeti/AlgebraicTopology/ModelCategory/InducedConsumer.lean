/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Induced
public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleConsumer

/-!
# Ordinary-import checks for induced model structures

This consumer applies both directions of the right-induced existence criterion and constructs the
structure induced by the identity functor on the public empty-generator model category of types.
-/

public section

namespace HomotopicalAlgebra.InducedModelConsumer

open CategoryTheory Limits MorphismProperty

universe v v' u u' w

/-- The full right-induced existence assertion, including all five class equalities. -/
abbrev RightInducedExistence {M : Type u} [Category.{v} M] [ModelCategory M]
    {C : Type u'} [Category.{v'} C] (U : C ⥤ M) : Prop :=
  ∃ MC : ModelCategory C,
    @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
        (weakEquivalences M).inverseImage U ∧
      @fibrations _ _ MC.categoryWithFibrations = (fibrations M).inverseImage U ∧
      @cofibrations _ _ MC.categoryWithCofibrations =
        ((trivialFibrations M).inverseImage U).llp ∧
      @trivialCofibrations _ _ MC.categoryWithCofibrations MC.categoryWithWeakEquivalences =
        ((fibrations M).inverseImage U).llp ∧
      @trivialFibrations _ _ MC.categoryWithFibrations MC.categoryWithWeakEquivalences =
        (trivialFibrations M).inverseImage U

section Generic

variable {M : Type u} [Category.{v} M] [ModelCategory M]
variable {C : Type u'} [Category.{v'} C] (U : C ⥤ M) [U.IsRightAdjoint]
variable [HasFiniteLimits C] [HasFiniteColimits C]
variable [HasFactorization ((trivialFibrations M).inverseImage U).llp
  ((trivialFibrations M).inverseImage U)]
variable [HasFactorization ((fibrations M).inverseImage U).llp
  ((fibrations M).inverseImage U)]

/-- The acyclicity criterion constructs a structure with exactly the prescribed classes. -/
theorem exists_of_acyclicity
    (h : ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U) :
    RightInducedExistence U :=
  (exists_rightInduced_iff U).2 h

/-- Any structure with the prescribed classes satisfies the acyclicity criterion. -/
theorem acyclicity_of_exists (h : RightInducedExistence U) :
    ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U :=
  (exists_rightInduced_iff U).1 h

end Generic

section Types

/-- The nonempty model category used for the concrete identity-adjunction check. -/
local instance typeModelCategoryInstance : ModelCategory (Type w) :=
  AccessibleModelConsumer.typeModelCategory

/-- The identity functor is a right adjoint. -/
local instance idIsRightAdjoint : (𝟭 (Type w)).IsRightAdjoint :=
  ⟨⟨𝟭 (Type w), ⟨Adjunction.id⟩⟩⟩

/-- The first right-lifted factorization premise along the identity. -/
local instance idTrivialFibrationFactorization :
    HasFactorization ((trivialFibrations (Type w)).inverseImage (𝟭 (Type w))).llp
      ((trivialFibrations (Type w)).inverseImage (𝟭 (Type w))) := by
  rw [inverseImage_id, trivialFibrations_llp]
  infer_instance

/-- The second right-lifted factorization premise along the identity. -/
local instance idFibrationFactorization :
    HasFactorization ((fibrations (Type w)).inverseImage (𝟭 (Type w))).llp
      ((fibrations (Type w)).inverseImage (𝟭 (Type w))) := by
  rw [inverseImage_id, fibrations_llp]
  infer_instance

/-- The identity adjunction satisfies the right-induced acyclicity criterion. -/
theorem id_acyclicity :
    ((fibrations (Type w)).inverseImage (𝟭 (Type w))).llp ≤
      (weakEquivalences (Type w)).inverseImage (𝟭 (Type w)) := by
  simpa only [inverseImage_id, fibrations_llp] using
    (trivialCofibrations_sub_weakEquivalences (Type w))

/-- The concrete model structure obtained from the identity right adjunction. -/
@[instance_reducible]
noncomputable def typeRightInducedModelCategory : ModelCategory (Type w) :=
  ((exists_rightInduced_iff (𝟭 (Type w))).2 id_acyclicity).choose

/-- Weak equivalences in the concrete induced structure are created by the identity. -/
theorem typeRightInduced_weakEquivalences :
    @weakEquivalences _ _ typeRightInducedModelCategory.categoryWithWeakEquivalences =
      (weakEquivalences (Type w)).inverseImage (𝟭 (Type w)) :=
  ((exists_rightInduced_iff (𝟭 (Type w))).2 id_acyclicity).choose_spec.1

/-- Trivial cofibrations in the concrete induced structure have the prescribed lifting form. -/
theorem typeRightInduced_trivialCofibrations :
    @trivialCofibrations _ _ typeRightInducedModelCategory.categoryWithCofibrations
        typeRightInducedModelCategory.categoryWithWeakEquivalences =
      ((fibrations (Type w)).inverseImage (𝟭 (Type w))).llp :=
  ((exists_rightInduced_iff (𝟭 (Type w))).2 id_acyclicity).choose_spec.2.2.2.1

end Types

#check @HomotopicalAlgebra.exists_rightInduced_iff
#check @HomotopicalAlgebra.ModelCategory.rightInduced
#check @exists_of_acyclicity
#check @acyclicity_of_exists
#check @typeRightInducedModelCategory
#check @typeRightInduced_weakEquivalences
#check @typeRightInduced_trivialCofibrations

#print axioms HomotopicalAlgebra.rightInduced_trivialCofibrations_eq
#print axioms HomotopicalAlgebra.ModelCategory.rightInduced
#print axioms HomotopicalAlgebra.exists_rightInduced_iff
#print axioms exists_of_acyclicity
#print axioms acyclicity_of_exists
#print axioms typeRightInducedModelCategory
#print axioms typeRightInduced_trivialCofibrations

end HomotopicalAlgebra.InducedModelConsumer
