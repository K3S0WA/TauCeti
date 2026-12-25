/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Pi
public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleConsumer

/-!
# Ordinary-import checks for products of model categories

This consumer installs the public empty-generator model structure on two copies of `Type w`.
It checks the componentwise class equalities and accessible-product theorem, and evaluates a
concrete nonidentity endomorphism in the resulting product category.
-/

public section

namespace HomotopicalAlgebra.ModelCategoryProductConsumer

open CategoryTheory MorphismProperty

universe w

/-- The component model structure is the public empty-generator structure on `Type w`. -/
local instance typeModelCategoryInstance : ModelCategory (Type w) :=
  AccessibleModelConsumer.typeModelCategory

/-- The public empty-generator structure on `Type w` is accessible. -/
local instance typeAccessibleModelInstance : IsAccessibleModel.{w} (Type w) :=
  AccessibleModelConsumer.type_isAccessibleModel

/-- The named componentwise model structure on two copies of `Type w`. -/
@[expose, instance_reducible]
def typeTwoModelCategory : ModelCategory (∀ _ : Fin 2, Type w) :=
  piModelCategory

/-- The two-copy structure is the generic product construction. -/
theorem typeTwoModelCategory_eq :
    typeTwoModelCategory.{w} = piModelCategory (C := fun _ : Fin 2 => Type w) :=
  rfl

/-- Install the named product structure for the ordinary-import checks below. -/
local instance typeTwoModelCategoryInstance : ModelCategory (∀ _ : Fin 2, Type w) :=
  typeTwoModelCategory

/-- Fibrations in the two-copy structure are componentwise. -/
theorem typeTwo_fibrations_eq :
    fibrations (∀ _ : Fin 2, Type w) =
      MorphismProperty.pi (fun _ : Fin 2 => fibrations (Type w)) :=
  fibrations_piModelCategory

/-- Cofibrations in the two-copy structure are componentwise. -/
theorem typeTwo_cofibrations_eq :
    cofibrations (∀ _ : Fin 2, Type w) =
      MorphismProperty.pi (fun _ : Fin 2 => cofibrations (Type w)) :=
  cofibrations_piModelCategory

/-- Weak equivalences in the two-copy structure are componentwise. -/
theorem typeTwo_weakEquivalences_eq :
    weakEquivalences (∀ _ : Fin 2, Type w) =
      MorphismProperty.pi (fun _ : Fin 2 => weakEquivalences (Type w)) :=
  weakEquivalences_piModelCategory

/-- The two-copy componentwise model structure is accessible. -/
theorem typeTwo_isAccessibleModel : IsAccessibleModel.{w} (∀ _ : Fin 2, Type w) :=
  isAccessibleModel_pi

/-- The first accessible factorization field of the nonempty two-copy witness. -/
theorem typeTwo_exists_cofibrationFactorizationData :
    ∃ fd : (cofibrations (∀ _ : Fin 2, Type w)).FunctorialFactorizationData
      (trivialFibrations (∀ _ : Fin 2, Type w)), fd.Z.IsAccessible.{w} :=
  typeTwo_isAccessibleModel.exists_cofibrations

/-- The second accessible factorization field of the nonempty two-copy witness. -/
theorem typeTwo_exists_trivialCofibrationFactorizationData :
    ∃ fd : (trivialCofibrations (∀ _ : Fin 2, Type w)).FunctorialFactorizationData
      (fibrations (∀ _ : Fin 2, Type w)), fd.Z.IsAccessible.{w} :=
  typeTwo_isAccessibleModel.exists_trivialCofibrations

/-- Two copies of the type of universe-lifted Booleans. -/
abbrev boolTwoObject : ∀ _ : Fin 2, Type w := fun _ => ULift.{w} Bool

/-- Evaluate the two-copy Boolean object at a component. -/
theorem boolTwoObject_apply (i : Fin 2) : boolTwoObject.{w} i = ULift.{w} Bool :=
  rfl

/-- Pointwise Boolean negation, a concrete endomorphism in the product category. -/
@[expose]
def boolNotTwoMap : boolTwoObject.{w} ⟶ boolTwoObject.{w} :=
  fun _ => ↾fun b : ULift.{w} Bool => ULift.up (!b.down)

/-- Evaluate pointwise Boolean negation. -/
theorem boolNotTwoMap_apply (i : Fin 2) (b : ULift.{w} Bool) :
    boolNotTwoMap.{w} i b = ULift.up (!b.down) := by
  rw [boolNotTwoMap]
  exact TypeCat.ofHom_apply _ _

/-- Pointwise Boolean negation is not the identity, even at either component alone. -/
theorem boolNotTwoMap_ne_id : boolNotTwoMap.{w} ≠ 𝟙 boolTwoObject.{w} := by
  intro h
  have h' := congrFun h (0 : Fin 2)
  have h'' := congrArg (fun f => f (ULift.up false)) h'
  have hid : (𝟙 (ULift.{w} Bool)) (ULift.up false) = ULift.up false :=
    types_id_apply _ _
  rw [Pi.id_apply, boolNotTwoMap_apply, hid] at h''
  have h''' := congrArg ULift.down h''
  exact Bool.noConfusion h'''

#check @HomotopicalAlgebra.piModelCategory
#check @HomotopicalAlgebra.fibrations_piModelCategory
#check @HomotopicalAlgebra.cofibrations_piModelCategory
#check @HomotopicalAlgebra.weakEquivalences_piModelCategory
#check @HomotopicalAlgebra.isAccessibleModel_pi
#check @typeTwoModelCategory
#check @typeTwo_fibrations_eq
#check @typeTwo_cofibrations_eq
#check @typeTwo_weakEquivalences_eq
#check @typeTwo_isAccessibleModel
#check @boolNotTwoMap_ne_id

#print axioms HomotopicalAlgebra.piModelCategory
#print axioms HomotopicalAlgebra.fibrations_piModelCategory
#print axioms HomotopicalAlgebra.cofibrations_piModelCategory
#print axioms HomotopicalAlgebra.weakEquivalences_piModelCategory
#print axioms HomotopicalAlgebra.isAccessibleModel_pi
#print axioms typeTwoModelCategory
#print axioms typeTwo_isAccessibleModel
#print axioms boolNotTwoMap_ne_id

end HomotopicalAlgebra.ModelCategoryProductConsumer
