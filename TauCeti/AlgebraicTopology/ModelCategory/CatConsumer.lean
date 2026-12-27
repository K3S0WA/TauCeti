/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Cat

/-!
# Ordinary-import consumer of the canonical model structure on `Cat`

This module checks that the scoped canonical structure and every exact class, factorization,
cofibrancy, fibrancy and properness conclusion can be used through an ordinary import.
-/

public section

universe v

open CategoryTheory MorphismProperty HomotopicalAlgebra

namespace CategoryTheory.Cat.CanonicalModelConsumer

open scoped CategoryTheory.Cat.CanonicalModel

/-- The scoped canonical model structure is available on `Cat`. -/
@[instance_reducible]
noncomputable def modelCategory_consumer : ModelCategory Cat.{v, v} := CanonicalModel.modelCategory

/-- The weak equivalences are exactly equivalences of categories. -/
theorem weakEquivalences_consumer : weakEquivalences Cat.{v, v} = CanonicalModel.equivalences :=
  CanonicalModel.weakEquivalences_modelCategory

/-- The cofibrations are exactly functors injective on objects. -/
theorem cofibrations_consumer : cofibrations Cat.{v, v} = CanonicalModel.injectiveOnObjects :=
  CanonicalModel.cofibrations_modelCategory

/-- The fibrations are exactly isofibrations. -/
theorem fibrations_consumer : fibrations Cat.{v, v} = CanonicalModel.isofibrations :=
  CanonicalModel.fibrations_modelCategory

/-- The trivial cofibrations are exactly injective-on-objects equivalences. -/
theorem trivialCofibrations_consumer :
    trivialCofibrations Cat.{v, v} =
      CanonicalModel.injectiveOnObjects ⊓ CanonicalModel.equivalences :=
  CanonicalModel.trivialCofibrations_modelCategory

/-- The trivial fibrations are exactly isofibrations that are equivalences. -/
theorem trivialFibrations_consumer :
    trivialFibrations Cat.{v, v} = CanonicalModel.isofibrations ⊓ CanonicalModel.equivalences :=
  CanonicalModel.trivialFibrations_modelCategory

/-- A trivial cofibration lifts against every fibration in the canonical structure. -/
theorem lifting_trivialCofibration_consumer {A B X Y : Cat.{v, v}} (i : A ⟶ B) (p : X ⟶ Y)
    [Cofibration i] [WeakEquivalence i] [Fibration p] : HasLiftingProperty i p :=
  inferInstance

/-- A cofibration lifts against every trivial fibration in the canonical structure. -/
theorem lifting_trivialFibration_consumer {A B X Y : Cat.{v, v}} (i : A ⟶ B) (p : X ⟶ Y)
    [Cofibration i] [Fibration p] [WeakEquivalence p] : HasLiftingProperty i p :=
  inferInstance

/-- Every functor has a trivial-cofibration/fibration factorization. -/
theorem factorization_trivialCofibration_consumer :
    HasFactorization (trivialCofibrations Cat.{v, v}) (fibrations Cat.{v, v}) :=
  inferInstance

/-- Every functor has a cofibration/trivial-fibration factorization. -/
theorem factorization_trivialFibration_consumer :
    HasFactorization (cofibrations Cat.{v, v}) (trivialFibrations Cat.{v, v}) :=
  inferInstance

/-- Every small category is cofibrant in the canonical structure. -/
theorem isCofibrant_consumer (C : Cat.{v, v}) : IsCofibrant C :=
  CanonicalModel.isCofibrant C

/-- Every small category is fibrant in the canonical structure. -/
theorem isFibrant_consumer (C : Cat.{v, v}) : IsFibrant C :=
  CanonicalModel.isFibrant C

/-- The canonical model structure is left proper. -/
theorem isLeftProper_consumer : IsLeftProper Cat.{v, v} :=
  CanonicalModel.isLeftProper

/-- The canonical model structure is right proper. -/
theorem isRightProper_consumer : IsRightProper Cat.{v, v} :=
  CanonicalModel.isRightProper

end CategoryTheory.Cat.CanonicalModelConsumer
