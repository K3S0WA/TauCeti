/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.Cofibrant
public import Mathlib.CategoryTheory.PUnit

/-!
# Ordinary-import consumers of the well-order projective structure

The main example uses the nonempty finite well order `Fin 2` and the canonical model structure
on the discrete one-object category. Its initial diagram has isomorphic
latching maps, so it is cofibrant and the final colimit theorem applies to its identity map.
Both recursive factorizations and their lifting properties are also exercised. A separate
`PEmpty` example witnesses the helper factorization on the empty order.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite

namespace HomotopicalAlgebra.Projective.WellOrder.Consumer

noncomputable section

/-- The discrete one-object base category used by the ordinary-import checks. -/
abbrev ConsumerC := Discrete PUnit

/-- Every map in the one-object category is a fibration. -/
@[instance_reducible]
local instance consumerFibrations : CategoryWithFibrations ConsumerC := ⟨⊤⟩

/-- Every map in the one-object category is a cofibration. -/
@[instance_reducible]
local instance consumerCofibrations : CategoryWithCofibrations ConsumerC := ⟨⊤⟩

/-- Every map in the one-object category is a weak equivalence. -/
@[instance_reducible]
local instance consumerWeakEquivalences : CategoryWithWeakEquivalences ConsumerC := ⟨⊤⟩

/-- Every map in the one-object category factors through its target. -/
local instance consumerHasFactorization : HasFactorization (⊤ : MorphismProperty ConsumerC) ⊤ where
  nonempty_mapFactorizationData {X Y} f := ⟨{
    Z := Y
    i := f
    p := 𝟙 _
    fac := by simp
    hi := trivial
    hp := trivial }⟩

/-- Every map in the one-object category is stable under retracts. -/
local instance consumerTopRetracts : (⊤ : MorphismProperty ConsumerC).IsStableUnderRetracts where
  of_retract := by intros; trivial

/-- Every map in the one-object category satisfies two out of three. -/
local instance consumerWeakTwoOutOfThree :
    (weakEquivalences ConsumerC).HasTwoOutOfThreeProperty := by
  change (⊤ : MorphismProperty ConsumerC).HasTwoOutOfThreeProperty
  infer_instance

/-- Every square in the one-object category has the unique diagonal lift. -/
local instance consumerWfs : IsWeakFactorizationSystem (⊤ : MorphismProperty ConsumerC) ⊤ := by
  apply IsWeakFactorizationSystem.mk'
  intro A B X Y i p _hi _hp
  exact ⟨fun {a b} _ ↦ CommSq.HasLift.mk'
    { l := eqToHom (Subsingleton.elim _ _)
      fac_left := Subsingleton.elim _ _
      fac_right := Subsingleton.elim _ _ }⟩

/-- The cofibration/trivial-fibration WFS on the discrete one-object category. -/
local instance consumerWfsCof : IsWeakFactorizationSystem (cofibrations ConsumerC)
    (trivialFibrations ConsumerC) := by
  change IsWeakFactorizationSystem (⊤ : MorphismProperty ConsumerC)
    ((⊤ : MorphismProperty ConsumerC) ⊓ ⊤)
  simp only [inf_top_eq]
  infer_instance

/-- The trivial-cofibration/fibration WFS on the discrete one-object category. -/
local instance consumerWfsTriv : IsWeakFactorizationSystem (trivialCofibrations ConsumerC)
    (fibrations ConsumerC) := by
  change IsWeakFactorizationSystem ((⊤ : MorphismProperty ConsumerC) ⊓ ⊤)
    (⊤ : MorphismProperty ConsumerC)
  simp only [inf_top_eq]
  infer_instance

/-- The canonical model structure on the discrete one-object category. -/
@[instance_reducible]
local instance consumerModelCategory : ModelCategory ConsumerC :=
  ModelCategory.mk' ConsumerC

-- Use the finished model category's class projections below, not the construction instances.
attribute [-instance] consumerFibrations consumerCofibrations consumerWeakEquivalences

/-- The initial diagram on the nonempty finite well order `Fin 2`. -/
abbrev initialFinTwo : Fin 2 ⥤ ConsumerC := ⊥_ (Fin 2 ⥤ ConsumerC)

/-- Every latching map of the initial `Fin 2` diagram is a cofibration. -/
lemma initialFinTwo_latching_cofibration (t : Fin 2) :
    Cofibration (latchingMap initialFinTwo t) := by
  let h0 := initialWellOrderObjIsInitial (C := ConsumerC) t
  let hL := initialWellOrderLatchingIsInitial (C := ConsumerC) t
  let e := hL.uniqueUpToIso h0
  have he : latchingMap initialFinTwo t = e.hom := hL.hom_ext _ _
  rw [cofibration_iff, he]
  change (⊤ : MorphismProperty ConsumerC) e.hom
  trivial

/-- The initial `Fin 2` diagram satisfies the canonical-latching characterization. -/
lemma initialFinTwo_isCofibrant : IsCofibrant initialFinTwo :=
  (isCofibrant_wellOrder_iff initialFinTwo).2 initialFinTwo_latching_cofibration

/-- The final colimit theorem applies to the identity map of the initial `Fin 2` diagram. -/
theorem initialFinTwo_colimMap_identity : WeakEquivalence (colimMap (𝟙 initialFinTwo)) := by
  apply weakEquivalence_colimMap_of_isCofibrant (𝟙 initialFinTwo)
  · exact initialFinTwo_latching_cofibration
  · exact initialFinTwo_latching_cofibration
  · intro j
    infer_instance

/-- The recursive cofibration/trivial-fibration factorization on `Fin 2`. -/
def initialFinTwo_cofibrationFactorization :
    MapFactorizationData (Relative (cofibrations ConsumerC))
      ((trivialFibrations ConsumerC).functorCategory (Fin 2)) (𝟙 initialFinTwo) :=
  recursiveFactorizationData (𝟙 initialFinTwo)
    (I := cofibrations ConsumerC) (J' := trivialFibrations ConsumerC)

/-- The cofibration/trivial-fibration lifting class obtained by recursion. -/
theorem initialFinTwo_cofibrationLifting :
    HasLiftingProperty initialFinTwo_cofibrationFactorization.i
      initialFinTwo_cofibrationFactorization.p :=
  LiftOn.hasLiftingProperty_of_relative initialFinTwo_cofibrationFactorization.hi
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp)
    initialFinTwo_cofibrationFactorization.hp

/-- The recursive trivial-cofibration/fibration factorization on `Fin 2`. -/
def initialFinTwo_trivialCofibrationFactorization :
    MapFactorizationData (Relative (trivialCofibrations ConsumerC))
      ((fibrations ConsumerC).functorCategory (Fin 2)) (𝟙 initialFinTwo) :=
  recursiveFactorizationData (𝟙 initialFinTwo)
    (I := trivialCofibrations ConsumerC) (J' := fibrations ConsumerC)

/-- The trivial-cofibration/fibration lifting class obtained by recursion. -/
theorem initialFinTwo_trivialCofibrationLifting :
    HasLiftingProperty initialFinTwo_trivialCofibrationFactorization.i
      initialFinTwo_trivialCofibrationFactorization.p :=
  LiftOn.hasLiftingProperty_of_relative initialFinTwo_trivialCofibrationFactorization.hi
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp)
    initialFinTwo_trivialCofibrationFactorization.hp

/-- The empty-order helper factorization, separate from the main `Fin 2` roadmap example. -/
def emptyOrderFactorization :
    MapFactorizationData (Relative (cofibrations ConsumerC))
      ((trivialFibrations ConsumerC).functorCategory PEmpty)
      (𝟙 (⊥_ (PEmpty ⥤ ConsumerC))) :=
  recursiveFactorizationData (𝟙 (⊥_ (PEmpty ⥤ ConsumerC)))
    (I := cofibrations ConsumerC) (J' := trivialFibrations ConsumerC)

end

end HomotopicalAlgebra.Projective.WellOrder.Consumer
