/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunction

/-!
# Concrete consumer of derived adjunctions

The trivial model structure on sets has isomorphisms as weak equivalences and all maps as
cofibrations and fibrations. The identity adjunction on this genuine model category has actual
canonical total left and right derived pairs. The final declarations apply both compatibility
equations for its canonical derived adjunction at the nonempty set `PUnit`.
-/

public section

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra.DerivedAdjunctionConsumer

/-- The trivial model structure on sets: isomorphisms are weak equivalences, and all maps are
cofibrations and fibrations. -/
@[instance_reducible]
def setsModelCategory : ModelCategory Type := by
  letI : CategoryWithFibrations Type := ⟨⊤⟩
  letI : CategoryWithCofibrations Type := ⟨⊤⟩
  letI : CategoryWithWeakEquivalences Type := ⟨isomorphisms Type⟩
  refine
    { cm2 := ?_
      cm3a := ?_
      cm3b := ?_
      cm3c := ?_
      cm4a := ?_
      cm4b := ?_
      cm5a := ?_
      cm5b := ?_ }
  -- CM2 and weak-equivalence retracts reduce to the standard properties of isomorphisms.
  · change (isomorphisms Type).HasTwoOutOfThreeProperty
    infer_instance
  · change (isomorphisms Type).IsStableUnderRetracts
    infer_instance
  -- The class of all morphisms is stable under retracts.
  · change (⊤ : MorphismProperty Type).IsStableUnderRetracts
    exact ⟨fun _ _ => trivial⟩
  · change (⊤ : MorphismProperty Type).IsStableUnderRetracts
    exact ⟨fun _ _ => trivial⟩
  -- In either lifting axiom, the map which is a weak equivalence is an isomorphism.
  · intro A B X Y i p _ hi _
    have : IsIso i := (isomorphisms.iff i).1 ((weakEquivalence_iff i).1 hi)
    infer_instance
  · intro A B X Y i p _ _ hp
    have : IsIso p := (isomorphisms.iff p).1 ((weakEquivalence_iff p).1 hp)
    infer_instance
  -- Factor through the source, using the identity as trivial cofibration.
  · refine ⟨fun {X Y} f => ⟨{
      Z := X
      i := 𝟙 X
      p := f
      fac := Category.id_comp _
      hi := ⟨trivial, isomorphisms.infer_property _⟩
      hp := trivial }⟩⟩
  -- Factor through the target, using the identity as trivial fibration.
  · refine ⟨fun {X Y} f => ⟨{
      Z := Y
      i := f
      p := 𝟙 Y
      fac := Category.comp_id _
      hi := trivial
      hp := ⟨trivial, isomorphisms.infer_property _⟩ }⟩⟩

attribute [local instance] setsModelCategory

local notation "W" => weakEquivalences Type

/-- The identity on sets has a canonical total left derived functor. -/
local instance setsHasLeftDerived :
    (𝟭 Type ⋙ (W).Q).HasLeftDerivedFunctor W :=
  hasLeftDerivedFunctor_of_isLeftQuillen (𝟭 Type) (W).Q

/-- The identity on sets has a canonical total right derived functor. -/
local instance setsHasRightDerived :
    (𝟭 Type ⋙ (W).Q).HasRightDerivedFunctor W :=
  hasRightDerivedFunctor_of_isRightQuillen (𝟭 Type) (W).Q

noncomputable section

/-- The actual canonical total left derived functor of the identity on sets. -/
noncomputable abbrev setsLF : (W).Localization ⥤ (W).Localization :=
  (𝟭 Type ⋙ (W).Q).totalLeftDerived (W).Q W

/-- The canonical counit of the total left derived pair of the identity on sets. -/
noncomputable abbrev setsAlpha : (W).Q ⋙ setsLF ⟶ 𝟭 Type ⋙ (W).Q :=
  (𝟭 Type ⋙ (W).Q).totalLeftDerivedCounit (W).Q W

/-- The actual canonical total right derived functor of the identity on sets. -/
noncomputable abbrev setsRG : (W).Localization ⥤ (W).Localization :=
  (𝟭 Type ⋙ (W).Q).totalRightDerived (W).Q W

/-- The canonical unit of the total right derived pair of the identity on sets. -/
noncomputable abbrev setsBeta : 𝟭 Type ⋙ (W).Q ⟶ (W).Q ⋙ setsRG :=
  (𝟭 Type ⋙ (W).Q).totalRightDerivedUnit (W).Q W

/-- The canonical left derived pair of the identity on sets. -/
theorem setsIsLeftDerived : setsLF.IsLeftDerivedFunctor setsAlpha W := by
  infer_instance

/-- The canonical right derived pair of the identity on sets. -/
theorem setsIsRightDerived : setsRG.IsRightDerivedFunctor setsBeta W := by
  infer_instance

/-- The canonical derived adjunction of the identity Quillen adjunction on sets. -/
noncomputable abbrev setsDerivedAdjunction : setsLF ⊣ setsRG :=
  derivedAdjunction (Adjunction.id : 𝟭 Type ⊣ 𝟭 Type) (W).Q (W).Q

/-- The unit compatibility equation applied at the concrete nonempty set `PUnit`. -/
theorem setsUnitCompatibility :
    setsDerivedAdjunction.unit.app ((W).Q.obj PUnit) ≫ setsRG.map (setsAlpha.app PUnit) =
      (W).Q.map ((Adjunction.id : 𝟭 Type ⊣ 𝟭 Type).unit.app PUnit) ≫
        setsBeta.app ((𝟭 Type).obj PUnit) :=
  derivedAdjunction_unit_fac_app (Adjunction.id : 𝟭 Type ⊣ 𝟭 Type) (W).Q (W).Q PUnit

/-- The counit compatibility equation applied at the concrete nonempty set `PUnit`. -/
theorem setsCounitCompatibility :
    setsLF.map (setsBeta.app PUnit) ≫ setsDerivedAdjunction.counit.app ((W).Q.obj PUnit) =
      setsAlpha.app ((𝟭 Type).obj PUnit) ≫
        (W).Q.map ((Adjunction.id : 𝟭 Type ⊣ 𝟭 Type).counit.app PUnit) :=
  derivedAdjunction_counit_fac_app (Adjunction.id : 𝟭 Type ⊣ 𝟭 Type) (W).Q (W).Q PUnit

end

end HomotopicalAlgebra.DerivedAdjunctionConsumer
