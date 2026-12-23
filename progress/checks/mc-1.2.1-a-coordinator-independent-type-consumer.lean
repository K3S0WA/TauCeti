/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.ModelStructureIndependence

/-!
# Concrete consumer of model-structure independence

The trivial model structure on sets has bijections as weak equivalences and all maps as
cofibrations and fibrations. With both model structures equal to this one, the identity functor
and the canonical localization have an actual total left derived pair. The declarations below
apply weak-equivalence transport, the named unique counit-compatible comparison, its
existence-unique corollary, and both counit-isomorphism conclusions at the nonempty set `PUnit`.
-/

@[expose] public section

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra.ModelStructureIndependenceConsumer

open HomotopicalAlgebra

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
  · change (isomorphisms Type).HasTwoOutOfThreeProperty
    infer_instance
  · change (isomorphisms Type).IsStableUnderRetracts
    infer_instance
  · change (⊤ : MorphismProperty Type).IsStableUnderRetracts
    exact ⟨fun _ _ => trivial⟩
  · change (⊤ : MorphismProperty Type).IsStableUnderRetracts
    exact ⟨fun _ _ => trivial⟩
  · intro A B X Y i p _ hi _
    have : IsIso i := (isomorphisms.iff i).1 ((weakEquivalence_iff i).1 hi)
    infer_instance
  · intro A B X Y i p _ _ hp
    have : IsIso p := (isomorphisms.iff p).1 ((weakEquivalence_iff p).1 hp)
    infer_instance
  · refine ⟨fun {X Y} f => ⟨{
      Z := X
      i := 𝟙 X
      p := f
      fac := Category.id_comp _
      hi := ⟨trivial, isomorphisms.infer_property _⟩
      hp := trivial }⟩⟩
  · refine ⟨fun {X Y} f => ⟨{
      Z := Y
      i := f
      p := 𝟙 Y
      fac := Category.comp_id _
      hi := trivial
      hp := ⟨trivial, isomorphisms.infer_property _⟩ }⟩⟩

/-- The weak equivalences of `setsModelCategory` are the isomorphisms. -/
lemma setsModelCategory_weakEquivalences :
    @weakEquivalences _ _ setsModelCategory.categoryWithWeakEquivalences =
      isomorphisms Type := rfl

/-- Every map is a cofibration in `setsModelCategory`. -/
lemma setsModelCategory_cofibrations :
    @cofibrations _ _ setsModelCategory.categoryWithCofibrations = ⊤ := rfl

/-- Every map is a fibration in `setsModelCategory`. -/
lemma setsModelCategory_fibrations :
    @fibrations _ _ setsModelCategory.categoryWithFibrations = ⊤ := rfl

/-- The trivial cofibrations of `setsModelCategory` are the isomorphisms. -/
lemma setsModelCategory_trivialCofibrations :
    @trivialCofibrations _ _ setsModelCategory.categoryWithCofibrations
      setsModelCategory.categoryWithWeakEquivalences = isomorphisms Type := by
  ext X Y f
  exact ⟨fun hf => hf.2, fun hf => ⟨trivial, hf⟩⟩

/-- The trivial fibrations of `setsModelCategory` are the isomorphisms. -/
lemma setsModelCategory_trivialFibrations :
    @trivialFibrations _ _ setsModelCategory.categoryWithFibrations
      setsModelCategory.categoryWithWeakEquivalences = isomorphisms Type := by
  ext X Y f
  exact ⟨fun hf => hf.2, fun hf => ⟨trivial, hf⟩⟩

attribute [local instance] setsModelCategory

/-- Every set is cofibrant in `setsModelCategory`. -/
lemma isCofibrant_sets (X : Type) : IsCofibrant X := by
  change Cofibration (Limits.initial.to X)
  rw [cofibration_iff, setsModelCategory_cofibrations]
  trivial

/-- The identity on sets satisfies Brown's hypothesis for `setsModelCategory`, with target
weak equivalences those of the same model structure. -/
lemma sets_brown :
    ∀ ⦃X Y : Type⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → weakEquivalences Type ((𝟭 Type).map f) := by
  intro X Y f _ _ _ hf
  exact (weakEquivalence_iff f).1 hf

/-- The canonical localization of the identity on sets has a left derived functor. -/
lemma sets_hasLeftDerived :
    (𝟭 Type ⋙ (weakEquivalences Type).Q).HasLeftDerivedFunctor
      (weakEquivalences Type) := by
  let W := weakEquivalences Type
  have hG : W.IsInvertedBy (𝟭 Type ⋙ W.Q) := by
    intro X Y f hf
    exact Localization.inverts W.Q W f hf
  let _ := Functor.hasPointwiseLeftDerivedFunctor_of_inverts _ hG
  exact Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor _ W

attribute [local instance] sets_hasLeftDerived

/-- The actual canonical total left derived functor used in this consumer. -/
noncomputable abbrev setsLF : (weakEquivalences Type).Localization ⥤
    (weakEquivalences Type).Localization :=
  (𝟭 Type ⋙ (weakEquivalences Type).Q).totalLeftDerived
    (weakEquivalences Type).Q (weakEquivalences Type)

/-- The counit of the actual canonical total left derived pair used in this consumer. -/
noncomputable abbrev setsAlpha : (weakEquivalences Type).Q ⋙ setsLF ⟶
    𝟭 Type ⋙ (weakEquivalences Type).Q :=
  (𝟭 Type ⋙ (weakEquivalences Type).Q).totalLeftDerivedCounit
    (weakEquivalences Type).Q (weakEquivalences Type)

/-- The canonical pair `(setsLF, setsAlpha)` is a left derived pair. -/
lemma sets_isLeftDerived :
    setsLF.IsLeftDerivedFunctor setsAlpha (weakEquivalences Type) := by
  infer_instance

/-- Conclusion 1 transports the canonical pair from `setsModelCategory` to itself. -/
lemma sets_isLeftDerived_transport :
    setsLF.IsLeftDerivedFunctor setsAlpha (weakEquivalences Type) :=
  isLeftDerivedFunctor_of_modelStructure_weakEquivalences_eq
    setsModelCategory setsModelCategory rfl (weakEquivalences Type).Q
    (𝟭 Type) (weakEquivalences Type).Q setsLF setsAlpha sets_isLeftDerived

/-- The named comparison furnished by conclusion 2 for the two identical computations. -/
noncomputable abbrev setsComparison : setsLF ≅ setsLF :=
  modelStructureLeftDerivedUnique setsModelCategory setsModelCategory rfl
    (weakEquivalences Type).Q (𝟭 Type) (weakEquivalences Type).Q
    setsLF setsLF setsAlpha setsAlpha sets_isLeftDerived sets_isLeftDerived

/-- The concrete named comparison is compatible with the canonical counit. -/
lemma setsComparison_hom_fac :
    Functor.whiskerLeft (weakEquivalences Type).Q setsComparison.hom ≫ setsAlpha =
      setsAlpha :=
  modelStructureLeftDerivedUnique_hom_fac setsModelCategory setsModelCategory rfl
    (weakEquivalences Type).Q (𝟭 Type) (weakEquivalences Type).Q
    setsLF setsLF setsAlpha setsAlpha sets_isLeftDerived sets_isLeftDerived

/-- The identity comparison equals the named comparison by counit-compatible uniqueness. -/
lemma setsComparison_unique_refl :
    Iso.refl setsLF = setsComparison := by
  apply modelStructureLeftDerivedUnique_unique setsModelCategory setsModelCategory rfl
    (weakEquivalences Type).Q (𝟭 Type) (weakEquivalences Type).Q
    setsLF setsLF setsAlpha setsAlpha sets_isLeftDerived sets_isLeftDerived
  simp

/-- The concrete comparison also satisfies the public existential-unique statement. -/
lemma sets_existsUnique_comparison :
    ∃! e : setsLF ≅ setsLF,
      Functor.whiskerLeft (weakEquivalences Type).Q e.hom ≫ setsAlpha = setsAlpha :=
  existsUnique_modelStructureLeftDerived setsModelCategory setsModelCategory rfl
    (weakEquivalences Type).Q (𝟭 Type) (weakEquivalences Type).Q
    setsLF setsLF setsAlpha setsAlpha sets_isLeftDerived sets_isLeftDerived

/-- Both conclusion-3 counit statements hold at the concrete nonempty set `PUnit`, using the
left branch of the union-of-cofibrant-objects premise. -/
lemma sets_isIso_counits_union :
    IsIso (setsAlpha.app PUnit) ∧ IsIso (setsAlpha.app PUnit) :=
  isIso_counits_of_isCofibrant_either setsModelCategory setsModelCategory rfl
    (weakEquivalences Type) (weakEquivalences Type).Q (𝟭 Type)
    sets_brown sets_brown (weakEquivalences Type).Q setsLF setsLF setsAlpha setsAlpha
    sets_isLeftDerived sets_isLeftDerived PUnit (Or.inl (isCofibrant_sets PUnit))

end HomotopicalAlgebra.ModelStructureIndependenceConsumer
