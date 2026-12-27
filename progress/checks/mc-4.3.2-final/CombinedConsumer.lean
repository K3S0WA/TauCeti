import TauCeti.AlgebraicTopology.ModelCategory.Cat
import TauCeti.AlgebraicTopology.ModelCategory.Cat.Generators

open CategoryTheory Category Limits MorphismProperty HomotopicalAlgebra

namespace CategoryTheory.Cat.Generating

/-- The three cofibration generators and the fibration generator are the prescribed functors. -/
theorem four_generators_integration :
    CofibrationGenerator.map .empty = emptyToPoint ∧
      CofibrationGenerator.map .pair = twoPointToArrow ∧
      CofibrationGenerator.map .parallel = parallelPairToArrow ∧
      fibrationGenerators pointToWalkingIso :=
  ⟨rfl, rfl, rfl, pointToWalkingIso_mem_fibrationGenerators⟩

/-- The empty-to-point lifting characterization is available through ordinary imports. -/
theorem empty_lifting_integration {X Y : Cat.{0, 0}} (p : X ⟶ Y) :
    HasLiftingProperty emptyToPoint p ↔ Function.Surjective p.toFunctor.obj :=
  hasLiftingProperty_emptyToPoint_iff p

/-- The discrete-pair lifting characterization is available through ordinary imports. -/
theorem pair_lifting_integration {X Y : Cat.{0, 0}} (p : X ⟶ Y) :
    HasLiftingProperty twoPointToArrow p ↔ p.toFunctor.Full :=
  hasLiftingProperty_twoPointToArrow_iff p

/-- The parallel-pair lifting characterization is available through ordinary imports. -/
theorem parallel_lifting_integration {X Y : Cat.{0, 0}} (p : X ⟶ Y) :
    HasLiftingProperty parallelPairToArrow p ↔ p.toFunctor.Faithful :=
  hasLiftingProperty_parallelPairToArrow_iff p

/-- The walking-isomorphism lifting characterization is available through ordinary imports. -/
theorem iso_lifting_integration {X Y : Cat.{0, 0}} (p : X ⟶ Y) :
    HasLiftingProperty pointToWalkingIso p ↔ p.toFunctor.IsIsofibration :=
  hasLiftingProperty_pointToWalkingIso_iff p

/-- The three-generator right-lifting class is the elementary trivial-fibration class. -/
theorem trivial_fibration_lifting_integration {X Y : Cat.{0, 0}} (p : X ⟶ Y) :
    cofibrationGenerators.rlp p ↔ p.toFunctor.IsIsofibration ∧ p.toFunctor.IsEquivalence :=
  rlp_cofibrationGenerators_iff_isIsofibration_and_isEquivalence p

/-- The one-generator right-lifting class is exactly the isofibrations. -/
theorem fibration_lifting_integration {X Y : Cat.{0, 0}} (p : X ⟶ Y) :
    fibrationGenerators.rlp p ↔ p.toFunctor.IsIsofibration :=
  rlp_fibrationGenerators_iff p

/-- Every cofibration generator has a finitely presentable source. -/
theorem finite_sources_integration (i : CofibrationGenerator) :
    IsFinitelyPresentable.{0} (CofibrationGenerator.source.{0} i) :=
  CofibrationGenerator.finitelyPresentable_source i

/-- All six categories occurring as sources or targets of the generators are finitely
presentable. -/
theorem finite_generator_categories_integration :
    IsFinitelyPresentable.{0} (emptyCat.{0}) ∧ IsFinitelyPresentable.{0} (pointCat.{0}) ∧
      IsFinitelyPresentable.{0} (twoPointDiscreteCat.{0}) ∧
      IsFinitelyPresentable.{0} (arrowCat.{0}) ∧
      IsFinitelyPresentable.{0} (parallelPairCat.{0}) ∧
      IsFinitelyPresentable.{0} (walkingIsoCat.{0}) :=
  ⟨isFinitelyPresentable_emptyCat.{0}, isFinitelyPresentable_pointCat.{0},
    isFinitelyPresentable_twoPointDiscreteCat.{0}, isFinitelyPresentable_arrowCat.{0},
    isFinitelyPresentable_parallelPairCat.{0}, isFinitelyPresentable_walkingIsoCat.{0}⟩

/-- Both families are small and admit the small object argument. -/
theorem smallness_integration :
    (MorphismProperty.IsSmall.{0} cofibrationGenerators.{0} ∧
      MorphismProperty.HasSmallObjectArgument.{0} cofibrationGenerators.{0}) ∧
      (MorphismProperty.IsSmall.{0} fibrationGenerators.{0} ∧
        MorphismProperty.HasSmallObjectArgument.{0} fibrationGenerators.{0}) :=
  ⟨⟨isSmall_cofibrationGenerators.{0}, hasSmallObjectArgument_cofibrationGenerators.{0}⟩,
    ⟨isSmall_fibrationGenerators.{0}, hasSmallObjectArgument_fibrationGenerators.{0}⟩⟩

/-- Every conditional generator-side interface conclusion follows from the two class equalities. -/
theorem model_interface_integration (M : ModelCategory Cat.{0, 0})
    (htf : trivialFibrations Cat.{0, 0} = isofibrationEquivalences)
    (hf : fibrations Cat.{0, 0} = isofibrations) :
    cofibrations Cat.{0, 0} = cofibrationGenerators.rlp.llp ∧
      trivialCofibrations Cat.{0, 0} = fibrationGenerators.rlp.llp ∧
      IsCofibrantlyGenerated.{0} Cat.{0, 0} cofibrationGenerators fibrationGenerators ∧
      IsCombinatorialModel.{0} Cat.{0, 0} cofibrationGenerators fibrationGenerators := by
  let _ := M
  let hI := isCofibrantlyGenerated_of_class_eq htf hf
  let hC := isCombinatorialModel_of_class_eq htf hf
  exact ⟨cofibrations_eq_of_trivialFibrations_eq htf,
    trivialCofibrations_eq_of_fibrations_eq hf, hI, hC⟩

open scoped CategoryTheory.Cat.CanonicalModel

/-- The canonical structure has all five prescribed classes, every object is bifibrant, and the
structure is left and right proper. -/
theorem canonical_direct_interface :
    weakEquivalences Cat.{0, 0} = CanonicalModel.equivalences ∧
      cofibrations Cat.{0, 0} = CanonicalModel.injectiveOnObjects ∧
      fibrations Cat.{0, 0} = CanonicalModel.isofibrations ∧
      trivialCofibrations Cat.{0, 0} =
        CanonicalModel.injectiveOnObjects ⊓ CanonicalModel.equivalences ∧
      trivialFibrations Cat.{0, 0} =
        CanonicalModel.isofibrations ⊓ CanonicalModel.equivalences ∧
      (∀ C : Cat.{0, 0}, IsCofibrant C ∧ IsFibrant C) ∧
      IsLeftProper Cat.{0, 0} ∧ IsRightProper Cat.{0, 0} := by
  refine ⟨CanonicalModel.weakEquivalences_modelCategory,
    CanonicalModel.cofibrations_modelCategory, CanonicalModel.fibrations_modelCategory,
    CanonicalModel.trivialCofibrations_modelCategory,
    CanonicalModel.trivialFibrations_modelCategory, ?_,
    CanonicalModel.isLeftProper, CanonicalModel.isRightProper⟩
  intro C
  exact ⟨CanonicalModel.isCofibrant C, CanonicalModel.isFibrant C⟩

/-- The canonical structure is cofibrantly generated and combinatorial with the four generators,
and its two cofibration classes have the required lifting descriptions. -/
theorem canonical_generator_interface :
    IsCofibrantlyGenerated.{0} Cat.{0, 0} cofibrationGenerators fibrationGenerators ∧
      IsCombinatorialModel.{0} Cat.{0, 0} cofibrationGenerators fibrationGenerators ∧
      cofibrations Cat.{0, 0} = cofibrationGenerators.rlp.llp ∧
      trivialCofibrations Cat.{0, 0} = fibrationGenerators.rlp.llp := by
  have htf : trivialFibrations Cat.{0, 0} = isofibrationEquivalences := by
    rw [CanonicalModel.trivialFibrations_modelCategory]
    ext X Y p
    exact (mem_isofibrationEquivalences_iff p).symm
  have hf : fibrations Cat.{0, 0} = isofibrations := by
    rw [CanonicalModel.fibrations_modelCategory]
    ext X Y p
    exact (CanonicalModel.mem_isofibrations_iff p).trans (mem_isofibrations_iff p).symm
  let hI := isCofibrantlyGenerated_of_class_eq htf hf
  let hC := isCombinatorialModel_of_class_eq htf hf
  exact ⟨hI, hC, hI.cofibrations_eq, hI.trivialCofibrations_eq⟩

#print axioms canonical_direct_interface
#print axioms four_generators_integration
#print axioms empty_lifting_integration
#print axioms pair_lifting_integration
#print axioms parallel_lifting_integration
#print axioms iso_lifting_integration
#print axioms trivial_fibration_lifting_integration
#print axioms fibration_lifting_integration
#print axioms finite_sources_integration
#print axioms finite_generator_categories_integration
#print axioms smallness_integration
#print axioms model_interface_integration
#print axioms canonical_generator_interface

end CategoryTheory.Cat.Generating
