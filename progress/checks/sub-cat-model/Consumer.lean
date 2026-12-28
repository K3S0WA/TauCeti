module

public import TauCeti.AlgebraicTopology.ModelCategory.Cat

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace CatModelConsumer

open CategoryTheory.Cat.CanonicalModel

universe v v₁ v₂ u₁ u₂

/-- Strict surjectivity of an isofibration needs only essential surjectivity. -/
theorem strict_surj_of_essSurj {C : Type u₁} {D : Type u₂} [Category.{v₁} C]
    [Category.{v₂} D] (p : C ⥤ D) [p.EssSurj] [p.IsIsofibration] :
    Function.Surjective p.obj :=
  Functor.IsIsofibration.obj_surjective p

/-- The cylinder API instantiates at the large category of sets in the usual universe. -/
theorem large_cylinder_obj_surjective :
    Function.Surjective (cylinderProjection (𝟭 (Type 0))).obj :=
  cylinderProjection_obj_surjective _

/-- The path inclusion API also instantiates at the large category of sets. -/
theorem large_path_inclusion_injective :
    Function.Injective (pathInclusion (𝟭 (Type 0))).obj :=
  pathInclusion_obj_injective _

/-- The path projection is an isofibration in the same instantiation. -/
theorem large_pathProjection_isIsofibration :
    (pathProjection (𝟭 (Type 0))).IsIsofibration := inferInstance

/-- Injectivity on objects is literally the inverse image along `Cat.objects`. -/
theorem injectiveOnObjects_inverseImage {C D : Cat.{0, 0}} (f : C ⟶ D) :
    injectiveOnObjects f ↔
      (MorphismProperty.injective (Type 0)).inverseImage Cat.objects f := by
  rw [mem_injectiveOnObjects_iff]
  rfl

/-- Retract stability follows through the inverse-image API. -/
theorem injectiveOnObjects_retracts : injectiveOnObjects.{0}.IsStableUnderRetracts :=
  inferInstance

/-- The canonical model has exactly the intended weak equivalences. -/
theorem model_weakEquivalences :
    @weakEquivalences _ _ (modelCategory.{0}).categoryWithWeakEquivalences = equivalences :=
  weakEquivalences_modelCategory

/-- The canonical model has exactly the intended cofibrations. -/
theorem model_cofibrations :
    @cofibrations _ _ (modelCategory.{0}).categoryWithCofibrations = injectiveOnObjects :=
  cofibrations_modelCategory

/-- The canonical model has exactly the intended fibrations. -/
theorem model_fibrations :
    @fibrations _ _ (modelCategory.{0}).categoryWithFibrations = isofibrations :=
  fibrations_modelCategory

/-- Every small category is both cofibrant and fibrant in the canonical model. -/
theorem every_object_bifibrant (C : Cat.{0, 0}) : IsCofibrant C ∧ IsFibrant C :=
  ⟨isCofibrant C, isFibrant C⟩

#print axioms strict_surj_of_essSurj
#print axioms large_cylinder_obj_surjective
#print axioms large_path_inclusion_injective
#print axioms large_pathProjection_isIsofibration
#print axioms injectiveOnObjects_inverseImage
#print axioms injectiveOnObjects_retracts
#print axioms model_weakEquivalences
#print axioms model_cofibrations
#print axioms model_fibrations
#print axioms every_object_bifibrant
#print axioms CategoryTheory.Cat.CanonicalModel.modelCategory
#print axioms CategoryTheory.Cat.CanonicalModel.trivialCofibrations_modelCategory
#print axioms CategoryTheory.Cat.CanonicalModel.trivialFibrations_modelCategory
#print axioms CategoryTheory.Cat.CanonicalModel.cylinderFactorization
#print axioms CategoryTheory.Cat.CanonicalModel.pathFactorization
#print axioms CategoryTheory.Cat.CanonicalModel.isCofibrant
#print axioms CategoryTheory.Cat.CanonicalModel.isFibrant
#print axioms CategoryTheory.Functor.IsIsofibration.obj_surjective
#print axioms CategoryTheory.Functor.isIsofibration_and_isEquivalence_iff
#print axioms CategoryTheory.Functor.faithful_of_retract
#print axioms CategoryTheory.Functor.full_of_retract
#print axioms CategoryTheory.Functor.essSurj_of_retract
#print axioms CategoryTheory.Functor.IsIsofibration.of_retract
#print axioms CategoryTheory.MorphismProperty.injective_isStableUnderRetracts

end CatModelConsumer
