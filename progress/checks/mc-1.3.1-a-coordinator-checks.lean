import TauCeti.AlgebraicTopology.ModelCategory.TwoVariableConsumer

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.TwoVariableConsumer.CoordinatorChecks

noncomputable section

/-- Use the same concrete structures as the consumer; its original instances are module-local. -/
local instance consumerAbelian : Abelian (ModuleCat.{0} ℤ) := ModuleCat.abelian
local instance consumerPreadditive : Preadditive (ModuleCat.{0} ℤ) := Abelian.toPreadditive
local instance consumerCategory : Category ConsumerC := inferInstance
local instance consumerWeakEquivalences : CategoryWithWeakEquivalences ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instCategoryWithWeakEquivalences
local instance consumerCofibrations : CategoryWithCofibrations ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instCategoryWithCofibrations
local instance consumerFibrations : CategoryWithFibrations ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instCategoryWithFibrations
local instance consumerModelCategory : ModelCategory ConsumerC := canonicalModelCategory
local instance consumerContainsIdentities : (weakEquivalences ConsumerC).ContainsIdentities :=
  inferInstance
local instance consumerHasLeftDerived :
    Functor.HasLeftDerivedFunctor₂ localizedProjection (weakEquivalences ConsumerC)
      (weakEquivalences ConsumerC) := hasLeftDerived_projection

local notation "W" => weakEquivalences ConsumerC

/-- The postcomposed-bifunctor form of the product Derives result is publicly usable. -/
theorem derives_postcompose_check :
    ((CofibrantObject.localizerMorphism ConsumerC).prod
      (CofibrantObject.localizerMorphism ConsumerC)).Derives
        (Functor.uncurry.obj (projectionBifunctor ⋙
          (Functor.whiskeringRight ConsumerC ConsumerC (W).Localization).obj (W).Q)) :=
  CofibrantObject.prod_localizerMorphism_derives_uncurry_postcompose
    projectionBifunctor W (W).Q brown_fixed_first brown_fixed_second

/-- The reverse direction of the cofibrant-pair criterion recovers the canonical derived pair. -/
theorem criterion_reverse_check :
    Functor.IsLeftDerivedFunctor₂ (F := localizedProjection)
      (L₁ := (W).Q) (L₂ := (W).Q) leftDerived counit W W :=
  leftDerived_criterion.2 (fun X₁ X₂ _ _ => counit_isIso X₁ X₂)

end

end HomotopicalAlgebra.TwoVariableConsumer.CoordinatorChecks
