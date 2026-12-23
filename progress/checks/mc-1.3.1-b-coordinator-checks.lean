import TauCeti.AlgebraicTopology.ModelCategory.TwoVariableConsumer

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Functor

namespace HomotopicalAlgebra.TwoVariableConsumer.CoordinatorChecks

noncomputable section

local instance consumerAbelian : Abelian (ModuleCat.{0} ℤ) := ModuleCat.abelian
local instance consumerPreadditive : Preadditive (ModuleCat.{0} ℤ) := Abelian.toPreadditive
local instance consumerCategory : Category ConsumerC := inferInstance
local instance consumerWeakEquivalences : CategoryWithWeakEquivalences ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instCategoryWithWeakEquivalences
local instance consumerCofibrations : CategoryWithCofibrations ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instCategoryWithCofibrations
local instance consumerFibrations : CategoryWithFibrations ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instCategoryWithFibrations
local instance consumerModelCategory : ModelCategory ConsumerC :=
  CochainComplex.Plus.modelCategoryQuillen.instModelCategory
local instance consumerContainsIdentities : (weakEquivalences ConsumerC).ContainsIdentities :=
  inferInstance

local notation "W" => weakEquivalences ConsumerC

/-- Direction B's postcomposed product Derives theorem is publicly usable. -/
theorem derives_postcomp_check :
    ((CofibrantObject.localizerMorphism ConsumerC).prod
      (CofibrantObject.localizerMorphism ConsumerC)).Derives
        (uncurry.obj (firstProjection ⋙
          (whiskeringRight ConsumerC ConsumerC (W).Localization).obj (W).Q)) :=
  CofibrantObject.prod_localizerMorphism_derives_postcomp
    firstProjection W (W).Q brown_firstProjection_right brown_firstProjection_left

/-- The reverse cofibrant-pair implication recovers Direction B's canonical derived pair. -/
theorem criterion_reverse_check : leftDerived.IsLeftDerivedFunctor₂ counit W W :=
  (CofibrantObject.isLeftDerivedFunctor₂_iff_isIso_of_isCofibrant
    firstProjection W (W).Q counit brown_firstProjection_right brown_firstProjection_left).2
      (fun X₁ X₂ _ _ => isIso_counit_app_app X₁ X₂)

end

end HomotopicalAlgebra.TwoVariableConsumer.CoordinatorChecks
