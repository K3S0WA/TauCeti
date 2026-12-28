module

public import TauCeti.CategoryTheory.MorphismProperty.RightLiftedAccessible

public section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace RightLiftedAccessibleConsumer

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} {M : Type u₂} [Category.{v₁} C] [Category.{v₂} M]
  {L R : CategoryTheory.MorphismProperty M} (U : C ⥤ M)
  (h : CategoryTheory.MorphismProperty.IsAccessibleWFS.{w} L R)
  [IsLocallyPresentable.{w} C] [U.IsRightAdjoint]

open CategoryTheory.MorphismProperty

/-- The general package is available through an ordinary public import. -/
theorem general_package :
    IsLocallyPresentable.{w} (StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) ∧
    (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).IsRightAdjoint ∧
    (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).IsIsofibration ∧
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).obj =
        (R.inverseImage U).objectPropertyArrow :=
  clovR_rightLifted_package U h

/-- The concrete identity-adjunction package is available through the same import. -/
theorem type_zero_package :
    IsLocallyPresentable.{0} (StrictCategoricalPullback (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovR.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)) ∧
    (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovR.forget
        (isAccessibleWFS_isomorphisms_top
          (C := Type 0)).functorialFactorizationData)).IsRightAdjoint ∧
    (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovR.forget
        (isAccessibleWFS_isomorphisms_top
          (C := Type 0)).functorialFactorizationData)).IsIsofibration ∧
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovR.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)).obj =
      ((⊤ : MorphismProperty (Type 0)).inverseImage (𝟭 (Type 0))).objectPropertyArrow :=
  clovR_rightLifted_type_zero_package

/-- The exact `True` membership equivalence is consumable without exposing private proofs. -/
theorem type_zero_mem_image (f : Arrow (Type 0)) :
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovR.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)).obj f ↔
      True :=
  clovR_rightLifted_type_zero_mem_image_iff f

/-- The concrete `Bool` arrow witness is consumable without exposing private proofs. -/
theorem bool_witness :
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovR.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)).obj
      (CategoryTheory.Arrow.mk (𝟙 Bool)) :=
  clovR_rightLifted_type_zero_id_mem_image

end RightLiftedAccessibleConsumer

#print axioms CategoryTheory.MorphismProperty.image_clovR_rightLifted_π₁
#print axioms CategoryTheory.MorphismProperty.isLocallyPresentable_clovR_rightLifted
#print axioms CategoryTheory.MorphismProperty.isRightAdjoint_clovR_rightLifted_π₁
#print axioms CategoryTheory.MorphismProperty.isIsofibration_clovR_rightLifted_π₁
#print axioms CategoryTheory.MorphismProperty.clovR_rightLifted_package
#print axioms CategoryTheory.MorphismProperty.clovR_rightLifted_type_zero_package
#print axioms CategoryTheory.MorphismProperty.clovR_rightLifted_type_zero_mem_image_iff
#print axioms CategoryTheory.MorphismProperty.clovR_rightLifted_type_zero_id_mem_image
#print axioms RightLiftedAccessibleConsumer.general_package
#print axioms RightLiftedAccessibleConsumer.type_zero_package
#print axioms RightLiftedAccessibleConsumer.type_zero_mem_image
#print axioms RightLiftedAccessibleConsumer.bool_witness
