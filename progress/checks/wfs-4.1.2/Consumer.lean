import TauCeti.CategoryTheory.MorphismProperty.LeftLiftedAccessible

open CategoryTheory CategoryTheory.Limits TauCeti

namespace LeftLiftedAccessibleConsumer

open CategoryTheory.MorphismProperty

universe w v₁ v₂ u₁ u₂

variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]
  {L R : MorphismProperty M} (V : K ⥤ M) (h : IsAccessibleWFS.{w} L R)
  [IsLocallyPresentable.{w} K] [V.IsLeftAdjoint]

/-- The general package is available from an ordinary import, without `import all`. -/
theorem general_package :
    IsLocallyPresentable.{w} (StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)) ∧
    (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).IsLeftAdjoint ∧
    (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).IsIsofibration ∧
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).obj =
        (L.inverseImage V).objectPropertyArrow :=
  clovL_leftLifted_package V h

omit [IsLocallyPresentable.{w} K] [V.IsLeftAdjoint] in
/-- The separate general strict-image API is also available. -/
theorem general_image :
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).obj =
        (L.inverseImage V).objectPropertyArrow :=
  image_clovL_leftLifted_π₁ V h

/-- The concrete package can be consumed directly. -/
theorem concrete_package :
    IsLocallyPresentable.{0} (StrictCategoricalPullback (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovL.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)) :=
  clovL_leftLifted_type_zero_package.1

/-- The concrete exact-membership theorem applies to every arrow in `Type 0`. -/
theorem concrete_mem_image_iff (f : Arrow (Type 0)) :
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovL.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)).obj f ↔
      IsIso f.hom :=
  clovL_leftLifted_type_zero_mem_image_iff f

/-- The concrete identity witness is definitional and computable. -/
theorem concrete_id_mem_image :
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovL.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)).obj
      (CategoryTheory.Arrow.mk (𝟙 Bool)) :=
  clovL_leftLifted_type_zero_id_mem_image

#print axioms general_package
#print axioms general_image
#print axioms concrete_package
#print axioms concrete_mem_image_iff
#print axioms concrete_id_mem_image
#print axioms CategoryTheory.MorphismProperty.clovL_leftLifted_type_zero_package

end LeftLiftedAccessibleConsumer
