import TauCeti.CategoryTheory.Presentable.AccessibleLimits

open CategoryTheory

universe w v v' u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Ordinary-import consumer: no cardinal, regularity, or value-presentability argument. -/
@[instance_reducible]
noncomputable def reflective_consumer {A : Type w} [SmallCategory A] (F : A ⥤ C)
    [IsAccessibleCategory.{w} C] [Limits.HasLimitsOfSize.{w, w} C] [F.IsDense] :
    Reflective (Presheaf.restrictedShrinkYoneda.{w} F) :=
  Presheaf.reflectiveRestrictedShrinkYonedaOfHasLimits F

end CategoryTheory

#check @CategoryTheory.Functor.isCardinalAccessible_restrictedShrinkYoneda
#check @CategoryTheory.Presheaf.reflectiveRestrictedShrinkYonedaOfHasLimits
#check @CategoryTheory.IsAccessibleCategory.hasColimitsOfSize
#check @CategoryTheory.IsAccessibleCategory.hasLimitsOfSize
#check @CategoryTheory.hasLimitsOfSize_iff_hasColimitsOfSize
#check @CategoryTheory.reflective_consumer

#print axioms CategoryTheory.Functor.isCardinalAccessible_restrictedShrinkYoneda
#print axioms CategoryTheory.Presheaf.reflectiveRestrictedShrinkYonedaOfHasLimits
#print axioms CategoryTheory.IsAccessibleCategory.hasColimitsOfSize
#print axioms CategoryTheory.IsAccessibleCategory.hasLimitsOfSize
#print axioms CategoryTheory.hasLimitsOfSize_iff_hasColimitsOfSize
#print axioms CategoryTheory.reflective_consumer
