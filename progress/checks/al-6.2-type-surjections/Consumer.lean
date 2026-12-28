import TauCeti.CategoryTheory.Presentable.TypeSurjections

open CategoryTheory

universe w

namespace TypeSurjectionsConsumer

open CategoryTheory.ObjectProperty

theorem exact_predicate (f : Arrow (Type w)) :
    typeSurjections f ↔ Function.Surjective f.hom :=
  typeSurjections_iff f

theorem exact_split_epi_equivalence (f : Arrow (Type w)) :
    typeSurjections f ↔ IsSplitEpi f.hom :=
  typeSurjections_iff_isSplitEpi f

theorem replete : typeSurjections.{w}.IsClosedUnderIsomorphisms :=
  inferInstance

theorem accessible : IsAccessibleCategory.{w} typeSurjections.{w}.FullSubcategory :=
  inferInstance

theorem accessibly_embedded :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      typeSurjections.{w}.IsClosedUnderCardinalFilteredColimits κ :=
  exists_isClosedUnderCardinalFilteredColimits_typeSurjections

theorem positive : typeSurjections.{0} boolToPUnit :=
  boolToPUnit_mem_typeSurjections

theorem negative : ¬ typeSurjections.{0} pUnitToBool :=
  pUnitToBool_not_mem_typeSurjections

#print axioms CategoryTheory.Types.emptyToPUnit
#print axioms CategoryTheory.ObjectProperty.typeSurjections
#print axioms CategoryTheory.ObjectProperty.typeSurjections_iff
#print axioms CategoryTheory.ObjectProperty.typeSurjections_iff_isSplitEpi
#print axioms CategoryTheory.ObjectProperty.typeSurjections_eq_splitEpimorphisms_objectPropertyArrow
#print axioms CategoryTheory.ObjectProperty.single_emptyToPUnit_rlp_iff_surjective
#print axioms
  CategoryTheory.ObjectProperty.typeSurjections_eq_single_emptyToPUnit_rlp_objectPropertyArrow
#print axioms CategoryTheory.ObjectProperty.typeSurjections_iff_single_emptyToPUnit_rlp
#print axioms CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_typeSurjections
#print axioms CategoryTheory.ObjectProperty.isClosedUnderCardinalFilteredColimits_typeSurjections
#print axioms CategoryTheory.ObjectProperty.isAccessibleCategory_typeSurjections
#print axioms
  CategoryTheory.ObjectProperty.exists_isClosedUnderCardinalFilteredColimits_typeSurjections
#print axioms CategoryTheory.ObjectProperty.boolToPUnit
#print axioms CategoryTheory.ObjectProperty.boolToPUnit_mem_typeSurjections
#print axioms CategoryTheory.ObjectProperty.pUnitToBool
#print axioms CategoryTheory.ObjectProperty.pUnitToBool_not_mem_typeSurjections

end TypeSurjectionsConsumer
