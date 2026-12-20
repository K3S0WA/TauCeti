module

public import TauCeti.CategoryTheory.Inserter.Accessible

public section

namespace CategoryTheory.Inserter.Accessible.Consumer

open Limits

universe w

variable {K L : Type*} [Category* K] [Category* L] {F G : K ⥤ L} (κ : Cardinal.{w})
  [Fact κ.IsRegular] (Λ : Type*) [LinearOrder Λ] [OrderBot Λ] [SuccOrder Λ]
  [NoMaxOrder Λ] [WellFoundedLT Λ] [IsCardinalAccessibleCategory K κ]
  [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
  [HasColimitsOfShape Λ K] [PreservesColimitsOfShape Λ F] [PreservesColimitsOfShape Λ G]

lemma filtered (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) :
    IsCardinalFiltered
      (CostructuredArrow ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) κ :=
  isCardinalFiltered_costructuredArrow κ Λ hΛ E

lemma final (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) :
    (presentableProjection κ E).Final :=
  final_presentableProjection κ Λ hΛ E

#print axioms filtered
#print axioms final
#print axioms CategoryTheory.Inserter.Accessible.isCardinalFiltered_costructuredArrow
#print axioms CategoryTheory.Inserter.Accessible.final_presentableProjection

end CategoryTheory.Inserter.Accessible.Consumer
