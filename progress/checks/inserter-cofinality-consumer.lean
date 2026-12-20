module

public import TauCeti.CategoryTheory.Inserter.Cofinality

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
  isCardinalFiltered_Δ κ Λ hΛ E

lemma final (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) :
    (canonicalProjection κ E).Final :=
  final_canonicalProjection κ Λ hΛ E


end CategoryTheory.Inserter.Accessible.Consumer
