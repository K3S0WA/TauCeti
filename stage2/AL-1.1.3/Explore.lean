import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory Limits Opposite

#check @IsColimit.uniqueUpToIso
#check @IsColimit.ofIsoColimit
#check @Cocone.ext
#check @Cocone.forget
#check @CategoryTheory.Pi.isoApp
#check @CategoryTheory.pi.coconeOfCoconeEvalIsColimit
#check @CategoryTheory.IsCardinalPresentable.exists_hom_of_isColimit
#check @CategoryTheory.IsCardinalPresentable.exists_eq_of_isColimit'
#check @CategoryTheory.IsCardinalFiltered.max
#check @CategoryTheory.IsCardinalFiltered.toMax
#check @ObjectProperty.HasCardinalFilteredGenerator.exists_small_generator
#check @HasCardinalFilteredGenerator.exists_small_generator
#check @essentiallySmall_of_small_of_locallySmall
#check @Set.Finite.exists_notMem
#check @Set.Infinite.exists_notMem_finite
#check @Set.finite_coe_iff

namespace CategoryTheory.pi

universe w v u t
variable {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]
variable {J : Type w} [SmallCategory J] {F : J ⥤ ∀ i, C i}

noncomputable def testEvalIsColimit [∀ i, HasColimit (F ⋙ Pi.eval C i)]
    (c : Cocone F) (hc : IsColimit c) (i : I) : IsColimit (coconeCompEval c i) := by
  let d := coconeOfCoconeCompEval (fun i => colimit.cocone (F ⋙ Pi.eval C i))
  let hd : IsColimit d := coconeOfCoconeEvalIsColimit (fun i => colimit.isColimit _)
  let e : c ≅ d := hc.uniqueUpToIso hd
  apply (colimit.isColimit (F ⋙ Pi.eval C i)).ofIsoColimit
  exact Cocone.ext (Pi.isoApp ((Cocone.forget F).mapIso e.symm) i)
    (fun j => congr($(e.inv.w j) i))

end CategoryTheory.pi
