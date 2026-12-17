import TauCeti.CategoryTheory.Inserter.Algebra

open CategoryTheory

namespace RecoveredInserterOutline

universe v u

variable {C : Type u} [Category.{v} C]

open Endofunctor

/-- Historical outline showing the missing naturality step. This example deliberately has a hole. -/
def algebraUnitOutline (T : C ⥤ C) :
    𝟭 (Algebra T) ≅ Algebra.toInserter T ⋙ Algebra.ofInserter T :=
  NatIso.ofComponents (fun A ↦ Iso.refl A) (fun {X Y} f ↦ by
    apply Algebra.Hom.ext
    simp only [Algebra.comp_f]
    sorry)

end RecoveredInserterOutline
