import TauCeti.AlgebraicTopology.ModelCategory.QuillenFibrant

open CategoryTheory MorphismProperty
open HomotopicalAlgebra

universe v v' u u'

namespace StatementCheck

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- The exact roadmap statement is supplied by Direction B's public theorem. -/
theorem exact_target (adj : F ⊣ G) : adj.IsQuillen ↔
    cofibrations C ≤ (cofibrations D).inverseImage F ∧
      ∀ ⦃X Y : D⦄ (p : X ⟶ Y), IsFibrant X → IsFibrant Y →
        Fibration p → Fibration (G.map p) :=
  adj.isQuillen_iff_cofibrations_le_and_map_fibration_of_isFibrant

end StatementCheck
