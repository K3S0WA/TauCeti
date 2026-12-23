/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedColimits

/-!
# Cofibrant colimits as homotopy colimits

Under the Quillen derived-colimit hypotheses, the ordinary colimit cocone of a cofibrant diagram
has the homotopy-colimit universal property. Its some-resolution and every-resolution criteria
are extracted as a downstream consumer of ModelCategories §3.1.4.

No new concrete diagram model structure is introduced here: producing one with a Quillen
colimit-constant adjunction is a separate model-category construction. The consumer is meaningful
for every instance satisfying precisely the roadmap hypotheses, and uses a cofibrant diagram as
its explicit non-vacuity input.
-/

public section

noncomputable section

namespace HomotopicalAlgebra.DerivedColimitsConsumer

open CategoryTheory Category Limits MorphismProperty

universe vJ uJ vC uC vD uD vDJ uDJ

variable {J : Type uJ} [SmallCategory J]
variable {C : Type uC} [Category.{vC} C] [ModelCategory C] [HasColimitsOfShape J C]
variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
variable (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
variable (LJ : (J ⥤ C) ⥤ DJ)
  [LJ.IsLocalization ((weakEquivalences C).functorCategory J)]
variable [M_J : ModelCategory (J ⥤ C)]
variable (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
variable [IsLeftQuillen (colim : (J ⥤ C) ⥤ C)]

omit [IsLeftQuillen (colim : (J ⥤ C) ⥤ C)] M_J [HasColimitsOfShape J C] in
/-- The identity diagram morphism is a levelwise weak equivalence. -/
theorem id_mem_functorCategory_weakEquivalences (F : J ⥤ C) :
    (weakEquivalences C).functorCategory J (𝟙 F) := by
  intro j
  rw [← weakEquivalence_iff]
  infer_instance

include hW in
/-- The ordinary colimit cocone of a cofibrant diagram is a homotopy-colimit cocone. -/
theorem colimitCocone_isHomotopyColimitCocone {F : J ⥤ C} (hF : IsCofibrant F) :
    Localization.IsHomotopyColimitCocone (weakEquivalences C) L LJ (colimit.cocone F) := by
  apply (Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimitResolutionMap
    (M_J := M_J) L LJ hW (𝟙 F) (id_mem_functorCategory_weakEquivalences F) hF
      (colimit.cocone F)).2
  have hm : colimitResolutionMap (𝟙 F) (colimit.cocone F) = 𝟙 (colimit F) := by
    apply colimit.hom_ext
    intro j
    simp [colimitResolutionMap]
  rw [hm]
  infer_instance

include L LJ hW in
/-- Every cofibrant resolution computes the ordinary colimit of a cofibrant diagram, and the
canonical resolution supplies the equivalent existential form. -/
theorem colimitCocone_some_and_every_resolution {F : J ⥤ C} (hF : IsCofibrant F) :
    (∀ (F' : J ⥤ C) (τ : F' ⟶ F), IsCofibrant F' →
      (weakEquivalences C).functorCategory J τ →
        WeakEquivalence (colimitResolutionMap τ (colimit.cocone F))) ∧
    ∃ (F' : J ⥤ C) (τ : F' ⟶ F), IsCofibrant F' ∧
      (weakEquivalences C).functorCategory J τ ∧
        WeakEquivalence (colimitResolutionMap τ (colimit.cocone F)) := by
  have h := colimitCocone_isHomotopyColimitCocone (M_J := M_J) L LJ hW hF
  exact ⟨(Quillen.isHomotopyColimitCocone_iff_forall_weakEquivalence_colimitResolutionMap
      (M_J := M_J) L LJ hW (colimit.cocone F)).1 h,
    (Quillen.isHomotopyColimitCocone_iff_exists_weakEquivalence_colimitResolutionMap
      (M_J := M_J) L LJ hW (colimit.cocone F)).1 h⟩

end HomotopicalAlgebra.DerivedColimitsConsumer
