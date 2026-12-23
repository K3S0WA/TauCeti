/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunction
public import TauCeti.AlgebraicTopology.ModelCategory.Localization
public import TauCeti.CategoryTheory.Localization.HomotopyDerivedColimits
public import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# Derived colimits and cofibrant resolutions

For a diagram model structure whose weak equivalences are levelwise, a Quillen
colimit-constant adjunction has a left derived colimit adjoint to the localized constant-diagram
functor. The premise is stated as `IsLeftQuillen colim`;
`Adjunction.isQuillen_iff_isLeftQuillen` identifies it with the Quillen property of
`colimConstAdj`. Cofibrant resolutions compute homotopy-colimit cocones, for one such resolution
or for all of them equivalently.
-/

public section

noncomputable section

namespace HomotopicalAlgebra

open CategoryTheory Category Limits MorphismProperty

universe vJ uJ vC uC vD uD vDJ uDJ

variable {J : Type uJ} [SmallCategory J]
variable {C : Type uC} [Category.{vC} C] [ModelCategory C] [HasColimitsOfShape J C]
variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
variable (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
variable (LJ : (J ⥤ C) ⥤ DJ)
  [LJ.IsLocalization ((weakEquivalences C).functorCategory J)]

/-- The map on colimits induced by a diagram morphism and a cocone over its target. -/
@[expose] def colimitResolutionMap {F F' : J ⥤ C} (τ : F' ⟶ F) (c : Cocone F) :
    colimit F' ⟶ c.pt :=
  colimit.desc F' ((Cocone.precompose τ).obj c)

omit [ModelCategory C] in
/-- The defining equation for the map induced by a diagram morphism and a cocone. -/
lemma colimitResolutionMap_eq {F F' : J ⥤ C} (τ : F' ⟶ F) (c : Cocone F) :
    colimitResolutionMap τ c = colimit.desc F' ((Cocone.precompose τ).obj c) :=
  rfl

omit [ModelCategory C] in
/-- The induced map factors through the colimit map and the map defined by the cocone. -/
lemma colimitResolutionMap_eq_comp {F F' : J ⥤ C} (τ : F' ⟶ F) (c : Cocone F) :
    colimitResolutionMap τ c = colim.map τ ≫ colimit.desc F c := by
  rw [colimitResolutionMap_eq]
  simpa only [colimMap_eq] using (colimit.map_desc c τ).symm

namespace Quillen

variable [M_J : ModelCategory (J ⥤ C)]
variable (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)

omit [HasColimitsOfShape J C] in
include hW in
/-- Transport the levelwise localization to the weak equivalences of the diagram model structure. -/
theorem diagramWeakEquivalenceLocalization : LJ.IsLocalization (weakEquivalences (J ⥤ C)) := by
  rw [hW]
  infer_instance

variable [IsLeftQuillen (colim : (J ⥤ C) ⥤ C)]

include hW in
/-- The canonical total left derived colimit functor. -/
noncomputable abbrev derivedColimit : DJ ⥤ D := by
  let _ := diagramWeakEquivalenceLocalization (M_J := M_J) LJ hW
  exact totalLeftDerived LJ L (colim : (J ⥤ C) ⥤ C)

/-- The counit of the canonical total left derived colimit functor. -/
noncomputable abbrev derivedColimitCounit :
    LJ ⋙ derivedColimit (M_J := M_J) L LJ hW ⟶ (colim : (J ⥤ C) ⥤ C) ⋙ L := by
  let _ := diagramWeakEquivalenceLocalization (M_J := M_J) LJ hW
  exact totalLeftDerivedCounit LJ L (colim : (J ⥤ C) ⥤ C)

/-- The canonical left derived colimit pair, specialized to the levelwise localization. -/
theorem derivedColimit_isLeftDerivedFunctor :
    (derivedColimit (M_J := M_J) L LJ hW).IsLeftDerivedFunctor
      (derivedColimitCounit (M_J := M_J) L LJ hW) ((weakEquivalences C).functorCategory J) := by
  let _ := diagramWeakEquivalenceLocalization (M_J := M_J) LJ hW
  change (totalLeftDerived LJ L (colim : (J ⥤ C) ⥤ C)).IsLeftDerivedFunctor _ _
  let _ := isLeftDerivedFunctor_totalLeftDerived LJ L (colim : (J ⥤ C) ⥤ C)
  exact ⟨Functor.IsLeftDerivedFunctor.isRightKanExtension _ _ (weakEquivalences (J ⥤ C))⟩

omit M_J [HasColimitsOfShape J C] in
/-- The localized constant-diagram functor is right derived since `const ⋙ LJ` inverts every
weak equivalence. -/
instance homotopyConst_isRightDerivedFunctor :
    (Localization.homotopyConst (weakEquivalences C) L LJ).IsRightDerivedFunctor
      (Localization.homotopyConstFac (weakEquivalences C) L LJ).inv (weakEquivalences C) :=
  Functor.isRightDerivedFunctor_of_inverts (weakEquivalences C) _
    (Localization.homotopyConstFac (weakEquivalences C) L LJ)

/-- Absolute postcomposition for the left derived colimit pair. -/
theorem derivedColimitConst_isLeftDerivedFunctor :
    ((derivedColimit (M_J := M_J) L LJ hW) ⋙
      Localization.homotopyConst (weakEquivalences C) L LJ).IsLeftDerivedFunctor
        ((Functor.associator LJ _ _).inv ≫
          Functor.whiskerRight (derivedColimitCounit (M_J := M_J) L LJ hW) _)
        ((weakEquivalences C).functorCategory J) := by
  let _ := diagramWeakEquivalenceLocalization (M_J := M_J) LJ hW
  let _ := derivedColimit_isLeftDerivedFunctor (M_J := M_J) L LJ hW
  let _ : (derivedColimit (M_J := M_J) L LJ hW).IsLeftDerivedFunctor
      (derivedColimitCounit (M_J := M_J) L LJ hW) (weakEquivalences (J ⥤ C)) :=
    ⟨Functor.IsLeftDerivedFunctor.isRightKanExtension _ _
      ((weakEquivalences C).functorCategory J)⟩
  have h := isLeftDerivedFunctor_comp_of_isLeftQuillen (colim : (J ⥤ C) ⥤ C) LJ L
    (derivedColimit (M_J := M_J) L LJ hW) (derivedColimitCounit (M_J := M_J) L LJ hW)
    (Localization.homotopyConst (weakEquivalences C) L LJ)
  let _ : ((derivedColimit (M_J := M_J) L LJ hW) ⋙
      Localization.homotopyConst (weakEquivalences C) L LJ).IsLeftDerivedFunctor _ _ := h
  exact ⟨Functor.IsLeftDerivedFunctor.isRightKanExtension _ _ (weakEquivalences (J ⥤ C))⟩

/-- Absolute postcomposition for the right derived localized constant-diagram pair. -/
theorem constDerivedColimit_isRightDerivedFunctor :
    ((Localization.homotopyConst (weakEquivalences C) L LJ) ⋙
      derivedColimit (M_J := M_J) L LJ hW).IsRightDerivedFunctor
        (Functor.whiskerRight (Localization.homotopyConstFac (weakEquivalences C) L LJ).inv _ ≫
          (Functor.associator L _ _).hom) (weakEquivalences C) := by
  let _ := diagramWeakEquivalenceLocalization (M_J := M_J) LJ hW
  let _ : IsRightQuillen (Functor.const J : C ⥤ (J ⥤ C)) :=
    ((colimConstAdj (J := J) (C := C)).isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let _ := homotopyConst_isRightDerivedFunctor L LJ
  exact isRightDerivedFunctor_comp_of_isRightQuillen (Functor.const J : C ⥤ (J ⥤ C)) L LJ _ _ _

/-- **ModelCategories §3.1.4, derived-adjunction hypothesis.** The actual derived adjunction
between the canonical left derived colimit functor and the localized constant-diagram functor. -/
noncomputable def derivedColimitAdjunction :
    derivedColimit (M_J := M_J) L LJ hW ⊣ Localization.homotopyConst (weakEquivalences C) L LJ := by
  let _ := derivedColimit_isLeftDerivedFunctor (M_J := M_J) L LJ hW
  let _ := homotopyConst_isRightDerivedFunctor L LJ
  let _ := derivedColimitConst_isLeftDerivedFunctor (M_J := M_J) L LJ hW
  let _ := constDerivedColimit_isRightDerivedFunctor (M_J := M_J) L LJ hW
  exact (colimConstAdj (J := J) (C := C)).derived ((weakEquivalences C).functorCategory J)
    (weakEquivalences C) (derivedColimitCounit (M_J := M_J) L LJ hW)
    (Localization.homotopyConstFac (weakEquivalences C) L LJ).inv

/-- The derived-colimit unit is compatible with the ordinary colimit-constant unit. -/
theorem derivedColimitAdjunction_unit_compatibility (F : J ⥤ C) :
    (derivedColimitAdjunction (M_J := M_J) L LJ hW).unit.app (LJ.obj F) ≫
        (Localization.homotopyConst (weakEquivalences C) L LJ).map
          ((derivedColimitCounit (M_J := M_J) L LJ hW).app F) =
      LJ.map ((colimConstAdj (J := J) (C := C)).unit.app F) ≫
        (Localization.homotopyConstFac (weakEquivalences C) L LJ).inv.app (colimit F) := by
  let _ := derivedColimit_isLeftDerivedFunctor (M_J := M_J) L LJ hW
  let _ := homotopyConst_isRightDerivedFunctor L LJ
  let _ := derivedColimitConst_isLeftDerivedFunctor (M_J := M_J) L LJ hW
  let _ := constDerivedColimit_isRightDerivedFunctor (M_J := M_J) L LJ hW
  exact (colimConstAdj (J := J) (C := C)).derivedη_fac_app ((weakEquivalences C).functorCategory J)
    (derivedColimitCounit (M_J := M_J) L LJ hW)
    (Localization.homotopyConstFac (weakEquivalences C) L LJ).inv F

/-- At a cofibrant resolution, invertibility of the §3.1.3 comparison is equivalent to the induced
colimit map becoming invertible after localization. -/
theorem isIso_derivedColimitComparison_resolution_iff {F F' : J ⥤ C} (τ : F' ⟶ F)
    (hF' : IsCofibrant F') (c : Cocone F) :
    IsIso (Localization.derivedColimitComparison L LJ (derivedColimitCounit (M_J := M_J) L LJ hW)
      ((Cocone.precompose τ).obj c)) ↔ IsIso (L.map (colimitResolutionMap τ c)) := by
  let _ : IsCofibrant F' := hF'
  let _ := diagramWeakEquivalenceLocalization (M_J := M_J) LJ hW
  let _ := derivedColimit_isLeftDerivedFunctor (M_J := M_J) L LJ hW
  let _ : (derivedColimit (M_J := M_J) L LJ hW).IsLeftDerivedFunctor
      (derivedColimitCounit (M_J := M_J) L LJ hW) (weakEquivalences (J ⥤ C)) :=
    ⟨Functor.IsLeftDerivedFunctor.isRightKanExtension _ _
      ((weakEquivalences C).functorCategory J)⟩
  have hα : IsIso ((derivedColimitCounit (M_J := M_J) L LJ hW).app F') :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant (colim : (J ⥤ C) ⥤ C) LJ L _ _).1
      inferInstance F' hF'
  let _ : IsIso ((derivedColimitCounit (M_J := M_J) L LJ hW).app F') := hα
  rw [Localization.derivedColimitComparison_eq, colimitResolutionMap_eq]
  constructor
  · intro h
    let _ := h
    exact IsIso.of_isIso_comp_left ((derivedColimitCounit (M_J := M_J) L LJ hW).app F')
      (L.map (colimit.desc F' ((Cocone.precompose τ).obj c)))
  · intro h
    let _ := h
    exact inferInstanceAs (IsIso ((derivedColimitCounit (M_J := M_J) L LJ hW).app F' ≫
      L.map (colimit.desc F' ((Cocone.precompose τ).obj c))))

include hW in
/-- **ModelCategories §3.1.4, fixed-resolution criterion.** A cocone is a homotopy colimit exactly
when its induced map from one specified cofibrant resolution is a weak equivalence. -/
theorem isHomotopyColimitCocone_iff_weakEquivalence_colimitResolutionMap
    {F F' : J ⥤ C} (τ : F' ⟶ F) (hτ : (weakEquivalences C).functorCategory J τ)
    (hF' : IsCofibrant F') (c : Cocone F) :
    Localization.IsHomotopyColimitCocone (weakEquivalences C) L LJ c ↔
      WeakEquivalence (colimitResolutionMap τ c) := by
  let _ := derivedColimit_isLeftDerivedFunctor (M_J := M_J) L LJ hW
  rw [← Localization.isHomotopyColimitCocone_precompose_iff (weakEquivalences C) L LJ τ hτ c]
  rw [Localization.isHomotopyColimitCocone_iff_isIso_derivedColimitComparison
    (weakEquivalences C) L LJ (derivedColimitAdjunction (M_J := M_J) L LJ hW)
    (derivedColimitAdjunction_unit_compatibility (M_J := M_J) L LJ hW)]
  rw [isIso_derivedColimitComparison_resolution_iff (M_J := M_J) L LJ hW τ hF' c]
  exact (weakEquivalence_iff_isIso_map L (colimitResolutionMap τ c)).symm


omit [IsLeftQuillen (colim : (J ⥤ C) ⥤ C)] [HasColimitsOfShape J C] in
include hW in
/-- The canonical cofibrant resolution is a levelwise weak equivalence of diagrams. -/
theorem pResolutionObj_mem_functorCategory_weakEquivalences (F : J ⥤ C) :
    (weakEquivalences C).functorCategory J (CofibrantObject.HoCat.pResolutionObj F) := by
  rw [← hW, ← weakEquivalence_iff]
  infer_instance

include hW in
/-- **ModelCategories §3.1.4, every-resolution form.** -/
theorem isHomotopyColimitCocone_iff_forall_weakEquivalence_colimitResolutionMap
    {F : J ⥤ C} (c : Cocone F) :
    Localization.IsHomotopyColimitCocone (weakEquivalences C) L LJ c ↔
      ∀ (F' : J ⥤ C) (τ : F' ⟶ F), IsCofibrant F' →
        (weakEquivalences C).functorCategory J τ →
          WeakEquivalence (colimitResolutionMap τ c) := by
  constructor
  · intro h F' τ hF' hτ
    exact (isHomotopyColimitCocone_iff_weakEquivalence_colimitResolutionMap
      (M_J := M_J) L LJ hW τ hτ hF' c).1 h
  · intro h
    let τ := CofibrantObject.HoCat.pResolutionObj F
    have hτ : (weakEquivalences C).functorCategory J τ :=
      pResolutionObj_mem_functorCategory_weakEquivalences (M_J := M_J) hW F
    exact (isHomotopyColimitCocone_iff_weakEquivalence_colimitResolutionMap
      (M_J := M_J) L LJ hW τ hτ inferInstance c).2 (h _ τ inferInstance hτ)

include hW in
/-- **ModelCategories §3.1.4, some-resolution form.** -/
theorem isHomotopyColimitCocone_iff_exists_weakEquivalence_colimitResolutionMap
    {F : J ⥤ C} (c : Cocone F) :
    Localization.IsHomotopyColimitCocone (weakEquivalences C) L LJ c ↔
      ∃ (F' : J ⥤ C) (τ : F' ⟶ F), IsCofibrant F' ∧
        (weakEquivalences C).functorCategory J τ ∧
          WeakEquivalence (colimitResolutionMap τ c) := by
  constructor
  · intro h
    let τ := CofibrantObject.HoCat.pResolutionObj F
    have hτ : (weakEquivalences C).functorCategory J τ :=
      pResolutionObj_mem_functorCategory_weakEquivalences (M_J := M_J) hW F
    refine ⟨_, τ, inferInstance, hτ, ?_⟩
    exact (isHomotopyColimitCocone_iff_weakEquivalence_colimitResolutionMap
      (M_J := M_J) L LJ hW τ hτ inferInstance c).1 h
  · rintro ⟨F', τ, hF', hτ, hw⟩
    exact (isHomotopyColimitCocone_iff_weakEquivalence_colimitResolutionMap
      (M_J := M_J) L LJ hW τ hτ hF' c).2 hw

include L LJ hW in
/-- The some-resolution and every-resolution criteria are equivalent. -/
theorem exists_weakEquivalence_colimitResolutionMap_iff_forall {F : J ⥤ C} (c : Cocone F) :
    (∃ (F' : J ⥤ C) (τ : F' ⟶ F), IsCofibrant F' ∧
      (weakEquivalences C).functorCategory J τ ∧
        WeakEquivalence (colimitResolutionMap τ c)) ↔
      ∀ (F' : J ⥤ C) (τ : F' ⟶ F), IsCofibrant F' →
        (weakEquivalences C).functorCategory J τ →
          WeakEquivalence (colimitResolutionMap τ c) :=
  (isHomotopyColimitCocone_iff_exists_weakEquivalence_colimitResolutionMap
    (M_J := M_J) L LJ hW c).symm.trans
      (isHomotopyColimitCocone_iff_forall_weakEquivalence_colimitResolutionMap
        (M_J := M_J) L LJ hW c)

end Quillen

end HomotopicalAlgebra
