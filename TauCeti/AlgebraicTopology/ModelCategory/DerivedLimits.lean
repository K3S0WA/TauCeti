/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunction
public import TauCeti.AlgebraicTopology.ModelCategory.Localization
public import TauCeti.CategoryTheory.Localization.HomotopyDerivedLimits
public import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy

/-!
# Derived limits and fibrant resolutions

For a diagram model structure whose weak equivalences are levelwise, a Quillen constant-limit
adjunction has a canonical right derived limit adjoint to the localized constant-diagram functor.
The counit of this derived adjunction is compatible with the ordinary constant-limit counit.
Fibrant resolutions compute homotopy-limit cones, both for one specified resolution and in the
equivalent some-resolution and every-resolution forms. The standard fibrant resolution also gives
an explicit isomorphism from the right derived limit to the localized ordinary limit.

This is the dual of `TauCeti/AlgebraicTopology/ModelCategory/DerivedColimits.lean`, using the
same derived-adjunction and resolution arguments in their right-derived forms.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.14,
  Definition 2.3.20 and Example 2.3.21.
* J. Lurie, *Higher topos theory*, text after Proposition A.2.8.7 and Remark A.2.8.8.
-/

public section

noncomputable section

open CategoryTheory MorphismProperty
open CategoryTheory.Functor

namespace HomotopicalAlgebra

open CategoryTheory.Limits CategoryTheory.Localization

namespace Quillen

universe vJ uJ vC uC vD uD vDJ uDJ

variable {J : Type uJ} [SmallCategory J]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [HasLimitsOfShape J C]
  [ModelCategory (J ⥤ C)]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
  (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
  (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization ((weakEquivalences C).functorCategory J)]

local instance isRightQuillenLim [(constLimAdj (J := J) (C := C)).IsQuillen] :
    IsRightQuillen (lim : (J ⥤ C) ⥤ C) :=
  (constLimAdj (J := J) (C := C)).isRightQuillen

local instance isLeftQuillenConst [(constLimAdj (J := J) (C := C)).IsQuillen] :
    IsLeftQuillen (Functor.const J : C ⥤ (J ⥤ C)) :=
  Adjunction.IsQuillen.isLeftQuillen (constLimAdj (J := J) (C := C))

/-- The canonical right derived limit induced by a Quillen constant-limit adjunction. -/
noncomputable def derivedLimit
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen] : DJ ⥤ D := by
  letI := isLocalization_diagram_of_levelwise LJ hW
  exact Quillen.totalRightDerived L LJ (constLimAdj (J := J) (C := C))

/-- The unit of the canonical right derived limit. -/
noncomputable def derivedLimitUnit
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen] :
    lim ⋙ L ⟶ LJ ⋙ derivedLimit L LJ hW := by
  letI := isLocalization_diagram_of_levelwise LJ hW
  exact Quillen.totalRightDerivedUnit L LJ (constLimAdj (J := J) (C := C))

/-- The canonical derived-limit pair is right derived for levelwise weak equivalences. -/
theorem derivedLimit_isRightDerivedFunctor
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen] :
    (derivedLimit L LJ hW).IsRightDerivedFunctor
      (derivedLimitUnit L LJ hW) ((weakEquivalences C).functorCategory J) := by
  rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension]
  let _ := isLocalization_diagram_of_levelwise LJ hW
  have h := Quillen.isRightDerivedFunctor_totalRightDerived L LJ
    (constLimAdj (J := J) (C := C))
  exact h.isLeftKanExtension

local instance homotopyConstLeftDerived :
    (homotopyConst (weakEquivalences C) L LJ).IsLeftDerivedFunctor
      (homotopyConstFac (weakEquivalences C) L LJ).hom (weakEquivalences C) :=
  Functor.isLeftDerivedFunctor_of_inverts (weakEquivalences C) _
    (homotopyConstFac (weakEquivalences C) L LJ)

local instance homotopyConstCompLeftDerived
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen] :
    ((homotopyConst (weakEquivalences C) L LJ) ⋙ derivedLimit L LJ hW).IsLeftDerivedFunctor
      ((Functor.associator L (homotopyConst (weakEquivalences C) L LJ)
        (derivedLimit L LJ hW)).inv ≫
        Functor.whiskerRight (homotopyConstFac (weakEquivalences C) L LJ).hom
          (derivedLimit L LJ hW)) (weakEquivalences C) := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  exact isLeftDerivedFunctor_comp_of_isLeftQuillen (Functor.const J : C ⥤ (J ⥤ C)) L LJ
    (homotopyConst (weakEquivalences C) L LJ) (homotopyConstFac (weakEquivalences C) L LJ).hom
    (derivedLimit L LJ hW)

/-- The derived adjunction between localized constant diagrams and canonical derived limits. -/
noncomputable def derivedLimitAdjunction
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen] :
    homotopyConst (weakEquivalences C) L LJ ⊣ derivedLimit L LJ hW := by
  letI := isLocalization_diagram_of_levelwise LJ hW
  let _ : (derivedLimit L LJ hW).IsRightDerivedFunctor
      (derivedLimitUnit L LJ hW) (weakEquivalences (J ⥤ C)) :=
    Quillen.isRightDerivedFunctor_totalRightDerived L LJ (constLimAdj (J := J) (C := C))
  let _ : ((homotopyConst (weakEquivalences C) L LJ) ⋙
      derivedLimit L LJ hW).IsLeftDerivedFunctor
      ((Functor.associator L (homotopyConst (weakEquivalences C) L LJ)
        (derivedLimit L LJ hW)).inv ≫
        Functor.whiskerRight (homotopyConstFac (weakEquivalences C) L LJ).hom
          (derivedLimit L LJ hW)) (weakEquivalences C) :=
    homotopyConstCompLeftDerived L LJ hW
  let _ : ((derivedLimit L LJ hW) ⋙
      homotopyConst (weakEquivalences C) L LJ).IsRightDerivedFunctor
      (Functor.whiskerRight (derivedLimitUnit L LJ hW)
        (homotopyConst (weakEquivalences C) L LJ) ≫
        (Functor.associator LJ (derivedLimit L LJ hW)
          (homotopyConst (weakEquivalences C) L LJ)).hom) (weakEquivalences (J ⥤ C)) :=
    isRightDerivedFunctor_comp_of_isRightQuillen (lim : (J ⥤ C) ⥤ C) LJ L
      (derivedLimit L LJ hW) (derivedLimitUnit L LJ hW)
      (homotopyConst (weakEquivalences C) L LJ)
  exact (constLimAdj (J := J) (C := C)).derived (weakEquivalences C)
    (weakEquivalences (J ⥤ C)) (homotopyConstFac (weakEquivalences C) L LJ).hom
    (derivedLimitUnit L LJ hW)

/-- The derived-limit counit is compatible with the ordinary constant-limit counit. -/
theorem derivedLimitAdjunction_counit_compatibility
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen] (F : J ⥤ C) :
    (homotopyConst (weakEquivalences C) L LJ).map ((derivedLimitUnit L LJ hW).app F) ≫
        (derivedLimitAdjunction L LJ hW).counit.app (LJ.obj F) =
      (homotopyConstFac (weakEquivalences C) L LJ).hom.app (limit F) ≫
        LJ.map ((constLimAdj (J := J) (C := C)).counit.app F) := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  let _ : (derivedLimit L LJ hW).IsRightDerivedFunctor
      (derivedLimitUnit L LJ hW) (weakEquivalences (J ⥤ C)) :=
    Quillen.isRightDerivedFunctor_totalRightDerived L LJ (constLimAdj (J := J) (C := C))
  let _ : ((homotopyConst (weakEquivalences C) L LJ) ⋙
      derivedLimit L LJ hW).IsLeftDerivedFunctor
      ((Functor.associator L (homotopyConst (weakEquivalences C) L LJ)
        (derivedLimit L LJ hW)).inv ≫
        Functor.whiskerRight (homotopyConstFac (weakEquivalences C) L LJ).hom
          (derivedLimit L LJ hW)) (weakEquivalences C) :=
    homotopyConstCompLeftDerived L LJ hW
  let _ : ((derivedLimit L LJ hW) ⋙
      homotopyConst (weakEquivalences C) L LJ).IsRightDerivedFunctor
      (Functor.whiskerRight (derivedLimitUnit L LJ hW)
        (homotopyConst (weakEquivalences C) L LJ) ≫
        (Functor.associator LJ (derivedLimit L LJ hW)
          (homotopyConst (weakEquivalences C) L LJ)).hom) (weakEquivalences (J ⥤ C)) :=
    isRightDerivedFunctor_comp_of_isRightQuillen (lim : (J ⥤ C) ⥤ C) LJ L
      (derivedLimit L LJ hW) (derivedLimitUnit L LJ hW)
      (homotopyConst (weakEquivalences C) L LJ)
  exact (constLimAdj (J := J) (C := C)).derivedε_fac_app (weakEquivalences (J ⥤ C))
    (homotopyConstFac (weakEquivalences C) L LJ).hom (derivedLimitUnit L LJ hW) F

local instance isIso_derivedLimitUnit_resolution
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen] (F : J ⥤ C) :
    IsIso ((derivedLimitUnit L LJ hW).app (FibrantObject.HoCat.resolutionObj F)) := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  exact (isRightDerivedFunctor_iff_isIso_app_of_isFibrant (lim : (J ⥤ C) ⥤ C)
    LJ L (derivedLimit L LJ hW) (derivedLimitUnit L LJ hW)).1
    (Quillen.isRightDerivedFunctor_totalRightDerived L LJ (constLimAdj (J := J) (C := C)))
    _ inferInstance

/-- The standard fibrant resolution computes the right derived limit as a localized ordinary
limit. -/
noncomputable def derivedLimitResolutionIso
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen] (F : J ⥤ C) :
    (derivedLimit L LJ hW).obj (LJ.obj F) ≅
      L.obj (limit (FibrantObject.HoCat.resolutionObj F)) := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  let _ : IsIso (LJ.map (FibrantObject.HoCat.iResolutionObj F)) :=
    Localization.inverts LJ (weakEquivalences (J ⥤ C)) _
      (mem_weakEquivalences (FibrantObject.HoCat.iResolutionObj F))
  exact (derivedLimit L LJ hW).mapIso
      (asIso (LJ.map (FibrantObject.HoCat.iResolutionObj F))) ≪≫
    (asIso ((derivedLimitUnit L LJ hW).app (FibrantObject.HoCat.resolutionObj F))).symm

/-- The forward standard-resolution comparison is the derived image of the resolution followed by
the inverse derived-limit unit. -/
lemma derivedLimitResolutionIso_hom
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen] (F : J ⥤ C) :
    (derivedLimitResolutionIso L LJ hW F).hom =
      (derivedLimit L LJ hW).map (LJ.map (FibrantObject.HoCat.iResolutionObj F)) ≫
        inv ((derivedLimitUnit L LJ hW).app (FibrantObject.HoCat.resolutionObj F)) := by
  simp only [derivedLimitResolutionIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    Iso.symm_hom, asIso_inv]

/-- Naturality of the derived-limit comparison under postcomposition by a diagram map. -/
lemma derivedLimitComparison_postcompose
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen]
    {F F' : J ⥤ C} (τ : F ⟶ F') (c : Cone F) :
    derivedLimitComparison L LJ (derivedLimitUnit L LJ hW) c ≫
        (derivedLimit L LJ hW).map (LJ.map τ) =
      L.map (limit.lift F c ≫ limMap τ) ≫ (derivedLimitUnit L LJ hW).app F' := by
  simp only [derivedLimitComparison_eq]
  have hnat := (derivedLimitUnit L LJ hW).naturality τ
  simp only [Functor.comp_map] at hnat
  rw [Category.assoc, ← hnat, ← L.map_comp_assoc, limMap_eq]

/-- A cone is a homotopy limit exactly when its induced map to one specified fibrant resolution is
a weak equivalence. -/
theorem isHomotopyLimitCone_iff_weakEquivalence_limit_lift_comp_limMap
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen]
    {F F' : J ⥤ C} (τ : F ⟶ F') (hτ : WeakEquivalence τ) (hF' : IsFibrant F')
    (c : Cone F) :
    IsHomotopyLimitCone (weakEquivalences C) L LJ c ↔
      WeakEquivalence (limit.lift F c ≫ limMap τ) := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  let _ : WeakEquivalence τ := hτ
  let _ : IsIso (LJ.map τ) :=
    Localization.inverts LJ (weakEquivalences (J ⥤ C)) τ (mem_weakEquivalences τ)
  let _ : IsIso ((derivedLimit L LJ hW).map (LJ.map τ)) := inferInstance
  let _ : IsIso ((derivedLimitUnit L LJ hW).app F') :=
    (isRightDerivedFunctor_iff_isIso_app_of_isFibrant (lim : (J ⥤ C) ⥤ C)
      LJ L (derivedLimit L LJ hW) (derivedLimitUnit L LJ hW)).1
      (Quillen.isRightDerivedFunctor_totalRightDerived L LJ (constLimAdj (J := J) (C := C))) F' hF'
  let _ : (derivedLimit L LJ hW).IsRightDerivedFunctor
      (derivedLimitUnit L LJ hW) ((weakEquivalences C).functorCategory J) :=
    derivedLimit_isRightDerivedFunctor L LJ hW
  calc
    IsHomotopyLimitCone (weakEquivalences C) L LJ c ↔
        IsIso (derivedLimitComparison L LJ (derivedLimitUnit L LJ hW) c) :=
      isHomotopyLimitCone_iff_isIso_derivedLimitComparison
        (weakEquivalences C) L LJ (derivedLimitAdjunction L LJ hW)
        (derivedLimitAdjunction_counit_compatibility L LJ hW) c
    _ ↔ IsIso (derivedLimitComparison L LJ (derivedLimitUnit L LJ hW) c ≫
        (derivedLimit L LJ hW).map (LJ.map τ)) := by
      rw [isIso_comp_right_iff]
    _ ↔ IsIso (L.map (limit.lift F c ≫ limMap τ)) := by
      rw [derivedLimitComparison_postcompose, isIso_comp_right_iff]
    _ ↔ WeakEquivalence (limit.lift F c ≫ limMap τ) :=
      (weakEquivalence_iff_isIso_map L _).symm

/-- The standard fibrant resolution computes a weak-equivalence representative of every exhibited
homotopy limit. -/
theorem weakEquivalence_limit_lift_comp_limMap_fibrant_resolution
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (c : Cone F) (h : IsHomotopyLimitCone (weakEquivalences C) L LJ c) :
    WeakEquivalence (limit.lift F c ≫
      limMap (FibrantObject.HoCat.iResolutionObj F)) :=
  (isHomotopyLimitCone_iff_weakEquivalence_limit_lift_comp_limMap L LJ hW
    (FibrantObject.HoCat.iResolutionObj F) inferInstance inferInstance c).1 h

/-- A cone exhibits a homotopy limit exactly when its induced map to every fibrant
weak-equivalence resolution is a weak equivalence. -/
theorem isHomotopyLimitCone_iff_forall_fibrant_resolution
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (c : Cone F) :
    IsHomotopyLimitCone (weakEquivalences C) L LJ c ↔
      ∀ {F' : J ⥤ C} (τ : F ⟶ F'), IsFibrant F' → WeakEquivalence τ →
        WeakEquivalence (limit.lift F c ≫ limMap τ) := by
  constructor
  · intro h F' τ hF' hτ
    exact (isHomotopyLimitCone_iff_weakEquivalence_limit_lift_comp_limMap L LJ hW
      τ hτ hF' c).1 h
  · intro h
    apply (isHomotopyLimitCone_iff_weakEquivalence_limit_lift_comp_limMap L LJ hW
      (FibrantObject.HoCat.iResolutionObj F) inferInstance inferInstance c).2
    exact h _ inferInstance inferInstance

/-- A cone exhibits a homotopy limit exactly when its induced map to some fibrant
weak-equivalence resolution is a weak equivalence. -/
theorem isHomotopyLimitCone_iff_exists_fibrant_resolution
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (c : Cone F) :
    IsHomotopyLimitCone (weakEquivalences C) L LJ c ↔
      ∃ (F' : J ⥤ C) (τ : F ⟶ F'), IsFibrant F' ∧ WeakEquivalence τ ∧
        WeakEquivalence (limit.lift F c ≫ limMap τ) := by
  constructor
  · intro h
    exact ⟨FibrantObject.HoCat.resolutionObj F, FibrantObject.HoCat.iResolutionObj F,
      inferInstance, inferInstance,
      weakEquivalence_limit_lift_comp_limMap_fibrant_resolution L LJ hW c h⟩
  · rintro ⟨F', τ, hF', hτ, hq⟩
    exact (isHomotopyLimitCone_iff_weakEquivalence_limit_lift_comp_limMap L LJ hW
      τ hτ hF' c).2 hq

include L LJ in
/-- The some-resolution and every-resolution criteria for homotopy limits are equivalent. -/
theorem exists_fibrant_resolution_iff_forall_fibrant_resolution
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (c : Cone F) :
    (∃ (F' : J ⥤ C) (τ : F ⟶ F'), IsFibrant F' ∧ WeakEquivalence τ ∧
      WeakEquivalence (limit.lift F c ≫ limMap τ)) ↔
        ∀ {F' : J ⥤ C} (τ : F ⟶ F'), IsFibrant F' → WeakEquivalence τ →
          WeakEquivalence (limit.lift F c ≫ limMap τ) :=
  (isHomotopyLimitCone_iff_exists_fibrant_resolution L LJ hW c).symm.trans
    (isHomotopyLimitCone_iff_forall_fibrant_resolution L LJ hW c)

end Quillen

end HomotopicalAlgebra
