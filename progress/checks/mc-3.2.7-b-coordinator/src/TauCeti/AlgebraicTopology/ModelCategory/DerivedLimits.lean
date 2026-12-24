/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedColimits
public import TauCeti.CategoryTheory.Localization.HomotopyDerivedLimits
public import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy

/-!
# Derived limits and fibrant resolutions

For a diagram model structure whose weak equivalences are levelwise, a Quillen
constant-limit adjunction has a canonical right derived limit adjoint to the localized
constant-diagram functor. Fibrant resolutions compute homotopy-limit cones, in specified,
some-resolution and every-resolution forms. Ordinary limit cones on fibrant diagrams are
homotopy limits.
-/

public section

noncomputable section

open CategoryTheory MorphismProperty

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
  (constLimAdj (J := J) (C := C)).isLeftQuillen

/-- The limit of a fibrant diagram is fibrant for a Quillen constant-limit adjunction. -/
lemma isFibrant_limit [(constLimAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (hF : IsFibrant F) : IsFibrant (limit F) := by
  let _ : PreservesLimitsOfShape (Discrete PEmpty.{1}) (lim : (J ⥤ C) ⥤ C) :=
    (constLimAdj (J := J) (C := C)).rightAdjoint_preservesLimits.preservesLimitsOfShape
  rw [isFibrant_iff] at hF
  let _ : Fibration (terminal.from F) := hF
  -- The object of the limit functor is definitionally the chosen limit.
  change IsFibrant ((lim : (J ⥤ C) ⥤ C).obj F)
  rw [isFibrant_iff_of_isTerminal ((lim : (J ⥤ C) ⥤ C).map (terminal.from F))
    (terminalIsTerminal.isTerminalObj (lim : (J ⥤ C) ⥤ C) (⊤_ (J ⥤ C)))]
  infer_instance

/-- The canonical right derived limit induced by a Quillen constant-limit adjunction. -/
@[expose] noncomputable def derivedLimit
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen] : DJ ⥤ D := by
  letI := isLocalization_diagram_of_levelwise LJ hW
  exact Quillen.totalRightDerived L LJ (constLimAdj (J := J) (C := C))

/-- The unit of the canonical right derived limit. -/
@[expose] noncomputable def derivedLimitUnit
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
@[expose] noncomputable def derivedLimitAdjunction
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen] :
    homotopyConst (weakEquivalences C) L LJ ⊣ derivedLimit L LJ hW := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  let _ : (derivedLimit L LJ hW).IsRightDerivedFunctor
      (derivedLimitUnit L LJ hW) (weakEquivalences (J ⥤ C)) :=
    Quillen.isRightDerivedFunctor_totalRightDerived L LJ (constLimAdj (J := J) (C := C))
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

/-- Naturality of the derived-limit comparison under postcomposition by a diagram map. -/
lemma derivedLimitComparison_postcompose
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen]
    {F F' : J ⥤ C} (τ : F ⟶ F') (c : Cone F) :
    derivedLimitComparison L LJ (derivedLimitUnit L LJ hW)
        ((Cone.postcompose τ).obj c) =
      derivedLimitComparison L LJ (derivedLimitUnit L LJ hW) c ≫
        (derivedLimit L LJ hW).map (LJ.map τ) := by
  simp only [derivedLimitComparison_eq, ← limit.lift_map, L.map_comp, limMap_eq,
    Category.assoc]
  have hnat := (derivedLimitUnit L LJ hW).naturality τ
  simp only [Functor.comp_map] at hnat
  rw [hnat]

/-- A cone is a homotopy limit exactly when its induced map to one specified fibrant resolution
is a weak equivalence. -/
theorem isHomotopyLimitCone_iff_weakEquivalence_limit_lift_postcompose
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen]
    {F F' : J ⥤ C} (τ : F ⟶ F') (hτ : WeakEquivalence τ) (hF' : IsFibrant F')
    (c : Cone F) :
    IsHomotopyLimitCone (weakEquivalences C) L LJ c ↔
      WeakEquivalence (limit.lift F' ((Cone.postcompose τ).obj c)) := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  let _ : WeakEquivalence τ := hτ
  let _ : IsIso (LJ.map τ) :=
    Localization.inverts LJ (weakEquivalences (J ⥤ C)) τ (mem_weakEquivalences τ)
  let _ : IsIso ((derivedLimit L LJ hW).map (LJ.map τ)) := inferInstance
  let _ : IsIso ((derivedLimitUnit L LJ hW).app F') :=
    (isRightDerivedFunctor_iff_isIso_app_of_isFibrant (lim : (J ⥤ C) ⥤ C)
      LJ L (derivedLimit L LJ hW) (derivedLimitUnit L LJ hW)).1
      (Quillen.isRightDerivedFunctor_totalRightDerived L LJ
        (constLimAdj (J := J) (C := C))) F' hF'
  let _ : (derivedLimit L LJ hW).IsRightDerivedFunctor
      (derivedLimitUnit L LJ hW) ((weakEquivalences C).functorCategory J) :=
    derivedLimit_isRightDerivedFunctor L LJ hW
  calc
    IsHomotopyLimitCone (weakEquivalences C) L LJ c ↔
        IsIso (derivedLimitComparison L LJ (derivedLimitUnit L LJ hW) c) :=
      isHomotopyLimitCone_iff_isIso_derivedLimitComparison
        (weakEquivalences C) L LJ (derivedLimitAdjunction L LJ hW)
        (derivedLimitAdjunction_counit_compatibility L LJ hW) c
    _ ↔ IsIso (derivedLimitComparison L LJ (derivedLimitUnit L LJ hW)
        ((Cone.postcompose τ).obj c)) := by
      rw [derivedLimitComparison_postcompose L LJ hW τ c, isIso_comp_right_iff]
    _ ↔ IsIso (L.map (limit.lift F' ((Cone.postcompose τ).obj c))) := by
      rw [derivedLimitComparison_eq, isIso_comp_right_iff]
    _ ↔ WeakEquivalence (limit.lift F' ((Cone.postcompose τ).obj c)) :=
      (weakEquivalence_iff_isIso_map L _).symm

/-- The standard fibrant resolution computes a weak-equivalence representative of every exhibited
homotopy limit. -/
theorem weakEquivalence_limit_lift_fibrant_resolution
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (c : Cone F) (h : IsHomotopyLimitCone (weakEquivalences C) L LJ c) :
    WeakEquivalence (limit.lift (FibrantObject.HoCat.resolutionObj F)
      ((Cone.postcompose (FibrantObject.HoCat.iResolutionObj F)).obj c)) :=
  (isHomotopyLimitCone_iff_weakEquivalence_limit_lift_postcompose L LJ hW
    (FibrantObject.HoCat.iResolutionObj F) inferInstance inferInstance c).1 h

/-- A cone exhibits a homotopy limit exactly when its induced map to every fibrant
weak-equivalence resolution is a weak equivalence. -/
theorem isHomotopyLimitCone_iff_forall_fibrant_resolution
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (c : Cone F) :
    IsHomotopyLimitCone (weakEquivalences C) L LJ c ↔
      ∀ {F' : J ⥤ C} (τ : F ⟶ F'), IsFibrant F' → WeakEquivalence τ →
        WeakEquivalence (limit.lift F' ((Cone.postcompose τ).obj c)) := by
  constructor
  · intro h F' τ hF' hτ
    exact (isHomotopyLimitCone_iff_weakEquivalence_limit_lift_postcompose L LJ hW
      τ hτ hF' c).1 h
  · intro h
    apply (isHomotopyLimitCone_iff_weakEquivalence_limit_lift_postcompose L LJ hW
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
        WeakEquivalence (limit.lift F' ((Cone.postcompose τ).obj c)) := by
  constructor
  · intro h
    exact ⟨FibrantObject.HoCat.resolutionObj F, FibrantObject.HoCat.iResolutionObj F,
      inferInstance, inferInstance, weakEquivalence_limit_lift_fibrant_resolution L LJ hW c h⟩
  · rintro ⟨F', τ, hF', hτ, hq⟩
    exact (isHomotopyLimitCone_iff_weakEquivalence_limit_lift_postcompose L LJ hW
      τ hτ hF' c).2 hq

/-- An ordinary limit cone on a fibrant diagram is a homotopy limit. -/
theorem isHomotopyLimitCone_of_isLimit
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (hF : IsFibrant F) (c : Cone F) (hc : IsLimit c) :
    IsHomotopyLimitCone (weakEquivalences C) L LJ c := by
  apply (isHomotopyLimitCone_iff_weakEquivalence_limit_lift_postcompose
    L LJ hW (𝟙 F) inferInstance hF c).2
  have hq : limit.lift F ((Cone.postcompose (𝟙 F)).obj c) =
      (limit.isoLimitCone ⟨c, hc⟩).inv := by
    apply limit.hom_ext
    intro j
    simp
  rw [hq, weakEquivalence_iff]
  exact (weakEquivalences C).of_isIso _

end Quillen

end HomotopicalAlgebra
