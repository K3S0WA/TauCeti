/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Brown
public import TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunction
public import TauCeti.AlgebraicTopology.ModelCategory.Localization
public import TauCeti.CategoryTheory.Localization.HomotopyDerivedColimits
public import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy

import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Derived colimits and cofibrant resolutions

For a diagram model structure whose weak equivalences are levelwise, a Quillen
colimit-constant adjunction has a canonical left derived colimit adjoint to the localized
constant-diagram functor. The unit of this derived adjunction is compatible with the ordinary
colimit-constant unit. Cofibrant resolutions compute homotopy-colimit cocones, both for one
specified resolution and in the equivalent some-resolution and every-resolution forms.

This is ModelCategories §3.1.4. The comparison with a fixed resolution is obtained from the
naturality square for the derived-colimit counit, §3.1.3, and saturation of weak equivalences.
The some-resolution implication uses the standard cofibrant resolution from Mathlib. The same
resolution gives a named isomorphism from the left derived colimit to the localized ordinary
colimit, with an explicit forward comparison formula.

This is also ModelCategories §3.1.5: a left Quillen functor preserving the initial object and
colimits of the indexing shape preserves homotopy-colimit cocones, under the stated diagram and
point cofibrancy hypotheses. The proof maps a cofibrant resolution and applies Brown's lemma both
levelwise and to its induced colimit comparison.

The terminal-object criterion and preservation by restriction along a right adjoint are
ModelCategories §6.2.5. Both use the same replacement criterion. In the restriction result,
finality of a right adjoint identifies the ordinary-colimit comparisons, while the displayed
left-Quillen hypothesis preserves cofibrant replacements.
-/

public section

noncomputable section

open CategoryTheory MorphismProperty
open CategoryTheory.Functor

namespace HomotopicalAlgebra

open CategoryTheory.Limits CategoryTheory.Localization

namespace Quillen

universe vJ uJ vC uC vD uD vDJ uDJ vE uE vH uH vHJ uHJ
universe vJ' uJ' vDJ' uDJ'

variable {J : Type uJ} [SmallCategory J]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [HasColimitsOfShape J C]
  [ModelCategory (J ⥤ C)]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
  (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
  (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization ((weakEquivalences C).functorCategory J)]

local instance isLeftQuillenColim [(colimConstAdj (J := J) (C := C)).IsQuillen] :
    IsLeftQuillen (colim : (J ⥤ C) ⥤ C) :=
  Adjunction.IsQuillen.isLeftQuillen (colimConstAdj (J := J) (C := C))

local instance isRightQuillenConst [(colimConstAdj (J := J) (C := C)).IsQuillen] :
    IsRightQuillen (Functor.const J : C ⥤ (J ⥤ C)) :=
  (colimConstAdj (J := J) (C := C)).isRightQuillen

/-- The colimit of a cofibrant diagram is cofibrant for a Quillen colimit-constant adjunction. -/
lemma isCofibrant_colimit [(colimConstAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (hF : IsCofibrant F) : IsCofibrant (colimit F) := by
  let _ : PreservesColimitsOfShape (Discrete PEmpty.{1}) (colim : (J ⥤ C) ⥤ C) :=
    (colimConstAdj (J := J) (C := C)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  rw [isCofibrant_iff] at hF
  let _ : Cofibration (initial.to F) := hF
  -- The object of the colimit functor is definitionally the chosen colimit.
  change IsCofibrant ((colim : (J ⥤ C) ⥤ C).obj F)
  rw [isCofibrant_iff_of_isInitial ((colim : (J ⥤ C) ⥤ C).map (initial.to F))
    (initialIsInitial.isInitialObj (colim : (J ⥤ C) ⥤ C) (⊥_ (J ⥤ C)))]
  infer_instance

/-- The canonical left derived colimit induced by a Quillen colimit-constant adjunction. -/
@[expose] noncomputable def derivedColimit
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen] : DJ ⥤ D := by
  letI := isLocalization_diagram_of_levelwise LJ hW
  exact Quillen.totalLeftDerived LJ L (colim : (J ⥤ C) ⥤ C)

/-- The counit of the canonical left derived colimit. -/
@[expose] noncomputable def derivedColimitCounit
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen] :
    LJ ⋙ derivedColimit L LJ hW ⟶ colim ⋙ L := by
  letI := isLocalization_diagram_of_levelwise LJ hW
  exact Quillen.totalLeftDerivedCounit LJ L (colim : (J ⥤ C) ⥤ C)

/-- The canonical derived-colimit pair is left derived for levelwise weak equivalences. -/
theorem derivedColimit_isLeftDerivedFunctor
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen] :
    (derivedColimit L LJ hW).IsLeftDerivedFunctor
      (derivedColimitCounit L LJ hW) ((weakEquivalences C).functorCategory J) := by
  rw [Functor.isLeftDerivedFunctor_iff_isRightKanExtension]
  let _ := isLocalization_diagram_of_levelwise LJ hW
  have h := Quillen.isLeftDerivedFunctor_totalLeftDerived LJ L (colim : (J ⥤ C) ⥤ C)
  exact h.isRightKanExtension

local instance homotopyConstRightDerived :
    (homotopyConst (weakEquivalences C) L LJ).IsRightDerivedFunctor
      (homotopyConstFac (weakEquivalences C) L LJ).inv (weakEquivalences C) :=
  Functor.isRightDerivedFunctor_of_inverts (weakEquivalences C) _
    (homotopyConstFac (weakEquivalences C) L LJ)

local instance homotopyConstCompRightDerived
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen] :
    ((homotopyConst (weakEquivalences C) L LJ) ⋙ derivedColimit L LJ hW).IsRightDerivedFunctor
      (Functor.whiskerRight (homotopyConstFac (weakEquivalences C) L LJ).inv
        (derivedColimit L LJ hW) ≫
        (Functor.associator L (homotopyConst (weakEquivalences C) L LJ)
          (derivedColimit L LJ hW)).hom) (weakEquivalences C) := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  exact isRightDerivedFunctor_comp_of_isRightQuillen (Functor.const J : C ⥤ (J ⥤ C)) L LJ
    (homotopyConst (weakEquivalences C) L LJ) (homotopyConstFac (weakEquivalences C) L LJ).inv
    (derivedColimit L LJ hW)

/-- The derived adjunction between canonical derived colimits and localized constant diagrams. -/
@[expose] noncomputable def derivedColimitAdjunction
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen] :
    derivedColimit L LJ hW ⊣ homotopyConst (weakEquivalences C) L LJ := by
  letI := isLocalization_diagram_of_levelwise LJ hW
  let _ : (derivedColimit L LJ hW).IsLeftDerivedFunctor
      (derivedColimitCounit L LJ hW) (weakEquivalences (J ⥤ C)) :=
    Quillen.isLeftDerivedFunctor_totalLeftDerived LJ L (colim : (J ⥤ C) ⥤ C)
  let _ : ((derivedColimit L LJ hW) ⋙
      homotopyConst (weakEquivalences C) L LJ).IsLeftDerivedFunctor
      ((Functor.associator LJ (derivedColimit L LJ hW)
        (homotopyConst (weakEquivalences C) L LJ)).inv ≫
        Functor.whiskerRight (derivedColimitCounit L LJ hW)
          (homotopyConst (weakEquivalences C) L LJ)) (weakEquivalences (J ⥤ C)) :=
    isLeftDerivedFunctor_comp_of_isLeftQuillen (colim : (J ⥤ C) ⥤ C) LJ L
      (derivedColimit L LJ hW) (derivedColimitCounit L LJ hW)
      (homotopyConst (weakEquivalences C) L LJ)
  exact (colimConstAdj (J := J) (C := C)).derived (weakEquivalences (J ⥤ C))
    (weakEquivalences C) (derivedColimitCounit L LJ hW)
    (homotopyConstFac (weakEquivalences C) L LJ).inv

/-- The derived-colimit unit is compatible with the ordinary colimit-constant unit. -/
theorem derivedColimitAdjunction_unit_compatibility
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen] (F : J ⥤ C) :
    (derivedColimitAdjunction L LJ hW).unit.app (LJ.obj F) ≫
        (homotopyConst (weakEquivalences C) L LJ).map ((derivedColimitCounit L LJ hW).app F) =
      LJ.map ((colimConstAdj (J := J) (C := C)).unit.app F) ≫
        (homotopyConstFac (weakEquivalences C) L LJ).inv.app (colimit F) := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  let _ : (derivedColimit L LJ hW).IsLeftDerivedFunctor
      (derivedColimitCounit L LJ hW) (weakEquivalences (J ⥤ C)) :=
    Quillen.isLeftDerivedFunctor_totalLeftDerived LJ L (colim : (J ⥤ C) ⥤ C)
  let _ : ((derivedColimit L LJ hW) ⋙
      homotopyConst (weakEquivalences C) L LJ).IsLeftDerivedFunctor
      ((Functor.associator LJ (derivedColimit L LJ hW)
        (homotopyConst (weakEquivalences C) L LJ)).inv ≫
        Functor.whiskerRight (derivedColimitCounit L LJ hW)
          (homotopyConst (weakEquivalences C) L LJ)) (weakEquivalences (J ⥤ C)) :=
    isLeftDerivedFunctor_comp_of_isLeftQuillen (colim : (J ⥤ C) ⥤ C) LJ L
      (derivedColimit L LJ hW) (derivedColimitCounit L LJ hW)
      (homotopyConst (weakEquivalences C) L LJ)
  exact (colimConstAdj (J := J) (C := C)).derivedη_fac_app (weakEquivalences (J ⥤ C))
    (derivedColimitCounit L LJ hW) (homotopyConstFac (weakEquivalences C) L LJ).inv F

local instance isIso_derivedColimitCounit_resolution
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen] (F : J ⥤ C) :
    IsIso ((derivedColimitCounit L LJ hW).app (CofibrantObject.HoCat.resolutionObj F)) := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  exact (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant (colim : (J ⥤ C) ⥤ C)
    LJ L (derivedColimit L LJ hW) (derivedColimitCounit L LJ hW)).1
    (Quillen.isLeftDerivedFunctor_totalLeftDerived LJ L (colim : (J ⥤ C) ⥤ C)) _ inferInstance

/-- The standard cofibrant resolution computes the left derived colimit as a localized ordinary
colimit. -/
noncomputable def derivedColimitResolutionIso
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen] (F : J ⥤ C) :
    (derivedColimit L LJ hW).obj (LJ.obj F) ≅
      L.obj (colimit (CofibrantObject.HoCat.resolutionObj F)) :=
  (derivedColimit L LJ hW).mapIso
      (Localization.isoOfHom LJ ((weakEquivalences C).functorCategory J)
        (CofibrantObject.HoCat.pResolutionObj F) (fun j => by
          have hp := mem_weakEquivalences (CofibrantObject.HoCat.pResolutionObj F)
          rw [hW] at hp
          exact hp j)).symm ≪≫
    asIso ((derivedColimitCounit L LJ hW).app (CofibrantObject.HoCat.resolutionObj F))

/-- The forward standard-resolution comparison is the inverse derived image of the resolution
followed by the derived-colimit counit. -/
lemma derivedColimitResolutionIso_hom
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen] (F : J ⥤ C) :
    (derivedColimitResolutionIso L LJ hW F).hom =
      (derivedColimit L LJ hW).map ((Localization.isoOfHom LJ
        ((weakEquivalences C).functorCategory J) (CofibrantObject.HoCat.pResolutionObj F)
        (fun j => by
          have hp := mem_weakEquivalences (CofibrantObject.HoCat.pResolutionObj F)
          rw [hW] at hp
          exact hp j)).inv) ≫
        (derivedColimitCounit L LJ hW).app (CofibrantObject.HoCat.resolutionObj F) := by
  simp only [derivedColimitResolutionIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    asIso_hom]

/-- Naturality of the derived-colimit comparison under precomposition by a diagram map. -/
lemma derivedColimitComparison_precompose
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    {F F' : J ⥤ C} (τ : F' ⟶ F) (c : Cocone F) :
    (derivedColimit L LJ hW).map (LJ.map τ) ≫
        derivedColimitComparison L LJ (derivedColimitCounit L LJ hW) c =
      derivedColimitComparison L LJ (derivedColimitCounit L LJ hW)
        ((Cocone.precompose τ).obj c) := by
  simp only [derivedColimitComparison_eq]
  have hnat := (derivedColimitCounit L LJ hW).naturality τ
  simp only [Functor.comp_map] at hnat
  rw [← Category.assoc, hnat, Category.assoc, ← L.map_comp, colim_map, colimit.map_desc]

/-- A cocone is a homotopy colimit exactly when its induced map from one specified cofibrant
resolution is a weak equivalence. -/
theorem isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    {F F' : J ⥤ C} (τ : F' ⟶ F) (hτ : WeakEquivalence τ) (hF' : IsCofibrant F')
    (c : Cocone F) :
    IsHomotopyColimitCocone (weakEquivalences C) L LJ c ↔
      WeakEquivalence (colimit.desc F' ((Cocone.precompose τ).obj c)) := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  let _ : WeakEquivalence τ := hτ
  let _ : IsIso (LJ.map τ) :=
    Localization.inverts LJ (weakEquivalences (J ⥤ C)) τ (mem_weakEquivalences τ)
  let _ : IsIso ((derivedColimit L LJ hW).map (LJ.map τ)) := inferInstance
  let _ : IsIso ((derivedColimitCounit L LJ hW).app F') :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant (colim : (J ⥤ C) ⥤ C)
      LJ L (derivedColimit L LJ hW) (derivedColimitCounit L LJ hW)).1
      (Quillen.isLeftDerivedFunctor_totalLeftDerived LJ L (colim : (J ⥤ C) ⥤ C)) F' hF'
  let _ : (derivedColimit L LJ hW).IsLeftDerivedFunctor
      (derivedColimitCounit L LJ hW) ((weakEquivalences C).functorCategory J) :=
    derivedColimit_isLeftDerivedFunctor L LJ hW
  calc
    IsHomotopyColimitCocone (weakEquivalences C) L LJ c ↔
        IsIso (derivedColimitComparison L LJ (derivedColimitCounit L LJ hW) c) :=
      isHomotopyColimitCocone_iff_isIso_derivedColimitComparison
        (weakEquivalences C) L LJ (derivedColimitAdjunction L LJ hW)
        (derivedColimitAdjunction_unit_compatibility L LJ hW) c
    _ ↔ IsIso (derivedColimitComparison L LJ (derivedColimitCounit L LJ hW)
        ((Cocone.precompose τ).obj c)) := by
      rw [← derivedColimitComparison_precompose L LJ hW τ c, isIso_comp_left_iff]
    _ ↔ IsIso (L.map (colimit.desc F' ((Cocone.precompose τ).obj c))) := by
      rw [derivedColimitComparison_eq, isIso_comp_left_iff]
    _ ↔ WeakEquivalence (colimit.desc F' ((Cocone.precompose τ).obj c)) :=
      (weakEquivalence_iff_isIso_map L _).symm

/-- The standard cofibrant resolution computes a weak-equivalence representative of every
exhibited homotopy colimit. -/
theorem weakEquivalence_colimit_desc_cofibrant_resolution
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (c : Cocone F) (h : IsHomotopyColimitCocone (weakEquivalences C) L LJ c) :
    WeakEquivalence (colimit.desc (CofibrantObject.HoCat.resolutionObj F)
      ((Cocone.precompose (CofibrantObject.HoCat.pResolutionObj F)).obj c)) :=
  (isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose L LJ hW
    (CofibrantObject.HoCat.pResolutionObj F) inferInstance inferInstance c).1 h

/-- **ModelCategories §3.1.4, every-resolution form.** A cocone exhibits a homotopy colimit
exactly when its induced map from every cofibrant weak-equivalence resolution is a weak
equivalence. -/
theorem isHomotopyColimitCocone_iff_forall_cofibrant_resolution
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (c : Cocone F) :
    IsHomotopyColimitCocone (weakEquivalences C) L LJ c ↔
      ∀ {F' : J ⥤ C} (τ : F' ⟶ F), IsCofibrant F' → WeakEquivalence τ →
        WeakEquivalence (colimit.desc F' ((Cocone.precompose τ).obj c)) := by
  constructor
  · intro h F' τ hF' hτ
    exact (isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose L LJ hW
      τ hτ hF' c).1 h
  · intro h
    apply (isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose L LJ hW
      (CofibrantObject.HoCat.pResolutionObj F) inferInstance inferInstance c).2
    exact h _ inferInstance inferInstance

/-- **ModelCategories §3.1.4, some-resolution form.** A cocone exhibits a homotopy colimit
exactly when its induced map from some cofibrant weak-equivalence resolution is a weak
equivalence. -/
theorem isHomotopyColimitCocone_iff_exists_cofibrant_resolution
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (c : Cocone F) :
    IsHomotopyColimitCocone (weakEquivalences C) L LJ c ↔
      ∃ (F' : J ⥤ C) (τ : F' ⟶ F), IsCofibrant F' ∧ WeakEquivalence τ ∧
        WeakEquivalence (colimit.desc F' ((Cocone.precompose τ).obj c)) := by
  constructor
  · intro h
    exact ⟨CofibrantObject.HoCat.resolutionObj F, CofibrantObject.HoCat.pResolutionObj F,
      inferInstance, inferInstance,
      weakEquivalence_colimit_desc_cofibrant_resolution L LJ hW c h⟩
  · rintro ⟨F', τ, hF', hτ, hq⟩
    exact (isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose L LJ hW
      τ hτ hF' c).2 hq


include L LJ in
/-- The some-resolution and every-resolution criteria are equivalent. -/
theorem exists_cofibrant_resolution_iff_forall_cofibrant_resolution
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (c : Cocone F) :
    (∃ (F' : J ⥤ C) (τ : F' ⟶ F), IsCofibrant F' ∧ WeakEquivalence τ ∧
      WeakEquivalence (colimit.desc F' ((Cocone.precompose τ).obj c))) ↔
        ∀ {F' : J ⥤ C} (τ : F' ⟶ F), IsCofibrant F' → WeakEquivalence τ →
          WeakEquivalence (colimit.desc F' ((Cocone.precompose τ).obj c)) :=
  (isHomotopyColimitCocone_iff_exists_cofibrant_resolution L LJ hW c).symm.trans
    (isHomotopyColimitCocone_iff_forall_cofibrant_resolution L LJ hW c)

/-- **ModelCategories §6.2.5.** A cocone over a diagram indexed by a category with a terminal
object exhibits a homotopy colimit exactly when its component at that terminal object is a weak
equivalence. -/
theorem isHomotopyColimitCocone_iff_weakEquivalence_app_of_isTerminal
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (c : Cocone F) {t : J} (ht : IsTerminal t) :
    IsHomotopyColimitCocone (weakEquivalences C) L LJ c ↔
      WeakEquivalence (c.ι.app t) := by
  let F' := CofibrantObject.HoCat.resolutionObj F
  let τ := CofibrantObject.HoCat.pResolutionObj F
  have hτ0 : (weakEquivalences C).functorCategory J τ := by
    rw [← hW, ← weakEquivalence_iff]
    infer_instance
  have hτt : WeakEquivalence (τ.app t) := (weakEquivalence_iff _).2 (hτ0 t)
  let _ : WeakEquivalence (τ.app t) := hτt
  let _ : IsIso (colimit.ι F' t) := isIso_ι_of_isTerminal ht F'
  rw [isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L LJ hW τ inferInstance inferInstance c]
  calc
    WeakEquivalence (colimit.desc F' ((Cocone.precompose τ).obj c)) ↔
        WeakEquivalence (colimit.ι F' t ≫
          colimit.desc F' ((Cocone.precompose τ).obj c)) :=
      (weakEquivalence_precomp_iff _ _).symm
    _ ↔ WeakEquivalence (τ.app t ≫ c.ι.app t) := by
      simp only [colimit.ι_desc, Cocone.precompose_obj_ι, NatTrans.comp_app]
    _ ↔ WeakEquivalence (c.ι.app t) := weakEquivalence_precomp_iff _ _

section FinalRestriction

variable {J' : Type uJ'} [SmallCategory J'] [HasColimitsOfShape J' C]
  [ModelCategory (J' ⥤ C)] {DJ' : Type uDJ'} [Category.{vDJ'} DJ']
  (LJ' : (J' ⥤ C) ⥤ DJ') [LJ'.IsLocalization ((weakEquivalences C).functorCategory J')]

omit [HasColimitsOfShape J C] [HasColimitsOfShape J' C] in
/-- Restriction is left Quillen on the diagram model structures exactly when it preserves
cofibrant diagrams. -/
lemma isCofibrant_whiskerLeft (u : J' ⥤ J)
    [IsLeftQuillen ((Functor.whiskeringLeft J' J C).obj u)]
    (F' : J ⥤ C) [IsCofibrant F'] : IsCofibrant (u ⋙ F') := by
  let U := (Functor.whiskeringLeft J' J C).obj u
  let _ : PreservesColimitsOfShape (Discrete PEmpty.{1}) U :=
    whiskeringLeft_preservesColimitsOfShape _ _
  let _ : Cofibration (initial.to F') := (isCofibrant_iff _).1 inferInstance
  -- The restriction functor is definitionally precomposition by `u`.
  change IsCofibrant (U.obj F')
  rw [isCofibrant_iff_of_isInitial (U.map (initial.to F'))
    (initialIsInitial.isInitialObj U (⊥_ (J ⥤ C)))]
  infer_instance

/-- **ModelCategories §6.2.5.** Restriction along a right adjoint preserves homotopy-colimit
cocones when restriction is left Quillen on the two diagram model structures. -/
theorem isHomotopyColimitCocone_whisker_of_isRightAdjoint
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    (hW' : weakEquivalences (J' ⥤ C) = (weakEquivalences C).functorCategory J')
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    [(colimConstAdj (J := J') (C := C)).IsQuillen]
    (u : J' ⥤ J) [u.IsRightAdjoint]
    [IsLeftQuillen ((Functor.whiskeringLeft J' J C).obj u)]
    {F : J ⥤ C} (c : Cocone F)
    (h : IsHomotopyColimitCocone (weakEquivalences C) L LJ c) :
    IsHomotopyColimitCocone (weakEquivalences C) L LJ' (c.whisker u) := by
  let F' := CofibrantObject.HoCat.resolutionObj F
  let τ := CofibrantObject.HoCat.pResolutionObj F
  have hτ0 : (weakEquivalences C).functorCategory J τ := by
    rw [← hW, ← weakEquivalence_iff]
    infer_instance
  have hτu : WeakEquivalence (Functor.whiskerLeft u τ) := by
    rw [weakEquivalence_iff, hW']
    exact fun j => hτ0 (u.obj j)
  have hF'u : IsCofibrant (u ⋙ F') := isCofibrant_whiskerLeft u F'
  apply (isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L LJ' hW' (Functor.whiskerLeft u τ) hτu hF'u (c.whisker u)).2
  let _ : WeakEquivalence (colimit.desc F' ((Cocone.precompose τ).obj c)) :=
    (isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
      L LJ hW τ inferInstance inferInstance c).1 h
  have comparison :
      colimit.desc (u ⋙ F')
          ((Cocone.precompose (Functor.whiskerLeft u τ)).obj (c.whisker u)) =
        (Functor.Final.colimitIso u F').hom ≫
          colimit.desc F' ((Cocone.precompose τ).obj c) := by
    rw [Functor.Final.colimitIso, asIso_hom, colimit.pre_desc]
    apply colimit.hom_ext
    intro j
    simp
  rw [comparison]
  infer_instance

end FinalRestriction

section LeftQuillenPreservation

variable {E : Type uE} [Category.{vE} E] [ModelCategory E] [HasColimitsOfShape J E]
  [ModelCategory (J ⥤ E)]
  {H : Type uH} [Category.{vH} H] {HJ : Type uHJ} [Category.{vHJ} HJ]
  (L' : E ⥤ H) [L'.IsLocalization (weakEquivalences E)]
  (LJ' : (J ⥤ E) ⥤ HJ) [LJ'.IsLocalization ((weakEquivalences E).functorCategory J)]

omit [HasColimitsOfShape J C] [HasColimitsOfShape J E] in
/-- Postcomposition preserves a weak-equivalence resolution between levelwise cofibrant diagrams.
The source diagram is cofibrant in the diagram model structure, and `hCof` supplies its levelwise
cofibrancy as in the projective structure. -/
lemma weakEquivalence_whiskerRight_of_isCofibrant (Φ : C ⥤ E) [IsLeftQuillen Φ]
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    (hW' : weakEquivalences (J ⥤ E) = (weakEquivalences E).functorCategory J)
    (hCof : ∀ {F' : J ⥤ C}, IsCofibrant F' → ∀ j, IsCofibrant (F'.obj j))
    {F F' : J ⥤ C} (τ : F' ⟶ F) (hτ : WeakEquivalence τ) (hF' : IsCofibrant F')
    (hF : ∀ j, IsCofibrant (F.obj j)) :
    WeakEquivalence (Functor.whiskerRight τ Φ) := by
  have hτ' : (weakEquivalences C).functorCategory J τ := by
    rw [← hW, ← weakEquivalence_iff]
    exact hτ
  rw [weakEquivalence_iff, hW']
  intro j
  let _ : IsCofibrant (F'.obj j) := hCof hF' j
  let _ : IsCofibrant (F.obj j) := hF j
  let _ : WeakEquivalence (τ.app j) := (weakEquivalence_iff _).2 (hτ' j)
  exact (weakEquivalence_iff _).1 (IsLeftQuillen.map_weakEquivalence_of_isCofibrant Φ (τ.app j))

/-- **ModelCategories §3.1.5.** A left Quillen functor `Φ` preserving the initial object and
colimits of shape `J` preserves homotopy-colimit cocones. Postcomposition is left Quillen on the
diagram model structures, whose weak equivalences are levelwise and whose colimit-constant
adjunctions are Quillen. As in projective structures, `hCof` and `hCof'` turn cofibrant diagrams
into levelwise cofibrant diagrams; `hc` and `hF` are the point and diagram cofibrancy hypotheses.

The target levelwise hypothesis is retained with its roadmap scope, although the sharp
some-resolution criterion uses only cofibrancy of the postcomposed resolution itself. -/
theorem isHomotopyColimitCocone_mapCocone
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    (hW' : weakEquivalences (J ⥤ E) = (weakEquivalences E).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    [(colimConstAdj (J := J) (C := E)).IsQuillen]
    (Φ : C ⥤ E) [IsLeftQuillen Φ] [PreservesColimit (Functor.empty.{0} C) Φ]
    [PreservesColimitsOfShape J Φ]
    [IsLeftQuillen ((Functor.whiskeringRight J C E).obj Φ)]
    (hCof : ∀ {F' : J ⥤ C}, IsCofibrant F' → ∀ j, IsCofibrant (F'.obj j))
    (hCof' : ∀ {F' : J ⥤ E}, IsCofibrant F' → ∀ j, IsCofibrant (F'.obj j))
    {F : J ⥤ C} (c : Cocone F) (hc : IsCofibrant c.pt)
    (hF : ∀ j, IsCofibrant (F.obj j))
    (h : IsHomotopyColimitCocone (weakEquivalences C) L LJ c) :
    IsHomotopyColimitCocone (weakEquivalences E) L' LJ' (Φ.mapCocone c) := by
  let F' := CofibrantObject.HoCat.resolutionObj F
  let τ := CofibrantObject.HoCat.pResolutionObj F
  have hF'Φ : IsCofibrant (F' ⋙ Φ) := by
    let _ := preservesColimitsOfShape_pempty_of_preservesInitial Φ
    let _ := whiskeringRight_preservesColimitsOfShape (C := J) (J := Discrete PEmpty.{1}) Φ
    let _ : Cofibration (initial.to F') :=
      (isCofibrant_iff _).1 (inferInstance : IsCofibrant F')
    exact (isCofibrant_iff_of_isInitial (((Functor.whiskeringRight J C E).obj Φ).map
      (initial.to F')) (initialIsInitial.isInitialObj _ _)).2 (by infer_instance)
  have hτΦ : WeakEquivalence (Functor.whiskerRight τ Φ) :=
    weakEquivalence_whiskerRight_of_isCofibrant Φ hW hW' hCof τ inferInstance inferInstance hF
  have _ : ∀ j, IsCofibrant ((F' ⋙ Φ).obj j) := hCof' hF'Φ
  apply (isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L' LJ' hW' (Functor.whiskerRight τ Φ) hτΦ hF'Φ (Φ.mapCocone c)).2
  let _ : WeakEquivalence (colimit.desc F' ((Cocone.precompose τ).obj c)) :=
    (isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
      L LJ hW τ inferInstance inferInstance c).1 h
  let _ : IsCofibrant (colimit F') := isCofibrant_colimit inferInstance
  let _ : IsCofibrant ((Cocone.precompose τ).obj c).pt := hc
  have hΦq := IsLeftQuillen.map_weakEquivalence_of_isCofibrant Φ
    (colimit.desc F' ((Cocone.precompose τ).obj c))
  have comparison :
      (preservesColimitIso Φ F').inv ≫ Φ.map (colimit.desc F' ((Cocone.precompose τ).obj c)) =
        colimit.desc (F' ⋙ Φ)
          ((Cocone.precompose (Functor.whiskerRight τ Φ)).obj (Φ.mapCocone c)) := by
    rw [preservesColimitIso_inv_comp_desc]; ext j; simp
  rw [← comparison]
  let _ : WeakEquivalence (Φ.map (colimit.desc F' ((Cocone.precompose τ).obj c))) := hΦq
  infer_instance

end LeftQuillenPreservation

end Quillen

end HomotopicalAlgebra
