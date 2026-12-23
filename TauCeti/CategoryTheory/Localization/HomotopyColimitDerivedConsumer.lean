/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.HomotopyColimitDerived
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Ordinary colimits as a concrete derived-colimit consumer

For diagrams in `Type` and identity localizations at isomorphisms, the ordinary colimit functor,
with its canonical comparison, is a left derived functor. Mathlib's `Adjunction.derived` applies to
`colimConstAdj`; its derived unit compatibility feeds the homotopy-colimit characterization.
-/

public section

noncomputable section

namespace CategoryTheory.Localization.HomotopyColimitDerivedConsumer

open CategoryTheory Category Limits

variable (J : Type) [SmallCategory J]

local notation "W" => MorphismProperty.isomorphisms Type
local notation "L" => (𝟭 Type)
local notation "LJ" => (𝟭 (J ⥤ Type))
local notation "H" => homotopyConst W L LJ

/-- The identity on a diagram category localizes its natural isomorphisms. -/
local instance functorCategoryIdIsLocalization :
    (LJ).IsLocalization ((W).functorCategory J) := by
  rw [MorphismProperty.functorCategory_isomorphisms]
  infer_instance

/-- The concrete left derived colimit is the ordinary colimit functor. -/
abbrev derivedColimit : (J ⥤ Type) ⥤ Type := colim

/-- Its comparison from the identity-localized diagram is the canonical composite of unitors. -/
noncomputable abbrev derivedColimitCounit : LJ ⋙ derivedColimit J ⟶ colim ⋙ L :=
  (derivedColimit J).leftUnitor.hom ≫ (derivedColimit J).rightUnitor.inv

/-- The concrete comparison to the localized constant-diagram functor. -/
noncomputable abbrev derivedConstUnit : Functor.const J ⋙ LJ ⟶ L ⋙ H :=
  (homotopyConstFac W L LJ).inv

/-- The ordinary colimit and its canonical comparison form a left derived functor. -/
instance derivedColimit_isLeftDerivedFunctor :
    (derivedColimit J).IsLeftDerivedFunctor (derivedColimitCounit J) ((W).functorCategory J) := by
  rw [Functor.isLeftDerivedFunctor_iff_isRightKanExtension]
  infer_instance

/-- The localized constant functor is the right derived functor of the ordinary constant functor. -/
instance homotopyConst_isRightDerivedFunctor :
    (H).IsRightDerivedFunctor (derivedConstUnit J) W := by
  rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension]
  infer_instance

/-- The required absolute left-derived composition instance for `Adjunction.derived`. -/
instance derivedColimit_comp_isLeftDerivedFunctor :
    (derivedColimit J ⋙ H).IsLeftDerivedFunctor
      ((Functor.associator LJ (derivedColimit J) H).inv ≫
        Functor.whiskerRight (derivedColimitCounit J) H) ((W).functorCategory J) := by
  rw [Functor.isLeftDerivedFunctor_iff_isRightKanExtension]
  infer_instance

/-- The required absolute right-derived composition instance for `Adjunction.derived`. -/
instance homotopyConst_comp_isRightDerivedFunctor :
    (H ⋙ derivedColimit J).IsRightDerivedFunctor
      (Functor.whiskerRight (derivedConstUnit J) (derivedColimit J) ≫
        (Functor.associator L H (derivedColimit J)).hom) W := by
  rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension]
  infer_instance

/-- Mathlib's derived adjunction for the concrete derived-colimit pair. -/
noncomputable def derivedColimitAdjunction : derivedColimit J ⊣ H :=
  (colimConstAdj (J := J) (C := Type)).derived ((W).functorCategory J) W
    (derivedColimitCounit J) (derivedConstUnit J)

/-- The concrete derived unit satisfies the compatibility equation used in the characterization. -/
theorem derivedColimit_unit_compatibility (F : J ⥤ Type) :
    (derivedColimitAdjunction J).unit.app ((LJ).obj F) ≫
        (H).map ((derivedColimitCounit J).app F) =
      (LJ).map ((colimConstAdj (J := J) (C := Type)).unit.app F) ≫
        (homotopyConstFac W L LJ).inv.app (colimit F) :=
  (colimConstAdj (J := J) (C := Type)).derivedη_fac_app ((W).functorCategory J)
    (derivedColimitCounit J) (derivedConstUnit J) F

/-- The concrete derived-colimit criterion, with its actual derived pair and derived adjunction. -/
theorem isHomotopyColimitCocone_iff {F : J ⥤ Type} (c : Cocone F) :
    IsHomotopyColimitCocone W L LJ c ↔
      IsIso ((derivedColimitCounit J).app F ≫ (L).map (colimit.desc F c)) :=
  _isHomotopyColimitCocone_iff_isIso_derivedColimitComparison W L LJ
    (derivedColimit J) (derivedColimitCounit J) (derivedColimitAdjunction J) c
    (derivedColimit_unit_compatibility J)

/-- A concrete ordinary colimit cocone satisfies the homotopy-colimit universal property. -/
theorem colimitCocone_isHomotopyColimitCocone (F : J ⥤ Type) :
    IsHomotopyColimitCocone W L LJ (colimit.cocone F) := by
  apply (isHomotopyColimitCocone_iff J (colimit.cocone F)).2
  have : IsIso ((derivedColimitCounit J).app F) := by infer_instance
  have : IsIso (colimit.desc F (colimit.cocone F)) :=
    (colimit.isColimit F).nonempty_isColimit_iff_isIso_desc.1 ⟨colimit.isColimit F⟩
  exact IsIso.comp_isIso

end CategoryTheory.Localization.HomotopyColimitDerivedConsumer
