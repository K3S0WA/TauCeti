/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.HomotopyDerivedColimits
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# A concrete derived-colimit consumer

For localization at isomorphisms, the ordinary colimit functor is a left derived colimit and the
localized constant-diagram functor is a right derived constant functor. Their composite derived
pairs are supplied by natural isomorphisms. Thus Mathlib's `Adjunction.derived` constructs an
actual derived-colimit adjunction, whose unit compatibility is applied to the characterization of
the canonical colimit cocone as a homotopy colimit.
-/

public section

noncomputable section

namespace CategoryTheory.Localization.HomotopyDerivedColimitsConsumer

open CategoryTheory Category Limits

universe vC uC uJ

/- Identity localizations at isomorphisms give an actual derived-colimit pair. -/
namespace IdentityLocalization

variable {J : Type uJ} [SmallCategory J]
variable {C : Type uC} [Category.{vC} C] [HasColimitsOfShape J C]

local notation "W" => MorphismProperty.isomorphisms C
local notation "L" => 𝟭 C
local notation "LJ" => 𝟭 (J ⥤ C)
local notation "H" => homotopyConst W L LJ

/-- The identity on diagrams localizes levelwise isomorphisms. -/
local instance functorCategoryIdentityIsLocalization :
    (LJ).IsLocalization ((W).functorCategory J) := by
  rw [MorphismProperty.functorCategory_isomorphisms]
  infer_instance

/-- The ordinary colimit functor, with identity unitors, is the left derived functor of its
composite with the identity localization. -/
@[expose] def derivedColimitIso : LJ ⋙ (colim : (J ⥤ C) ⥤ C) ≅ colim ⋙ L :=
  Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm

/-- The named ordinary-colimit pair is a left derived functor. -/
instance derivedColimit_isLeftDerivedFunctor :
    (colim : (J ⥤ C) ⥤ C).IsLeftDerivedFunctor
      (derivedColimitIso (J := J) (C := C)).hom ((W).functorCategory J) :=
  Functor.isLeftDerivedFunctor_of_inverts ((W).functorCategory J) _
    (derivedColimitIso (J := J) (C := C))

omit [HasColimitsOfShape J C] in
/-- The localized constant-diagram factorization is a right derived functor. -/
instance homotopyConst_isRightDerivedFunctor :
    (H).IsRightDerivedFunctor (homotopyConstFac W L LJ).inv W :=
  Functor.isRightDerivedFunctor_of_inverts W _ (homotopyConstFac W L LJ)

/-- The composite of the two left derived functors is left derived. -/
instance comp_derivedColimit_isLeftDerivedFunctor :
    ((colim : (J ⥤ C) ⥤ C) ⋙ H).IsLeftDerivedFunctor
      ((Functor.associator LJ colim H).inv ≫
        Functor.whiskerRight (derivedColimitIso (J := J) (C := C)).hom H) ((W).functorCategory J) :=
  Functor.isLeftDerivedFunctor_of_inverts ((W).functorCategory J) _
    (asIso ((Functor.associator LJ colim H).inv ≫
      Functor.whiskerRight (derivedColimitIso (J := J) (C := C)).hom H))

/-- The composite of the two right derived functors is right derived. -/
instance comp_homotopyConst_isRightDerivedFunctor :
    (H ⋙ (colim : (J ⥤ C) ⥤ C)).IsRightDerivedFunctor
      (Functor.whiskerRight (homotopyConstFac W L LJ).inv colim ≫
        (Functor.associator L H colim).hom) W :=
  Functor.isRightDerivedFunctor_of_inverts W _
    (asIso (Functor.whiskerRight (homotopyConstFac W L LJ).inv colim ≫
      (Functor.associator L H colim).hom)).symm

/-- The actual derived-colimit adjunction constructed by Mathlib's generic derived-adjunction
construction. -/
@[expose] noncomputable def derivedColimitAdjunction : (colim : (J ⥤ C) ⥤ C) ⊣ H :=
  (colimConstAdj (J := J) (C := C)).derived ((W).functorCategory J) W
    (derivedColimitIso (J := J) (C := C)).hom (homotopyConstFac W L LJ).inv

/-- The derived unit is compatible with the ordinary colimit-constant unit, by the defining
factorization theorem for `Adjunction.derivedη`. -/
theorem derivedColimitAdjunction_unit_compatibility (F : J ⥤ C) :
    (derivedColimitAdjunction (J := J) (C := C)).unit.app ((LJ).obj F) ≫
        (H).map ((derivedColimitIso (J := J) (C := C)).hom.app F) =
      (LJ).map ((colimConstAdj (J := J) (C := C)).unit.app F) ≫
        (homotopyConstFac W L LJ).inv.app (colimit F) := by
  exact (colimConstAdj (J := J) (C := C)).derivedη_fac_app ((W).functorCategory J)
    (derivedColimitIso (J := J) (C := C)).hom (homotopyConstFac W L LJ).inv F

/-- The canonical colimit cocone satisfies the homotopy-colimit universal property for identity
localizations. The proof applies the derived-colimit characterization to the actual pair and
adjunction above. -/
theorem isHomotopyColimitCocone_colimitCocone (F : J ⥤ C) :
    IsHomotopyColimitCocone W L LJ (colimit.cocone F) := by
  apply (isHomotopyColimitCocone_iff_isIso_derivedColimitComparison W L LJ
    (derivedColimitAdjunction (J := J) (C := C))
    (derivedColimitAdjunction_unit_compatibility (J := J) (C := C))
    (colimit.cocone F)).2
  rw [derivedColimitComparison_eq,
    show colimit.desc F (colimit.cocone F) = 𝟙 _ from (colimit.isColimit F).desc_self]
  simp only [Functor.id_obj, colim_obj, colimit.cocone_x, Functor.comp_obj,
    Functor.id_map, comp_id]
  infer_instance

end IdentityLocalization

/- A one-object diagram in types supplies an explicit non-vacuity witness. -/
namespace TypeDiscretePUnit

/-- The constant singleton diagram on a one-object discrete category. -/
def diagram : Discrete PUnit ⥤ Type 0 := (Functor.const _).obj PUnit

/-- The identity localizes levelwise isomorphisms for the concrete type-valued diagram. -/
local instance functorCategoryIdentityIsLocalization :
    (𝟭 (Discrete PUnit ⥤ Type 0)).IsLocalization
      ((MorphismProperty.isomorphisms (Type 0)).functorCategory (Discrete PUnit)) := by
  rw [MorphismProperty.functorCategory_isomorphisms]
  infer_instance

/-- The canonical type-valued colimit cocone is a homotopy colimit, using the actual derived pair,
its generic derived adjunction, and its unit compatibility. -/
theorem colimitCocone_isHomotopyColimitCocone :
    IsHomotopyColimitCocone (MorphismProperty.isomorphisms (Type 0))
      (𝟭 (Type 0)) (𝟭 (Discrete PUnit ⥤ Type 0)) (colimit.cocone diagram) :=
  IdentityLocalization.isHomotopyColimitCocone_colimitCocone diagram

end TypeDiscretePUnit

end CategoryTheory.Localization.HomotopyDerivedColimitsConsumer
