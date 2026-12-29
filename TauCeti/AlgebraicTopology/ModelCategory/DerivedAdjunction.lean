/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.LeftDerived
public import TauCeti.AlgebraicTopology.ModelCategory.RightDerived
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction

/-!
# Derived adjunctions of Quillen adjunctions

A Quillen adjunction between model categories induces an adjunction between the canonical total
left derived functor of its left adjoint and the canonical total right derived functor of its
right adjoint. The derived unit and counit satisfy the usual compatibility equations with the
original unit and counit.

The construction uses Mathlib's derived-adjunction universal properties. The two required
absolute-composition instances are supplied by the Quillen postcomposition theorems. A shared
transport theorem also identifies a levelwise diagram localization with the localization at the
weak equivalences of a diagram model structure, for use in both derived directions.
-/

public section

open CategoryTheory MorphismProperty
open CategoryTheory.Functor

namespace HomotopicalAlgebra

universe v v' v'' v''' vJ uJ vDJ uDJ u u' u'' u'''

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]

noncomputable section

namespace Quillen

variable {F : C ⥤ D} {G : D ⥤ C}
  {HC : Type u''} [Category.{v''} HC] {HD : Type u'''} [Category.{v'''} HD]
  (LC : C ⥤ HC) [LC.IsLocalization (weakEquivalences C)]
  (LD : D ⥤ HD) [LD.IsLocalization (weakEquivalences D)]

/-- The canonical total left derived functor of a left Quillen functor. -/
noncomputable def totalLeftDerived (F : C ⥤ D) [IsLeftQuillen F] : HC ⥤ HD :=
  let _ : (F ⋙ LD).HasLeftDerivedFunctor (weakEquivalences C) :=
    hasLeftDerivedFunctor_of_isLeftQuillen F LD
  (F ⋙ LD).totalLeftDerived LC (weakEquivalences C)

/-- The canonical counit of `totalLeftDerived`. -/
noncomputable def totalLeftDerivedCounit (F : C ⥤ D) [IsLeftQuillen F] :
    LC ⋙ totalLeftDerived LC LD F ⟶ F ⋙ LD :=
  let _ : (F ⋙ LD).HasLeftDerivedFunctor (weakEquivalences C) :=
    hasLeftDerivedFunctor_of_isLeftQuillen F LD
  (F ⋙ LD).totalLeftDerivedCounit LC (weakEquivalences C)

/-- The canonical total left derived pair is a left derived functor. -/
theorem isLeftDerivedFunctor_totalLeftDerived (F : C ⥤ D) [IsLeftQuillen F] :
    (totalLeftDerived LC LD F).IsLeftDerivedFunctor
      (totalLeftDerivedCounit LC LD F) (weakEquivalences C) := by
  let _ : (F ⋙ LD).HasLeftDerivedFunctor (weakEquivalences C) :=
    hasLeftDerivedFunctor_of_isLeftQuillen F LD
  -- Expose the canonical Mathlib pair after installing its Quillen existence witness.
  dsimp only [totalLeftDerived, totalLeftDerivedCounit]
  infer_instance

/-- The canonical total right derived functor of the right adjoint of a Quillen adjunction. -/
noncomputable def totalRightDerived (adj : F ⊣ G) [IsLeftQuillen F] : HD ⥤ HC :=
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let _ : (G ⋙ LC).HasRightDerivedFunctor (weakEquivalences D) :=
    hasRightDerivedFunctor_of_isRightQuillen G LC
  (G ⋙ LC).totalRightDerived LD (weakEquivalences D)

/-- The canonical unit of `totalRightDerived`. -/
noncomputable def totalRightDerivedUnit (adj : F ⊣ G) [IsLeftQuillen F] :
    G ⋙ LC ⟶ LD ⋙ totalRightDerived LC LD adj :=
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let _ : (G ⋙ LC).HasRightDerivedFunctor (weakEquivalences D) :=
    hasRightDerivedFunctor_of_isRightQuillen G LC
  (G ⋙ LC).totalRightDerivedUnit LD (weakEquivalences D)

/-- The canonical total right derived pair is a right derived functor. -/
theorem isRightDerivedFunctor_totalRightDerived (adj : F ⊣ G) [IsLeftQuillen F] :
    (totalRightDerived LC LD adj).IsRightDerivedFunctor
      (totalRightDerivedUnit LC LD adj) (weakEquivalences D) := by
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let _ : (G ⋙ LC).HasRightDerivedFunctor (weakEquivalences D) :=
    hasRightDerivedFunctor_of_isRightQuillen G LC
  -- Expose the canonical Mathlib pair after installing its Quillen existence witness.
  dsimp only [totalRightDerived, totalRightDerivedUnit]
  infer_instance

/-- The derived adjunction between the canonical total derived functors. -/
noncomputable def derived (adj : F ⊣ G) [IsLeftQuillen F] :
    totalLeftDerived LC LD F ⊣ totalRightDerived LC LD adj :=
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let _ : (totalLeftDerived LC LD F).IsLeftDerivedFunctor
      (totalLeftDerivedCounit LC LD F) (weakEquivalences C) :=
    isLeftDerivedFunctor_totalLeftDerived LC LD F
  let _ : (totalRightDerived LC LD adj).IsRightDerivedFunctor
      (totalRightDerivedUnit LC LD adj) (weakEquivalences D) :=
    isRightDerivedFunctor_totalRightDerived LC LD adj
  let _ : (totalLeftDerived LC LD F ⋙ totalRightDerived LC LD adj).IsLeftDerivedFunctor
      ((Functor.associator LC (totalLeftDerived LC LD F)
        (totalRightDerived LC LD adj)).inv ≫
        Functor.whiskerRight (totalLeftDerivedCounit LC LD F)
          (totalRightDerived LC LD adj)) (weakEquivalences C) :=
    isLeftDerivedFunctor_comp_of_isLeftQuillen F LC LD _ _ _
  let _ : (totalRightDerived LC LD adj ⋙ totalLeftDerived LC LD F).IsRightDerivedFunctor
      (Functor.whiskerRight (totalRightDerivedUnit LC LD adj)
        (totalLeftDerived LC LD F) ≫
        (Functor.associator LD (totalRightDerived LC LD adj)
          (totalLeftDerived LC LD F)).hom) (weakEquivalences D) :=
    isRightDerivedFunctor_comp_of_isRightQuillen G LD LC _ _ _
  adj.derived (weakEquivalences C) (weakEquivalences D)
    (totalLeftDerivedCounit LC LD F) (totalRightDerivedUnit LC LD adj)

/-- The unit of the canonical derived adjunction is compatible with the original unit. -/
theorem derived_unit_comp (adj : F ⊣ G) [IsLeftQuillen F] (X : C) :
    (derived LC LD adj).unit.app (LC.obj X) ≫
      (totalRightDerived LC LD adj).map ((totalLeftDerivedCounit LC LD F).app X) =
        LC.map (adj.unit.app X) ≫ (totalRightDerivedUnit LC LD adj).app (F.obj X) := by
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let _ : (totalLeftDerived LC LD F).IsLeftDerivedFunctor
      (totalLeftDerivedCounit LC LD F) (weakEquivalences C) :=
    isLeftDerivedFunctor_totalLeftDerived LC LD F
  let _ : (totalRightDerived LC LD adj).IsRightDerivedFunctor
      (totalRightDerivedUnit LC LD adj) (weakEquivalences D) :=
    isRightDerivedFunctor_totalRightDerived LC LD adj
  let _ : (totalLeftDerived LC LD F ⋙ totalRightDerived LC LD adj).IsLeftDerivedFunctor
      ((Functor.associator LC (totalLeftDerived LC LD F)
        (totalRightDerived LC LD adj)).inv ≫
        Functor.whiskerRight (totalLeftDerivedCounit LC LD F)
          (totalRightDerived LC LD adj)) (weakEquivalences C) :=
    isLeftDerivedFunctor_comp_of_isLeftQuillen F LC LD _ _ _
  exact adj.derivedη_fac_app (weakEquivalences C)
    (totalLeftDerivedCounit LC LD F) (totalRightDerivedUnit LC LD adj) X

/-- The counit of the canonical derived adjunction is compatible with the original counit. -/
theorem derived_map_counit (adj : F ⊣ G) [IsLeftQuillen F] (Y : D) :
    (totalLeftDerived LC LD F).map ((totalRightDerivedUnit LC LD adj).app Y) ≫
      (derived LC LD adj).counit.app (LD.obj Y) =
        (totalLeftDerivedCounit LC LD F).app (G.obj Y) ≫
          LD.map (adj.counit.app Y) := by
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let _ : (totalLeftDerived LC LD F).IsLeftDerivedFunctor
      (totalLeftDerivedCounit LC LD F) (weakEquivalences C) :=
    isLeftDerivedFunctor_totalLeftDerived LC LD F
  let _ : (totalRightDerived LC LD adj).IsRightDerivedFunctor
      (totalRightDerivedUnit LC LD adj) (weakEquivalences D) :=
    isRightDerivedFunctor_totalRightDerived LC LD adj
  let _ : (totalRightDerived LC LD adj ⋙ totalLeftDerived LC LD F).IsRightDerivedFunctor
      (Functor.whiskerRight (totalRightDerivedUnit LC LD adj)
        (totalLeftDerived LC LD F) ≫
        (Functor.associator LD (totalRightDerived LC LD adj)
          (totalLeftDerived LC LD F)).hom) (weakEquivalences D) :=
    isRightDerivedFunctor_comp_of_isRightQuillen G LD LC _ _ _
  exact adj.derivedε_fac_app (weakEquivalences D)
    (totalLeftDerivedCounit LC LD F) (totalRightDerivedUnit LC LD adj) Y

section DiagramLocalization

variable {J : Type uJ} [SmallCategory J] [ModelCategory (J ⥤ C)]
  {DJ : Type uDJ} [Category.{vDJ} DJ]
  (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization ((weakEquivalences C).functorCategory J)]

/-- Transport a levelwise localization to the weak equivalences of the diagram model structure.
This is not a global instance because `hW` is not inferable from the conclusion. -/
lemma isLocalization_diagram_of_levelwise
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J) :
    LJ.IsLocalization (weakEquivalences (J ⥤ C)) := by
  rw [hW]
  infer_instance

end DiagramLocalization

end Quillen

/-- A Quillen adjunction induces an adjunction between canonical total derived functors, with
compatible units and counits. -/
theorem exists_derived_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [IsLeftQuillen F]
    {HC : Type u''} [Category.{v''} HC] {HD : Type u'''} [Category.{v'''} HD]
    (LC : C ⥤ HC) [LC.IsLocalization (weakEquivalences C)] (LD : D ⥤ HD)
    [LD.IsLocalization (weakEquivalences D)] :
    ∃ (LF : HC ⥤ HD) (RG : HD ⥤ HC) (α : LC ⋙ LF ⟶ F ⋙ LD)
      (β : G ⋙ LC ⟶ LD ⋙ RG),
      LF.IsLeftDerivedFunctor α (weakEquivalences C) ∧
        RG.IsRightDerivedFunctor β (weakEquivalences D) ∧
        ∃ adj' : LF ⊣ RG,
          (∀ X : C, adj'.unit.app (LC.obj X) ≫ RG.map (α.app X) =
            LC.map (adj.unit.app X) ≫ β.app (F.obj X)) ∧
          ∀ Y : D, LF.map (β.app Y) ≫ adj'.counit.app (LD.obj Y) =
            α.app (G.obj Y) ≫ LD.map (adj.counit.app Y) :=
  ⟨Quillen.totalLeftDerived LC LD F, Quillen.totalRightDerived LC LD adj,
    Quillen.totalLeftDerivedCounit LC LD F, Quillen.totalRightDerivedUnit LC LD adj,
    Quillen.isLeftDerivedFunctor_totalLeftDerived LC LD F,
    Quillen.isRightDerivedFunctor_totalRightDerived LC LD adj,
    Quillen.derived LC LD adj, Quillen.derived_unit_comp LC LD adj,
    Quillen.derived_map_counit LC LD adj⟩

end

end HomotopicalAlgebra
