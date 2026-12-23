/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import TauCeti.AlgebraicTopology.ModelCategory.LeftDerived
public import TauCeti.AlgebraicTopology.ModelCategory.RightDerived

/-!
# Derived adjunctions

An adjunction between absolute left and right derived functors has a canonical unit and counit,
obtained by the derived-functor universal properties. Their components on localized objects are
compatible with the original adjunction and the two derived-functor structure transformations.
For a Quillen adjunction, absoluteness supplies the two composition instances needed by this
construction, and the canonical total derived functors therefore form an adjunction.
-/

public section

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra

universe v v' v'' v''' u u' u'' u'''

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [IsLeftQuillen F]
  {HC : Type u''} [Category.{v''} HC] {HD : Type u'''} [Category.{v'''} HD]
  (LC : C ⥤ HC) [LC.IsLocalization (weakEquivalences C)]
  (LD : D ⥤ HD) [LD.IsLocalization (weakEquivalences D)]

/-- The composite of the canonical total left derived functor with the canonical total right
derived functor of the adjoint is again a left derived functor. -/
theorem isLeftDerivedFunctor_totalLeftDerived_comp
    [(F ⋙ LD).HasLeftDerivedFunctor (weakEquivalences C)]
    [(G ⋙ LC).HasRightDerivedFunctor (weakEquivalences D)] :
    ((F ⋙ LD).totalLeftDerived LC (weakEquivalences C) ⋙
      (G ⋙ LC).totalRightDerived LD (weakEquivalences D)).IsLeftDerivedFunctor
      ((Functor.associator LC _ _).inv ≫ Functor.whiskerRight
        ((F ⋙ LD).totalLeftDerivedCounit LC (weakEquivalences C)) _)
      (weakEquivalences C) :=
  isLeftDerivedFunctor_comp_of_isLeftQuillen F LC LD _ _ _

include adj

/-- The composite of the canonical total right derived functor with the canonical total left
derived functor of the adjoint is again a right derived functor. -/
theorem isRightDerivedFunctor_totalRightDerived_comp
    [(F ⋙ LD).HasLeftDerivedFunctor (weakEquivalences C)]
    [(G ⋙ LC).HasRightDerivedFunctor (weakEquivalences D)] :
    ((G ⋙ LC).totalRightDerived LD (weakEquivalences D) ⋙
      (F ⋙ LD).totalLeftDerived LC (weakEquivalences C)).IsRightDerivedFunctor
      (Functor.whiskerRight
        ((G ⋙ LC).totalRightDerivedUnit LD (weakEquivalences D)) _ ≫
          (Functor.associator LD _ _).hom) (weakEquivalences D) := by
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 (inferInstance)
  exact isRightDerivedFunctor_comp_of_isRightQuillen G LD LC _ _ _

/-- The canonical adjunction between the total left derived functor of a left Quillen functor and
the total right derived functor of its right adjoint. -/
@[expose]
noncomputable def derivedAdjunction
    [(F ⋙ LD).HasLeftDerivedFunctor (weakEquivalences C)]
    [(G ⋙ LC).HasRightDerivedFunctor (weakEquivalences D)] :
    (F ⋙ LD).totalLeftDerived LC (weakEquivalences C) ⊣
      (G ⋙ LC).totalRightDerived LD (weakEquivalences D) := by
  let LF := (F ⋙ LD).totalLeftDerived LC (weakEquivalences C)
  let RG := (G ⋙ LC).totalRightDerived LD (weakEquivalences D)
  let α := (F ⋙ LD).totalLeftDerivedCounit LC (weakEquivalences C)
  let β := (G ⋙ LC).totalRightDerivedUnit LD (weakEquivalences D)
  let _ : (LF ⋙ RG).IsLeftDerivedFunctor
      ((Functor.associator LC LF RG).inv ≫ Functor.whiskerRight α RG)
      (weakEquivalences C) :=
    isLeftDerivedFunctor_totalLeftDerived_comp (F := F) (G := G) LC LD
  let _ : (RG ⋙ LF).IsRightDerivedFunctor
      (Functor.whiskerRight β LF ≫ (Functor.associator LD RG LF).hom)
      (weakEquivalences D) :=
    isRightDerivedFunctor_totalRightDerived_comp adj LC LD
  exact adj.derived' (weakEquivalences C) (weakEquivalences D) α β
    (adj.derivedη (weakEquivalences C) α β) (adj.derivedε (weakEquivalences D) α β)
    (adj.derivedη_fac_app (weakEquivalences C) α β)
    (adj.derivedε_fac_app (weakEquivalences D) α β)

/-- The unit of the canonical derived adjunction is compatible with the original unit. -/
theorem derivedAdjunction_unit_fac_app
    [(F ⋙ LD).HasLeftDerivedFunctor (weakEquivalences C)]
    [(G ⋙ LC).HasRightDerivedFunctor (weakEquivalences D)] (X : C) :
    (derivedAdjunction adj LC LD).unit.app (LC.obj X) ≫
        ((G ⋙ LC).totalRightDerived LD (weakEquivalences D)).map
          (((F ⋙ LD).totalLeftDerivedCounit LC (weakEquivalences C)).app X) =
      LC.map (adj.unit.app X) ≫
        ((G ⋙ LC).totalRightDerivedUnit LD (weakEquivalences D)).app (F.obj X) := by
  let _ := isLeftDerivedFunctor_totalLeftDerived_comp (F := F) (G := G) LC LD
  let _ := isRightDerivedFunctor_totalRightDerived_comp adj LC LD
  exact adj.derivedη_fac_app (weakEquivalences C) _ _ X

/-- The counit of the canonical derived adjunction is compatible with the original counit. -/
theorem derivedAdjunction_counit_fac_app
    [(F ⋙ LD).HasLeftDerivedFunctor (weakEquivalences C)]
    [(G ⋙ LC).HasRightDerivedFunctor (weakEquivalences D)] (Y : D) :
    ((F ⋙ LD).totalLeftDerived LC (weakEquivalences C)).map
          (((G ⋙ LC).totalRightDerivedUnit LD (weakEquivalences D)).app Y) ≫
        (derivedAdjunction adj LC LD).counit.app (LD.obj Y) =
      ((F ⋙ LD).totalLeftDerivedCounit LC (weakEquivalences C)).app (G.obj Y) ≫
        LD.map (adj.counit.app Y) := by
  let _ := isLeftDerivedFunctor_totalLeftDerived_comp (F := F) (G := G) LC LD
  let _ := isRightDerivedFunctor_totalRightDerived_comp adj LC LD
  exact adj.derivedε_fac_app (weakEquivalences D) _ _ Y

/-- A Quillen adjunction has canonical total derived functors of its two adjoints, and these are
adjoint with unit and counit compatible with those of the original adjunction. -/
theorem exists_derived_adjunction :
    ∃ (LF : HC ⥤ HD) (RG : HD ⥤ HC) (α : LC ⋙ LF ⟶ F ⋙ LD) (β : G ⋙ LC ⟶ LD ⋙ RG),
      LF.IsLeftDerivedFunctor α (weakEquivalences C) ∧
        RG.IsRightDerivedFunctor β (weakEquivalences D) ∧
        ∃ adj' : LF ⊣ RG,
          (∀ X : C, adj'.unit.app (LC.obj X) ≫ RG.map (α.app X) =
            LC.map (adj.unit.app X) ≫ β.app (F.obj X)) ∧
          ∀ Y : D, LF.map (β.app Y) ≫ adj'.counit.app (LD.obj Y) =
            α.app (G.obj Y) ≫ LD.map (adj.counit.app Y) := by
  let _ : (F ⋙ LD).HasLeftDerivedFunctor (weakEquivalences C) :=
    hasLeftDerivedFunctor_of_isLeftQuillen F LD
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 (inferInstance)
  let _ : (G ⋙ LC).HasRightDerivedFunctor (weakEquivalences D) :=
    hasRightDerivedFunctor_of_isRightQuillen G LC
  refine ⟨_, _, (F ⋙ LD).totalLeftDerivedCounit LC (weakEquivalences C),
    (G ⋙ LC).totalRightDerivedUnit LD (weakEquivalences D), inferInstance, inferInstance,
    derivedAdjunction adj LC LD, ?_, ?_⟩
  · exact derivedAdjunction_unit_fac_app adj LC LD
  · exact derivedAdjunction_counit_fac_app adj LC LD

end HomotopicalAlgebra
