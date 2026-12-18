/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.ClovenRightComposition
public import TauCeti.CategoryTheory.MorphismProperty.ClovenChecks

/-!
# Concrete checks for composition with a cloven right map

For the identity-left factorization on types, composition of the identity on `Bool` with the
nonidentity map to `PUnit` computes its cloven retraction as the identity. The induced square
between the composite and the original right map has identity components.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovenRightChecks

open CategoryTheory
open CategoryTheory.MorphismProperty.FunctorialFactorizationData
open CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovenChecks

/-- The identity-left example uses only the isomorphisms/top weak factorization system. -/
local instance typeWFS : IsWeakFactorizationSystem (isomorphisms (Type 0)) ⊤ :=
  isWeakFactorizationSystem_isomorphisms_top

/-- Composition of the identity on `Bool` with the released nonidentity cloven right map. -/
noncomputable def boolUnitComposite : ClovR typeFactorization :=
  ClovR.comp typeFactorization boolUnitClovR (𝟙 Bool) (top_apply _)

/-- The public `(𝟙, 𝟙)` morphism from the composite to `Bool ⟶ PUnit`. -/
noncomputable def boolUnitCompositeHom : boolUnitComposite ⟶ boolUnitClovR :=
  ClovR.compHom typeFactorization boolUnitClovR (𝟙 Bool) (top_apply _)

@[simp]
lemma boolUnitComposite_obj : boolUnitComposite.obj =
    Arrow.mk (𝟙 Bool ≫ boolUnitArrow.hom) :=
  rfl

@[simp]
lemma boolUnitComposite_obj_hom : boolUnitComposite.obj.hom = 𝟙 Bool ≫ boolUnitArrow.hom :=
  rfl

@[simp]
lemma boolUnitComposite_str_left : boolUnitComposite.str.left =
    ClovR.compRetraction typeFactorization boolUnitClovR (𝟙 Bool) (top_apply _) :=
  rfl

@[simp]
lemma boolUnitComposite_str_right : boolUnitComposite.str.right = 𝟙 PUnit :=
  rfl

/-- The identity first factor forces the chosen retraction in this example to be the identity. -/
@[simp]
lemma boolUnitComposite_retractionMap : ClovR.retractionMap boolUnitComposite = 𝟙 Bool := by
  -- The identity first factor identifies the cloven equation with this two-step calculation.
  exact (Category.id_comp (ClovR.retractionMap boolUnitComposite)).symm.trans
    (ClovR.i_retractionMap boolUnitComposite)

@[simp]
lemma boolUnitComposite_forget_obj : (ClovR.forget typeFactorization).obj boolUnitComposite =
    Arrow.mk (𝟙 Bool ≫ boolUnitArrow.hom) :=
  rfl

@[simp]
lemma boolUnitCompositeHom_left : boolUnitCompositeHom.f.left = 𝟙 Bool :=
  rfl

@[simp]
lemma boolUnitCompositeHom_right : boolUnitCompositeHom.f.right = 𝟙 PUnit :=
  rfl

@[simp]
lemma boolUnitCompositeHom_forget : (ClovR.forget typeFactorization).map boolUnitCompositeHom =
    ClovR.compSquare typeFactorization boolUnitClovR (𝟙 Bool) :=
  rfl

/-- The first generic cloven-right equation specialized to the nonidentity composite. -/
lemma boolUnitComposite_i_retractionMap :
    typeFactorization.i.app boolUnitComposite.obj ≫
      ClovR.retractionMap boolUnitComposite = 𝟙 Bool :=
  ClovR.i_retractionMap boolUnitComposite

/-- The second generic cloven-right equation specialized to the nonidentity composite. -/
lemma boolUnitComposite_retractionMap_hom :
    ClovR.retractionMap boolUnitComposite ≫ boolUnitComposite.obj.hom =
      typeFactorization.p.app boolUnitComposite.obj :=
  ClovR.retractionMap_hom boolUnitComposite

/-- The concrete `(𝟙, 𝟙)` square is compatible with the two retractions. -/
lemma boolUnitCompositeHom_naturality :
    typeFactorization.Z.map boolUnitCompositeHom.f ≫
        ClovR.retractionMap boolUnitClovR =
      ClovR.retractionMap boolUnitComposite ≫ boolUnitCompositeHom.f.left :=
  ClovR.retractionMap_naturality boolUnitCompositeHom
end CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovenRightChecks
