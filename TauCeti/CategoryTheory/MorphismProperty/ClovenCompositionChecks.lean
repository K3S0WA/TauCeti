/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.ClovenComposition
public import TauCeti.CategoryTheory.MorphismProperty.ClovenChecks

/-!
# Concrete checks for composition with a cloven left map

For identity-left factorization, composing the cloven identity on `Bool` with itself gives the
identity section. The induced cloven morphism has identity left and right components. Both cloven
section equations are checked on this explicit composite.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovenChecks

open CategoryTheory

section GenericChecks

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R) [IsWeakFactorizationSystem L R]
  (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y) (hg : L g)

/-- An ordinary-import check of the composite's exact underlying arrow. -/
example : (ClovL.compClovL F A g hg).obj = Arrow.mk (A.obj.hom ≫ g) :=
  ClovL.compClovL_obj F A g hg

/-- An ordinary-import check of the chosen diagonal stored in the cloven structure. -/
example : ClovL.sectionMap (ClovL.compClovL F A g hg) = ClovL.compSection F A g hg :=
  ClovL.compClovL_sectionMap F A g hg

/-- An ordinary-import check of the chosen `LiftStruct` computation. -/
example : (ClovL.compLiftStruct F A g hg).l = ClovL.compSection F A g hg :=
  ClovL.compLiftStruct_l F A g hg

/-- The first generic cloven equation, expressed directly with the composite arrow. -/
example : (A.obj.hom ≫ g) ≫ ClovL.compSection F A g hg =
    F.i.app (Arrow.mk (A.obj.hom ≫ g)) :=
  ClovL.hom_compSection F A g hg

/-- The second generic cloven equation, expressed directly with the composite's second factor. -/
example : ClovL.compSection F A g hg ≫ F.p.app (Arrow.mk (A.obj.hom ≫ g)) = 𝟙 Y :=
  ClovL.compSection_p F A g hg

/-- An ordinary-import check of the underlying morphism and section naturality. -/
example : ClovL.sectionMap A ≫ F.Z.map (ClovL.compClovLMor F A g hg).f =
    (ClovL.compClovLMor F A g hg).f.right ≫
      ClovL.sectionMap (ClovL.compClovL F A g hg) :=
  ClovL.sectionMap_naturality (ClovL.compClovLMor F A g hg)

end GenericChecks

/-- The identity-left factorization presents the isomorphism/top weak factorization system. -/
local instance : IsWeakFactorizationSystem (isomorphisms (Type 0)) ⊤ :=
  isWeakFactorizationSystem_isomorphisms_top

/-- The identity on `Bool` belongs to the isomorphism class. -/
lemma boolIdentity_isomorphisms : isomorphisms (Type 0) (𝟙 Bool) := by
  -- Membership in the isomorphism class is definitionally the `IsIso` class.
  exact (inferInstance : IsIso (𝟙 Bool))

/-- The composite of the explicit cloven identity on `Bool` with the identity map. -/
noncomputable def boolIdentityCompClovL : ClovL typeFactorization :=
  ClovL.compClovL typeFactorization boolIdentityClovL (𝟙 Bool) boolIdentity_isomorphisms

/-- The cloven morphism `(𝟙, 𝟙)` to the explicit composite on `Bool`. -/
noncomputable def boolIdentityCompClovLMor : boolIdentityClovL ⟶ boolIdentityCompClovL :=
  ClovL.compClovLMor typeFactorization boolIdentityClovL (𝟙 Bool) boolIdentity_isomorphisms

@[simp]
lemma boolIdentityCompClovL_obj : boolIdentityCompClovL.obj =
    Arrow.mk (boolIdentityArrow.hom ≫ 𝟙 Bool) :=
  rfl

@[simp]
lemma boolIdentityCompClovL_str_left : boolIdentityCompClovL.str.left = 𝟙 Bool :=
  rfl

/-- The chosen section is the identity because its retraction is the identity second factor. -/
@[simp]
lemma boolIdentityCompClovL_sectionMap : ClovL.sectionMap boolIdentityCompClovL = 𝟙 Bool := by
  -- The section stored by `compClovL` is definitionally the chosen diagonal.
  change (ClovL.compSection typeFactorization boolIdentityClovL (𝟙 Bool)
    boolIdentity_isomorphisms : Bool ⟶ Bool) = 𝟙 Bool
  have h := ClovL.compSection_p typeFactorization boolIdentityClovL (𝟙 Bool)
    boolIdentity_isomorphisms
  -- The identity-left second factor of the displayed identity composite is the identity.
  change ClovL.compSection typeFactorization boolIdentityClovL (𝟙 Bool)
    boolIdentity_isomorphisms ≫ 𝟙 Bool = 𝟙 Bool at h
  exact (Category.comp_id (ClovL.compSection typeFactorization boolIdentityClovL (𝟙 Bool)
    boolIdentity_isomorphisms : Bool ⟶ Bool)).symm.trans h

@[simp]
lemma boolIdentityCompClovL_str_right : boolIdentityCompClovL.str.right = 𝟙 Bool :=
  boolIdentityCompClovL_sectionMap

@[simp]
lemma boolIdentityCompClovL_forget_obj : (ClovL.forget typeFactorization).obj
    boolIdentityCompClovL = Arrow.mk (boolIdentityArrow.hom ≫ 𝟙 Bool) :=
  rfl

@[simp]
lemma boolIdentityCompClovLMor_f : boolIdentityCompClovLMor.f =
    ClovL.compSquare boolIdentityClovL (𝟙 Bool) :=
  rfl

@[simp]
lemma boolIdentityCompClovLMor_left : boolIdentityCompClovLMor.f.left = 𝟙 Bool :=
  rfl

@[simp]
lemma boolIdentityCompClovLMor_right : boolIdentityCompClovLMor.f.right = 𝟙 Bool :=
  rfl

@[simp]
lemma boolIdentityCompClovLMor_forget : (ClovL.forget typeFactorization).map
    boolIdentityCompClovLMor = ClovL.compSquare boolIdentityClovL (𝟙 Bool) :=
  rfl

/-- The composite arrow followed by its computed section is the identity first factor. -/
example : boolIdentityCompClovL.obj.hom ≫ ClovL.sectionMap boolIdentityCompClovL =
    typeFactorization.i.app boolIdentityCompClovL.obj :=
  ClovL.hom_sectionMap boolIdentityCompClovL

/-- The computed section is a section of the explicit composite's second factor. -/
example : ClovL.sectionMap boolIdentityCompClovL ≫
    typeFactorization.p.app boolIdentityCompClovL.obj = 𝟙 Bool :=
  ClovL.sectionMap_p boolIdentityCompClovL

/-- The induced explicit square satisfies cloven-section naturality. -/
example : ClovL.sectionMap boolIdentityClovL ≫
    typeFactorization.Z.map boolIdentityCompClovLMor.f =
      boolIdentityCompClovLMor.f.right ≫ ClovL.sectionMap boolIdentityCompClovL :=
  ClovL.sectionMap_naturality boolIdentityCompClovLMor

#print axioms ClovL.compSquare
#print axioms ClovL.compSquare_left
#print axioms ClovL.compSquare_right
#print axioms ClovL.compLiftSquare
#print axioms ClovL.compLiftStruct
#print axioms ClovL.compSection
#print axioms ClovL.compLiftStruct_l
#print axioms ClovL.g_compSection
#print axioms ClovL.compSection_p
#print axioms ClovL.hom_compSection
#print axioms ClovL.compClovL
#print axioms ClovL.compClovL_obj
#print axioms ClovL.compClovL_str_left
#print axioms ClovL.compClovL_str_right
#print axioms ClovL.compClovL_sectionMap
#print axioms ClovL.compClovL_forget_obj
#print axioms ClovL.compClovLMor
#print axioms ClovL.compClovLMor_f
#print axioms ClovL.compClovLMor_left
#print axioms ClovL.compClovLMor_right
#print axioms ClovL.compClovLMor_forget
#print axioms boolIdentity_isomorphisms
#print axioms boolIdentityCompClovL
#print axioms boolIdentityCompClovL_obj
#print axioms boolIdentityCompClovL_str_left
#print axioms boolIdentityCompClovL_sectionMap
#print axioms boolIdentityCompClovL_str_right
#print axioms boolIdentityCompClovL_forget_obj
#print axioms boolIdentityCompClovLMor
#print axioms boolIdentityCompClovLMor_f
#print axioms boolIdentityCompClovLMor_left
#print axioms boolIdentityCompClovLMor_right
#print axioms boolIdentityCompClovLMor_forget

end CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovenChecks
