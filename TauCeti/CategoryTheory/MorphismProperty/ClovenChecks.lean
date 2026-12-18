/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Cloven
public import TauCeti.CategoryTheory.MorphismProperty.Accessible

/-!
# Concrete checks for cloven maps

For the identity-left factorization `f = 𝟙 ≫ f`, every isomorphism has the left cloven
structure given by its inverse, and every morphism has the right cloven structure given by the
identity retraction. The nonidentity map `Bool ⟶ PUnit` has no left cloven structure: composing
it with any map back to `Bool` cannot be the identity at both booleans. The same map does have
the canonical right cloven structure, and its lift against the left cloven identity on `Bool`
is computed explicitly.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovenChecks

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

/-- For identity-left factorization, an inverse supplies a left cloven structure. -/
noncomputable def identityLeftClovL {X Y : C} (f : X ⟶ Y) [IsIso f] :
    ClovL (isomorphismsTopFactorizationData (C := C)) :=
  ClovL.ofSection (isomorphismsTopFactorizationData (C := C)) (Arrow.mk f)
    (CategoryTheory.inv f (I := ‹IsIso f›)) (by simp) (by simp)

/-- For identity-left factorization, the identity on the source supplies a right cloven
structure on every arrow. -/
def identityLeftClovR (f : Arrow C) :
    ClovR (isomorphismsTopFactorizationData (C := C)) :=
  ClovR.ofRetraction _ f (𝟙 f.left) (by simp) (by simp)

@[simp]
lemma identityLeftClovL_sectionMap {X Y : C} (f : X ⟶ Y) [IsIso f] :
    ClovL.sectionMap (identityLeftClovL f) = inv f :=
  rfl

@[simp]
lemma identityLeftClovL_obj {X Y : C} (f : X ⟶ Y) [IsIso f] :
    (identityLeftClovL f).obj = Arrow.mk f :=
  rfl

@[simp]
lemma identityLeftClovR_retractionMap (f : Arrow C) :
    ClovR.retractionMap (identityLeftClovR f) = 𝟙 f.left :=
  rfl

@[simp]
lemma identityLeftClovR_obj (f : Arrow C) :
    (identityLeftClovR f).obj = f :=
  rfl

/-- The identity-left factorization on `Type 0`. -/
abbrev typeFactorization :=
  isomorphismsTopFactorizationData (C := Type 0)

/-- The identity arrow on `Bool`. -/
abbrev boolIdentityArrow : Arrow (Type 0) :=
  Arrow.mk (𝟙 Bool)

/-- The nonidentity map from `Bool` to `PUnit`, as an arrow. -/
abbrev boolUnitArrow : Arrow (Type 0) :=
  AccessibleWFSChecks.boolUnitArrow

/-- The left cloven identity on `Bool`, with section `𝟙 Bool`. -/
def boolIdentityClovL : ClovL typeFactorization :=
  ClovL.ofSection typeFactorization boolIdentityArrow (𝟙 Bool) (by simp) (by simp)

/-- The right cloven structure on the nonidentity `Bool ⟶ PUnit`, with retraction `𝟙 Bool`. -/
def boolUnitClovR : ClovR typeFactorization :=
  identityLeftClovR boolUnitArrow

/-- No map `PUnit ⟶ Bool` can supply both cloven-left equations for `Bool ⟶ PUnit`. -/
theorem boolUnit_not_clovenL : ¬ ∃ s : PUnit ⟶ Bool,
    (boolUnitArrow.hom ≫ s = typeFactorization.i.app boolUnitArrow) ∧
      (s ≫ typeFactorization.p.app boolUnitArrow = 𝟙 PUnit) := by
  rintro ⟨s, hs, -⟩
  have h : boolUnitArrow.hom ≫ s = 𝟙 Bool := hs
  have hfalse := congrArg (fun k : Bool ⟶ Bool ↦ k false) h
  have htrue := congrArg (fun k : Bool ⟶ Bool ↦ k true) h
  -- Evaluating composition exposes the same `s PUnit.unit` at the two distinct booleans.
  simp only [types_comp_apply, types_id_apply, boolUnitArrow,
    AccessibleWFSChecks.boolUnitArrow, Arrow.mk_hom, TypeCat.ofHom_apply] at hfalse htrue
  exact Bool.noConfusion (hfalse.symm.trans htrue)

@[simp]
lemma boolIdentityClovL_obj : boolIdentityClovL.obj = boolIdentityArrow :=
  rfl

@[simp]
lemma boolIdentityClovL_str_left : boolIdentityClovL.str.left = 𝟙 Bool :=
  rfl

@[simp]
lemma boolIdentityClovL_str_right : boolIdentityClovL.str.right = 𝟙 Bool :=
  rfl

@[simp]
lemma boolIdentityClovL_forget_obj : (ClovL.forget typeFactorization).obj boolIdentityClovL =
    boolIdentityArrow :=
  rfl

/-- Both roadmap equations for the explicit left cloven identity. -/
example : boolIdentityArrow.hom ≫ ClovL.sectionMap boolIdentityClovL =
    typeFactorization.i.app boolIdentityArrow :=
  ClovL.hom_sectionMap boolIdentityClovL

example : ClovL.sectionMap boolIdentityClovL ≫ typeFactorization.p.app boolIdentityArrow =
    𝟙 Bool :=
  ClovL.sectionMap_p boolIdentityClovL

@[simp]
lemma boolUnitClovR_obj : boolUnitClovR.obj = boolUnitArrow :=
  rfl

@[simp]
lemma boolUnitClovR_str_left : boolUnitClovR.str.left = 𝟙 Bool :=
  rfl

@[simp]
lemma boolUnitClovR_str_right : boolUnitClovR.str.right = 𝟙 PUnit :=
  rfl

@[simp]
lemma boolUnitClovR_retractionMap : ClovR.retractionMap boolUnitClovR = 𝟙 Bool :=
  rfl

@[simp]
lemma boolUnitClovR_forget_obj : (ClovR.forget typeFactorization).obj boolUnitClovR =
    boolUnitArrow :=
  rfl

/-- The explicit right retraction is a retraction of the identity first factor. -/
example : typeFactorization.i.app boolUnitArrow ≫ ClovR.retractionMap boolUnitClovR =
    𝟙 Bool :=
  ClovR.i_retractionMap boolUnitClovR

/-- The explicit right retraction computes the original map as the second factor. -/
example : ClovR.retractionMap boolUnitClovR ≫ boolUnitArrow.hom =
    typeFactorization.p.app boolUnitArrow :=
  ClovR.retractionMap_hom boolUnitClovR

/-- A cloven-left identity endomorphism built through the public square constructor. -/
def boolIdentityClovLHom : boolIdentityClovL ⟶ boolIdentityClovL :=
  ClovL.homMk ((ClovL.forget typeFactorization).map (𝟙 boolIdentityClovL))
    (ClovL.sectionMap_naturality (𝟙 boolIdentityClovL))

@[simp]
lemma boolIdentityClovLHom_f : boolIdentityClovLHom.f =
    (ClovL.forget typeFactorization).map (𝟙 boolIdentityClovL) :=
  rfl

@[simp]
lemma boolIdentityClovLHom_forget : (ClovL.forget typeFactorization).map boolIdentityClovLHom =
    (ClovL.forget typeFactorization).map (𝟙 boolIdentityClovL) :=
  rfl

/-- A cloven-right identity endomorphism built through the public square constructor. -/
def boolUnitClovRHom : boolUnitClovR ⟶ boolUnitClovR :=
  ClovR.homMk ((ClovR.forget typeFactorization).map (𝟙 boolUnitClovR))
    (ClovR.retractionMap_naturality (𝟙 boolUnitClovR))

@[simp]
lemma boolUnitClovRHom_f : boolUnitClovRHom.f =
    (ClovR.forget typeFactorization).map (𝟙 boolUnitClovR) :=
  rfl

@[simp]
lemma boolUnitClovRHom_forget : (ClovR.forget typeFactorization).map boolUnitClovRHom =
    (ClovR.forget typeFactorization).map (𝟙 boolUnitClovR) :=
  rfl

/-- The square from the identity on `Bool` to the constant map to `PUnit`. Its type uses the
exact stored objects so that no transport is needed by the canonical lift API. -/
def boolIdentityToBoolUnit : boolIdentityClovL.obj ⟶ boolUnitClovR.obj :=
  Arrow.homMk (𝟙 Bool) boolUnitArrow.hom rfl

@[simp]
lemma boolIdentityToBoolUnit_left : boolIdentityToBoolUnit.left = 𝟙 Bool :=
  rfl

@[simp]
lemma boolIdentityToBoolUnit_right : boolIdentityToBoolUnit.right = boolUnitArrow.hom :=
  rfl

/-- The canonical lift between the two explicit cloven objects. -/
def boolUnitClovenLift : Arrow.LiftStruct boolIdentityToBoolUnit :=
  clovenLift typeFactorization boolIdentityClovL boolUnitClovR boolIdentityToBoolUnit

/-- The underlying map of the explicit canonical lift is the identity on `Bool`. -/
@[simp]
lemma boolUnitClovenLift_l : boolUnitClovenLift.l = 𝟙 Bool := by
  -- Expose the canonical lift itself before rewriting with its public computation lemma.
  change (clovenLift typeFactorization boolIdentityClovL boolUnitClovR
    boolIdentityToBoolUnit).l = 𝟙 Bool
  rw [clovenLift_l]
  -- Reduce the identity structures and the source projection on the explicit square.
  change 𝟙 Bool ≫ 𝟙 Bool ≫ 𝟙 Bool = 𝟙 Bool
  simp only [Category.comp_id]

/-- The left triangle of the explicit canonical lift. -/
example : boolIdentityArrow.hom ≫ boolUnitClovenLift.l = boolIdentityToBoolUnit.left :=
  clovenLift_fac_left typeFactorization boolIdentityClovL boolUnitClovR boolIdentityToBoolUnit

/-- The right triangle of the explicit canonical lift. -/
example : boolUnitClovenLift.l ≫ boolUnitArrow.hom = boolIdentityToBoolUnit.right :=
  clovenLift_fac_right typeFactorization boolIdentityClovL boolUnitClovR boolIdentityToBoolUnit

/-- The explicit pair has the expected lifting property, without a section of `q`. -/
example : HasLiftingProperty boolIdentityArrow.hom boolUnitArrow.hom :=
  hasLiftingProperty_cloven typeFactorization boolIdentityClovL boolUnitClovR

end CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovenChecks
