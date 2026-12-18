/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.RightGenerated

/-!
# Checks for right-lifted generating families

The concrete example is the empty-to-singleton family on `Type 0`, mapped along the identity
adjunction. The unique map `Bool ⟶ PUnit` is in the generated right class but not its left class.
The named small-object factorization is also evaluated on this arrow.
-/

public section

namespace CategoryTheory.MorphismProperty.RightGeneratedChecks

open CategoryTheory

universe w vM vC uM uC

section Generic

variable {M : Type uM} [Category.{vM} M] {C : Type uC} [Category.{vC} C]

/-- Ordinary-import check of the exact right-class identity. -/
example (I : MorphismProperty M) {F : M ⥤ C} {U : C ⥤ M} (adj : F ⊣ U) :
    I.rlp.inverseImage U = (I.map F).rlp :=
  rightGenerated_rlp I adj

/-- Ordinary-import check of the named factorization's exact generated classes. -/
noncomputable example [IsLocallyPresentable.{w} M] [IsLocallyPresentable.{w} C]
    (I : MorphismProperty M) [I.IsSmall.{w}] {F : M ⥤ C} {U : C ⥤ M} (adj : F ⊣ U) :
    FunctorialFactorizationData (I.map F).rlp.llp (I.map F).rlp :=
  rightGeneratedFactorizationData I adj

/-- Ordinary-import check of the generated weak factorization system. -/
example [IsLocallyPresentable.{w} M] [IsLocallyPresentable.{w} C]
    (I : MorphismProperty M) [I.IsSmall.{w}] {F : M ⥤ C} {U : C ⥤ M} (adj : F ⊣ U) :
    IsWeakFactorizationSystem (I.map F).rlp.llp (I.map F).rlp :=
  isWeakFactorizationSystem_rightGenerated I adj

/-- Ordinary-import check of the same WFS on the right-lifted pair. -/
example [IsLocallyPresentable.{w} M] [IsLocallyPresentable.{w} C]
    (I : MorphismProperty M) [I.IsSmall.{w}] {F : M ⥤ C} {U : C ⥤ M} (adj : F ⊣ U) :
    IsWeakFactorizationSystem ((I.rlp.inverseImage U).llp) (I.rlp.inverseImage U) :=
  isWeakFactorizationSystem_rightLifted_of_isSmall I adj

end Generic

/-- The explicit empty-to-singleton family used in the checks. Its exposed `ofHoms` body gives
both the smallness instance and direct introduction and elimination of generator membership. -/
@[expose]
def typeGenerator : MorphismProperty (Type 0) :=
  ofHoms (X := fun _ : PUnit.{1} ↦ PEmpty.{1})
    (Y := fun _ : PUnit.{1} ↦ PUnit.{1})
    (fun _ : PUnit.{1} ↦ ↾fun (_ : PEmpty.{1}) ↦ (PUnit.unit : PUnit.{1}))

local instance typeGenerator_isSmall : typeGenerator.IsSmall.{0} := by
  unfold typeGenerator
  infer_instance

/-- The nonidentity function from `Bool` to `PUnit`. -/
@[expose]
def boolUnit : Bool ⟶ PUnit :=
  ↾fun _ ↦ PUnit.unit

/-- The function underlying `boolUnit` computes to the unique point. -/
@[simp]
lemma boolUnit_apply (b : Bool) : boolUnit b = PUnit.unit := rfl

/-- The identity adjunction has the exact right-class identity for `typeGenerator`. -/
theorem type_rightGenerated_rlp :
    typeGenerator.rlp.inverseImage (𝟭 (Type 0)) =
      (typeGenerator.map (𝟭 (Type 0))).rlp :=
  rightGenerated_rlp typeGenerator Adjunction.id

/-- The right-lifted pair and the mapped-generated pair are equal with no reordering. -/
theorem type_rightGeneratedPair_eq :
    rightLiftedPair typeGenerator.rlp (𝟭 (Type 0)) =
      ((typeGenerator.map (𝟭 (Type 0))).rlp.llp,
        (typeGenerator.map (𝟭 (Type 0))).rlp) :=
  rightGeneratedPair_eq typeGenerator Adjunction.id

/-- The mapped family is definitionally the displayed isomorphism closure, not the strict image. -/
theorem type_map_eq_isoClosure_strictMap :
    typeGenerator.map (𝟭 (Type 0)) =
      (typeGenerator.strictMap (𝟭 (Type 0))).isoClosure :=
  map_eq_isoClosure _ _

/-- Smallness used by the small object argument is smallness of the strict image. -/
theorem type_strictMap_isSmall : (typeGenerator.strictMap (𝟭 (Type 0))).IsSmall.{0} :=
  inferInstance

/-- The concrete generated pair is a weak factorization system. -/
theorem type_isWeakFactorizationSystem_rightGenerated :
    IsWeakFactorizationSystem (typeGenerator.map (𝟭 (Type 0))).rlp.llp
      (typeGenerator.map (𝟭 (Type 0))).rlp :=
  isWeakFactorizationSystem_rightGenerated typeGenerator Adjunction.id

/-- The concrete right-lifted pair is a weak factorization system. -/
theorem type_isWeakFactorizationSystem_rightLifted :
    IsWeakFactorizationSystem
      ((typeGenerator.rlp.inverseImage (𝟭 (Type 0))).llp)
      (typeGenerator.rlp.inverseImage (𝟭 (Type 0))) :=
  isWeakFactorizationSystem_rightLifted_of_isSmall typeGenerator Adjunction.id

/-- `Bool ⟶ PUnit` lifts on the right against the empty-to-singleton generator. -/
theorem boolUnit_mem_right : (typeGenerator.map (𝟭 (Type 0))).rlp boolUnit := by
  rw [← type_rightGenerated_rlp]
  change typeGenerator.rlp boolUnit
  intro X Y i hi
  obtain ⟨j⟩ := hi
  cases j
  refine ⟨fun {a b} sq ↦ ⟨⟨{
    l := ↾fun _ : PUnit ↦ false
    fac_left := by
      ext x
      exact PEmpty.elim x
    fac_right := by
      ext x }⟩⟩⟩

/-- `Bool ⟶ PUnit` is not in the generated left class: together with its right-class membership,
left-class membership would make it an isomorphism, contradicting `false ≠ true`. -/
theorem boolUnit_not_mem_left : ¬ (typeGenerator.map (𝟭 (Type 0))).rlp.llp boolUnit := by
  intro h
  let _ : HasLiftingProperty boolUnit boolUnit := h _ boolUnit_mem_right
  let sq : CommSq (𝟙 Bool) boolUnit boolUnit (𝟙 PUnit) := ⟨by simp⟩
  have hiso : IsIso boolUnit := ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩
  have hb : Function.Bijective (fun _ : Bool ↦ PUnit.unit) :=
    (bijective_iff_isIso_ofHom _).2 hiso
  have hfalse_true : (false : Bool) = true := hb.injective rfl
  cases hfalse_true

/-- The named generated factorization for the concrete empty-to-singleton family. -/
@[expose]
noncomputable def typeRightGeneratedFactorizationData :
    FunctorialFactorizationData (typeGenerator.map (𝟭 (Type 0))).rlp.llp
      (typeGenerator.map (𝟭 (Type 0))).rlp :=
  rightGeneratedFactorizationData typeGenerator Adjunction.id

/-- Its factorization of the nonidentity `Bool ⟶ PUnit` arrow. -/
@[expose]
noncomputable def boolUnitFactorization :=
  typeRightGeneratedFactorizationData.factorizationData boolUnit

/-- The concrete middle object is computed by the strict-image small-object factorization. -/
theorem boolUnitFactorization_Z :
    boolUnitFactorization.Z =
      (llpRlpFactorizationData (typeGenerator.strictMap (𝟭 (Type 0)))).Z.obj
        (Arrow.mk boolUnit) :=
  rfl

/-- The concrete first factor is computed by the strict-image small-object factorization. -/
theorem boolUnitFactorization_i :
    boolUnitFactorization.i =
      (llpRlpFactorizationData (typeGenerator.strictMap (𝟭 (Type 0)))).i.app
        (Arrow.mk boolUnit) :=
  rfl

/-- The concrete second factor is computed by the strict-image small-object factorization. -/
theorem boolUnitFactorization_p :
    boolUnitFactorization.p =
      (llpRlpFactorizationData (typeGenerator.strictMap (𝟭 (Type 0)))).p.app
        (Arrow.mk boolUnit) :=
  rfl

/-- The named factors compose to `boolUnit`. -/
theorem boolUnitFactorization_fac :
    boolUnitFactorization.i ≫ boolUnitFactorization.p = boolUnit :=
  boolUnitFactorization.fac

/-- The named first factor lies in the mapped-generated left class. -/
theorem boolUnitFactorization_hi :
    (typeGenerator.map (𝟭 (Type 0))).rlp.llp boolUnitFactorization.i :=
  boolUnitFactorization.hi

/-- The named second factor lies in the mapped-generated right class. -/
theorem boolUnitFactorization_hp :
    (typeGenerator.map (𝟭 (Type 0))).rlp boolUnitFactorization.p :=
  boolUnitFactorization.hp

end CategoryTheory.MorphismProperty.RightGeneratedChecks
