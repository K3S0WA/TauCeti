/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Counterexample

/-! # Ordinary downstream checks of the realization API -/

public section

universe v u

namespace WFS312DirectArrows.Examples

open CategoryTheory CategoryTheory.MorphismProperty
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

/-- Identity-left factorization realizes a WFS on every category. -/
theorem isWeakFactorizationSystem_realized_topIdentityLeft {C : Type u} [Category.{v} C] :
    IsWeakFactorizationSystem (topIdentityLeft (C := C)).leftRetracts
      (topIdentityLeft (C := C)).rightRetracts :=
  isWeakFactorizationSystem_realized_of_cloven _
    hasFirstFactorCoalgebra_topIdentityLeft hasSecondFactorAlgebra_topIdentityLeft

/-- Every map is a second factor of identity-left factorization. -/
theorem rightRetracts_topIdentityLeft {C : Type u} [Category.{v} C] :
    (topIdentityLeft (C := C)).rightRetracts = ⊤ := by
  apply le_antisymm
  · intro X Y r _
    trivial
  · intro X Y r _
    exact (topIdentityLeft (C := C)).secondFactor_mem_rightRetracts (Arrow.mk r)

/-- The left maps realized by identity-left factorization are precisely the isomorphisms. -/
theorem leftRetracts_topIdentityLeft {C : Type u} [Category.{v} C] :
    (topIdentityLeft (C := C)).leftRetracts = isomorphisms C := by
  apply le_antisymm
  · intro X Y l hl
    obtain ⟨f, ⟨hf⟩⟩ := hl
    change IsIso l
    apply MorphismProperty.of_retract hf
    change IsIso (𝟙 f.left)
    infer_instance
  · intro X Y l hl
    change IsIso l at hl
    let _ := hl
    refine ⟨Arrow.mk (𝟙 Y), ⟨?_⟩⟩
    exact
      { i := Arrow.homMk l (𝟙 Y) (by simp [topIdentityLeft])
        r := Arrow.homMk (inv l) (𝟙 Y) (by simp [topIdentityLeft])
        retract := by
          ext
          · exact IsIso.hom_inv_id l
          · exact Category.comp_id _ }

/-- The concrete nontrivial WFS on types obtained from the realization equivalence. -/
theorem isWeakFactorizationSystem_isomorphisms_top_type :
    IsWeakFactorizationSystem (isomorphisms (Type 0)) ⊤ := by
  simpa only [leftRetracts_topIdentityLeft, rightRetracts_topIdentityLeft] using
    isWeakFactorizationSystem_realized_topIdentityLeft (C := Type 0)

/-- A genuine non-isomorphic map used for visible first- and second-factor computations. -/
@[expose]
def boolToPUnit : Arrow (Type 0) :=
  Arrow.mk (↾fun _ : Bool ↦ PUnit.unit)

example : ((topIdentityLeft (C := Type 0)).lFun.obj boolToPUnit).left = Bool := rfl

example : ((topIdentityLeft (C := Type 0)).lFun.obj boolToPUnit).right = Bool := rfl

example : ((topIdentityLeft (C := Type 0)).lFun.obj boolToPUnit).hom = 𝟙 Bool := rfl

example : ((topIdentityLeft (C := Type 0)).rFun.obj boolToPUnit).left = Bool := rfl

example : ((topIdentityLeft (C := Type 0)).rFun.obj boolToPUnit).right = PUnit := rfl

example : ((topIdentityLeft (C := Type 0)).rFun.obj boolToPUnit).hom = boolToPUnit.hom := rfl

/-- The principal equivalence applies to the non-vacuous concrete identity-left example. -/
example :
    HasFirstFactorCoalgebra (topIdentityLeft (C := Type 0)) ∧
      HasSecondFactorAlgebra (topIdentityLeft (C := Type 0)) :=
  (isWeakFactorizationSystem_realized_iff _).mp
    isWeakFactorizationSystem_realized_topIdentityLeft

/-- The named lift-based constructor gives a faithful witness for the visible first factor. -/
noncomputable example :
    ∃ A : CopointedEndofunctor.Coalgebra (topIdentityLeft (C := Type 0)).lFun
      (topIdentityLeft (C := Type 0)).copoint,
        A.obj = (topIdentityLeft (C := Type 0)).lFun.obj boolToPUnit := by
  let F := topIdentityLeft (C := Type 0)
  have h := isWeakFactorizationSystem_realized_topIdentityLeft (C := Type 0)
  have hlift : HasLiftingProperty (F.i.app boolToPUnit) (F.p.app (F.lFun.obj boolToPUnit)) :=
    (h.llp.symm ▸ F.firstFactor_mem_leftRetracts boolToPUnit) _
      (F.secondFactor_mem_rightRetracts (F.lFun.obj boolToPUnit))
  exact ⟨firstFactorCoalgebraOfLift F boolToPUnit hlift,
    firstFactorCoalgebraOfLift_obj F boolToPUnit hlift⟩

/-- The direct lifting theorem is available from this ordinary import as well. -/
example : HasLiftingProperty ((topIdentityLeft (C := Type 0)).i.app boolToPUnit)
    ((topIdentityLeft (C := Type 0)).p.app boolToPUnit) :=
  hasLiftingProperty_first_second _ hasFirstFactorCoalgebra_topIdentityLeft
    hasSecondFactorAlgebra_topIdentityLeft _ _

end WFS312DirectArrows.Examples
