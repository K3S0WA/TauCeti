/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleFactorization
public import TauCeti.CategoryTheory.Endofunctor.Algebra.Limits
public import TauCeti.CategoryTheory.MorphismProperty.Cloven
public import TauCeti.CategoryTheory.Presentable.AccessibleLimits
public import TauCeti.CategoryTheory.Presentable.AdjointFunctorTheorems
public import TauCeti.CategoryTheory.Presentable.AlgebraAccessible
import Mathlib.CategoryTheory.Limits.Comma

/-!
# Accessible cloven right maps

For a functorial factorization with accessible middle-object functor on a locally presentable
category, the category `ClovR F` of pointed-algebra structures is locally presentable. Its
forgetful functor to arrows creates limits, hence is continuous, and the accessible right-adjoint
functor theorem applies. The existing pointed-algebra forgetful functor is an isofibration.

When the factorization realizes a weak factorization system `(L, R)`, the strict object image of
this forgetful functor is exactly `R.objectPropertyArrow`. A cloven object is a retract of its
second factor by its unit law. Conversely, a diagonal for the factorization square of an exact
arrow in `R` supplies its cloven retraction.

## Main results

* `CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovR.isLocallyPresentable`
* `CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovR.forget_isRightAdjoint`
* `CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovR.image_eq`
* `CategoryTheory.MorphismProperty.IsAccessibleWFS.clovR_package`

## References

* R. Garner, M. Kędziorek and E. Riehl, *Lifting accessible model structures*, Journal of Topology
  13 (2020), 59-76, Lemma 2.11.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}

namespace ClovR

variable (F : FunctorialFactorizationData L R)

/-- Cloven right maps form an accessible category when the middle-object functor is accessible. -/
lemma isAccessibleCategory [IsLocallyPresentable.{w} C] [F.Z.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (ClovR F) := by
  let _ : F.rFun.IsAccessible.{w} := F.rFun_isAccessible
  exact PointedEndofunctor.Algebra.isAccessibleCategory F.rFun F.point

/-- The cloven-right forgetful functor creates all small limits. -/
noncomputable instance forgetCreatesLimits (F : FunctorialFactorizationData L R) :
    CreatesLimitsOfSize.{w, w} (forget F) :=
  PointedEndofunctor.Algebra.forgetCreatesLimits

/-- The cloven-right forgetful functor creates all small limits over the arrow category. -/
noncomputable instance hasLimitsOfSize [IsLocallyPresentable.{w} C] :
    HasLimitsOfSize.{w, w} (ClovR F) := by
  let _ : HasLimitsOfSize.{w, w} (Arrow C) := ⟨fun _ _ ↦ inferInstance⟩
  exact hasLimits_of_hasLimits_createsLimits (forget F)

/-- Cloven right maps form a locally presentable category when the middle functor is accessible. -/
noncomputable instance isLocallyPresentable [IsLocallyPresentable.{w} C]
    [F.Z.IsAccessible.{w}] : IsLocallyPresentable.{w} (ClovR F) := by
  let _ : IsAccessibleCategory.{w} (ClovR F) := isAccessibleCategory F
  let _ : HasColimitsOfSize.{w, w} (ClovR F) :=
    IsAccessibleCategory.hasColimitsOfSize _
  obtain ⟨κ, hκ, h⟩ := IsAccessibleCategory.exists_cardinal.{w} (ClovR F)
  exact ⟨κ, hκ,
    { toHasCardinalFilteredGenerator := h.toHasCardinalFilteredGenerator
      toHasColimitsOfSize := inferInstance }⟩

/-- The forgetful functor from cloven right maps is a right adjoint for accessible `F.Z`. -/
noncomputable instance forget_isRightAdjoint [IsLocallyPresentable.{w} C]
    [F.Z.IsAccessible.{w}] : (forget F).IsRightAdjoint := by
  let _ : F.rFun.IsAccessible.{w} := F.rFun_isAccessible
  let _ : IsAccessibleCategory.{w} (ClovR F) := isAccessibleCategory F
  let _ : HasLimitsOfSize.{w, w} (Arrow C) := ⟨fun _ _ ↦ inferInstance⟩
  rw [Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits]
  exact ⟨PointedEndofunctor.Algebra.forget_isAccessible F.rFun F.point, inferInstance⟩

/-- The cloven-right forgetful functor is an isofibration. -/
instance forget_isIsofibration (F : FunctorialFactorizationData L R) :
    (forget F).IsIsofibration :=
  PointedEndofunctor.Algebra.isIsofibration_forget F.rFun F.point

/-- A cloven right map is a retract of its second factor, using its point and structure map. -/
def retractSecondFactor {F : FunctorialFactorizationData L R} (A : ClovR F) :
    RetractArrow A.obj.hom (F.p.app A.obj) where
  i := F.point.app A.obj
  r := A.str
  retract := A.unit

/-- The arrow underlying a cloven right map lies in the realized retract class. -/
lemma rightRetracts_obj {F : FunctorialFactorizationData L R} (A : ClovR F) :
    F.rightRetracts A.obj.hom :=
  F.rightRetracts_of_retract A.obj (retractSecondFactor A)

/-- In a WFS, the arrow underlying a cloven right map belongs to the right class. -/
lemma right_obj [IsWeakFactorizationSystem L R] {F : FunctorialFactorizationData L R}
    (A : ClovR F) : R A.obj.hom := by
  have h := rightRetracts_obj A
  rw [F.rightRetracts_eq_of_wfs] at h
  exact h

/-- The square whose diagonal supplies a cloven retraction for a right-class arrow. -/
theorem rightClassSelfSquare (F : FunctorialFactorizationData L R) (f : Arrow C) :
    CommSq (𝟙 f.left) (F.i.app f) f.hom (F.p.app f) :=
  ⟨(Category.id_comp _).trans (F.fac_app (f := f)).symm⟩

/-- The chosen diagonal of a right-class arrow against the first factor of its factorization. -/
noncomputable def rightClassLiftStruct [IsWeakFactorizationSystem L R]
    (F : FunctorialFactorizationData L R) (f : Arrow C) (hf : R f.hom) :
    (rightClassSelfSquare F f).LiftStruct :=
  ((hasLiftingProperty_of_wfs (F.i.app f) f.hom (F.hi f) hf).sq_hasLift
    (rightClassSelfSquare F f)).exists_lift.some

/-- The retraction selected by `rightClassLiftStruct`. -/
noncomputable def rightClassRetraction [IsWeakFactorizationSystem L R]
    (F : FunctorialFactorizationData L R) (f : Arrow C) (hf : R f.hom) :
    F.Z.obj f ⟶ f.left :=
  (rightClassLiftStruct F f hf).l

/-- The left triangle of the chosen right-class diagonal. -/
lemma i_rightClassRetraction [IsWeakFactorizationSystem L R]
    (F : FunctorialFactorizationData L R) (f : Arrow C) (hf : R f.hom) :
    F.i.app f ≫ rightClassRetraction F f hf = 𝟙 f.left :=
  (rightClassLiftStruct F f hf).fac_left

/-- The right triangle of the chosen right-class diagonal. -/
lemma rightClassRetraction_hom [IsWeakFactorizationSystem L R]
    (F : FunctorialFactorizationData L R) (f : Arrow C) (hf : R f.hom) :
    rightClassRetraction F f hf ≫ f.hom = F.p.app f :=
  (rightClassLiftStruct F f hf).fac_right

/-- A right-class arrow carries a cloven structure on that exact arrow, without transport. -/
noncomputable def ofRightClass [IsWeakFactorizationSystem L R]
    (F : FunctorialFactorizationData L R) (f : Arrow C) (hf : R f.hom) : ClovR F :=
  ofRetraction F f (rightClassRetraction F f hf)
    (i_rightClassRetraction F f hf) (rightClassRetraction_hom F f hf)

@[simp]
lemma ofRightClass_obj [IsWeakFactorizationSystem L R]
    (F : FunctorialFactorizationData L R) (f : Arrow C) (hf : R f.hom) :
    (ofRightClass F f hf).obj = f := rfl

@[simp]
lemma ofRightClass_retractionMap [IsWeakFactorizationSystem L R]
    (F : FunctorialFactorizationData L R) (f : Arrow C) (hf : R f.hom) :
    retractionMap (ofRightClass F f hf) = rightClassRetraction F f hf := rfl

/-- In a WFS, right-class arrows are exactly the strict objects of the cloven forgetful functor. -/
theorem right_iff_exists_forget_obj_eq [IsWeakFactorizationSystem L R]
    (F : FunctorialFactorizationData L R) (f : Arrow C) :
    R f.hom ↔ ∃ A : ClovR F, (forget F).obj A = f := by
  constructor
  · intro hf
    exact ⟨ofRightClass F f hf, ofRightClass_obj F f hf⟩
  · rintro ⟨A, rfl⟩
    exact right_obj A

/-- The strict object image of the cloven-right forgetful functor is exactly the right class. -/
theorem image_eq [IsWeakFactorizationSystem L R] (F : FunctorialFactorizationData L R) :
    ObjectProperty.ofObj (forget F).obj = R.objectPropertyArrow := by
  ext f
  simp only [ObjectProperty.ofObj_iff, objectPropertyArrow_iff]
  exact (right_iff_exists_forget_obj_eq F f).symm

end ClovR

end CategoryTheory.MorphismProperty.FunctorialFactorizationData

namespace CategoryTheory.MorphismProperty.IsAccessibleWFS

open CategoryTheory FunctorialFactorizationData

universe w v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}

/-- The complete cloven-right package for the chosen factorization of an accessible WFS. -/
theorem clovR_package (h : IsAccessibleWFS.{w} L R) :
    IsLocallyPresentable.{w} (ClovR h.functorialFactorizationData) ∧
      (ClovR.forget h.functorialFactorizationData).IsRightAdjoint ∧
      (ClovR.forget h.functorialFactorizationData).IsIsofibration ∧
      ObjectProperty.ofObj (ClovR.forget h.functorialFactorizationData).obj =
        R.objectPropertyArrow := by
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  let _ : IsWeakFactorizationSystem L R := h.isWeakFactorizationSystem
  let _ : h.functorialFactorizationData.Z.IsAccessible.{w} :=
    h.functorialFactorizationData_Z_isAccessible
  exact ⟨inferInstance, inferInstance, inferInstance,
    ClovR.image_eq h.functorialFactorizationData⟩

end CategoryTheory.MorphismProperty.IsAccessibleWFS
