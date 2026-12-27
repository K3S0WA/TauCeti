/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Cloven
public import TauCeti.CategoryTheory.Presentable.CoalgebraAccessible
public import TauCeti.CategoryTheory.Endofunctor.Coalgebra.Limits
public import TauCeti.CategoryTheory.Presentable.AdjointFunctorTheorems
public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleFactorization

/-!
# Accessible categories of cloven left maps

For a functorial factorization with an accessible middle-object functor on a locally presentable
category, the category of cloven left maps is locally presentable. Its forgetful functor creates
small colimits and hence is a left adjoint; it is an isofibration by the general copointed
coalgebra API. When the factorization belongs to a weak factorization system, its strict image is
precisely the left class. The reverse inclusion uses the retract argument in the form of a lift
against the second factor of the map itself.

## References

* R. Garner, M. Kędziorek and E. Riehl, *Lifting accessible model structures*, Lemma 2.11.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovL

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R)

/-- Cloven left maps form an accessible category when the middle-object functor is accessible. -/
instance isAccessibleCategory [IsAccessibleCategory.{w} C] [F.Z.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (ClovL F) := by
  let _ : F.lFun.IsAccessible.{w} := F.lFun_isAccessible
  exact CopointedEndofunctor.Coalgebra.isAccessibleCategory F.lFun F.copoint

/-- The forgetful functor from cloven left maps creates all small colimits. -/
instance forget_createsColimitsOfSize :
    CreatesColimitsOfSize.{w, w} (forget F) :=
  inferInstanceAs (CreatesColimitsOfSize.{w, w}
    (CopointedEndofunctor.Coalgebra.forget F.lFun F.copoint))

/-- The forgetful functor from cloven left maps is an isofibration. -/
instance forget_isIsofibration : (forget F).IsIsofibration :=
  inferInstanceAs (CopointedEndofunctor.Coalgebra.forget F.lFun F.copoint).IsIsofibration

/-- Cloven left maps have all small colimits when the base category is locally presentable. -/
instance hasColimitsOfSize [HasColimitsOfSize.{w, w} C] :
    HasColimitsOfSize.{w, w} (ClovL F) :=
  hasColimits_of_hasColimits_createsColimits (forget F)

/-- Cloven left maps form a locally presentable category when the middle functor is accessible. -/
instance isLocallyPresentable [IsLocallyPresentable.{w} C] [F.Z.IsAccessible.{w}] :
    IsLocallyPresentable.{w} (ClovL F) := by
  obtain ⟨κ, hκ, hC⟩ := IsAccessibleCategory.exists_cardinal.{w} (ClovL F)
  let _ : IsCardinalAccessibleCategory (ClovL F) κ := hC
  exact ⟨κ, hκ, { }⟩

/-- The forgetful functor from cloven left maps is a left adjoint. -/
instance forget_isLeftAdjoint [IsLocallyPresentable.{w} C] [F.Z.IsAccessible.{w}] :
    (forget F).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_preservesColimits (forget F)

/-- The underlying arrow of a cloven left map is a retract of its first factor. -/
def retractArrow (A : ClovL F) : RetractArrow A.obj.hom (F.i.app A.obj) where
  i := A.str
  r := F.copoint.app A.obj
  retract := A.counit

/-- The underlying arrow of a cloven left map belongs to the realized left retract class. -/
lemma leftRetracts (A : ClovL F) : F.leftRetracts A.obj.hom :=
  F.leftRetracts_of_retract A.obj (retractArrow F A)

/-- The cloven left structure on a map in the left class, obtained by the retract argument. -/
noncomputable def ofLeftClass [IsWeakFactorizationSystem L R] {X Y : C} (f : X ⟶ Y)
    (hf : L f) : ClovL F := by
  let f' := CategoryTheory.Arrow.mk f
  let _ : HasLiftingProperty f (F.p.app f') :=
    hasLiftingProperty_of_wfs _ _ hf (F.hp f')
  let sq : CommSq (F.i.app f') f (F.p.app f') (𝟙 Y) :=
    ⟨by simp [f', F.fac_app (f := f')]⟩
  exact ofSection F f' sq.lift sq.fac_left sq.fac_right

@[simp]
lemma ofLeftClass_obj [IsWeakFactorizationSystem L R] {X Y : C} (f : X ⟶ Y) (hf : L f) :
    (ofLeftClass F f hf).obj = CategoryTheory.Arrow.mk f := rfl

/-- An arrow is in the strict image of cloven left maps exactly when it belongs to the
left class. -/
lemma mem_image_iff [IsWeakFactorizationSystem L R] (f : Arrow C) :
    ObjectProperty.ofObj (forget F).obj f ↔ L f.hom := by
  constructor
  · intro hf
    obtain ⟨A, rfl⟩ := (ObjectProperty.ofObj_iff _ _).mp hf
    exact Eq.mp (congrArg (fun W : MorphismProperty C ↦ W ((forget F).obj A).hom)
      F.leftRetracts_eq_of_wfs) (leftRetracts F A)
  · intro hf
    exact (ObjectProperty.ofObj_iff _ _).mpr ⟨ofLeftClass F f.hom hf, rfl⟩

/-- The strict image of the forgetful functor from cloven left maps is exactly the left class. -/
theorem image_forget [IsWeakFactorizationSystem L R] :
    ObjectProperty.ofObj (forget F).obj = L.objectPropertyArrow := by
  ext f
  exact mem_image_iff F f

end CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovL
