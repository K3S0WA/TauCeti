/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleDiagram
public import TauCeti.AlgebraicTopology.ModelCategory.QuillenBifunctor
public import TauCeti.CategoryTheory.Limits.Shapes.Coend.Tensor

/-!
# The functor tensor product as a left Quillen bifunctor

The coend tensor product of a contravariant diagram and a covariant diagram is a left Quillen
bifunctor when the first diagram category carries the accessible projective model structure and
the second carries the accessible injective model structure. The proof transposes each
pushout-product lifting problem through the parametrized adjunction in the covariant variable.

## Main results

* `HomotopicalAlgebra.isLeftQuillenBifunctor_coendTensor` is the left-Quillen theorem for the
  named construction `CategoryTheory.Functor.coendTensor`.

## References

* J. Lurie, *Higher topos theory*, Remark A.2.9.27.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type w} [SmallCategory D]
  {C₁ : Type u₁} [Category.{v₁} C₁] [ModelCategory C₁] [IsAccessibleModel.{w} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [ModelCategory C₂] [IsAccessibleModel.{w} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [ModelCategory C₃] [HasColimitsOfSize.{w, w} C₃]

/-- Every objectwise bifunctor over the small index category has a coend. -/
local instance hasCoend_for_functorTensor (K : Dᵒᵖ ⥤ D ⥤ C₃) : HasCoend K :=
  hasCoend_of_essentiallySmall K

/-- The coend tensor product is a left Quillen bifunctor for the accessible projective model
structure on the contravariant input and the accessible injective model structure on the
covariant input. -/
theorem isLeftQuillenBifunctor_coendTensor
    (F : C₁ ⥤ C₂ ⥤ C₃) [IsLeftQuillenBifunctor F]
    {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} (adjG : F ⊣₂ G)
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁} (adjH : F.flip ⊣₂ H) :
    @IsLeftQuillenBifunctor
      (Dᵒᵖ ⥤ C₁) _ (accessibleProjectiveModelCategory Dᵒᵖ C₁)
      (D ⥤ C₂) _ (accessibleInjectiveModelCategory D C₂)
      C₃ _ _ (Functor.coendTensor D F) := by
  let _ : ModelCategory (Dᵒᵖ ⥤ C₁) := accessibleProjectiveModelCategory Dᵒᵖ C₁
  let _ : ModelCategory (D ⥤ C₂) := accessibleInjectiveModelCategory D C₂
  let _ := IsLeftQuillenBifunctor.flip F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Y
    let _ := Functor.coendTensor_isLeftAdjoint_flip_obj adjH Y
    exact ⟨IsInitial.isInitialObj _ _ initialIsInitial⟩
  · intro X
    let _ := Functor.coendTensor_isLeftAdjoint_obj adjG X
    exact ⟨IsInitial.isInitialObj _ _ initialIsInitial⟩
  · intro X X' f Y Y' g hf hg sq
    rw [← trivialFibrations_llp C₃]
    intro Z Z' p hp
    rw [cofibrations_accessibleProjectiveModelCategory] at hf
    rw [cofibrations_accessibleInjectiveModelCategory] at hg
    let P := Functor.PullbackObjObj.ofHasPullback (Functor.coendFlipHom D H) g p
    apply Functor.hasLiftingProperty_coendTensor_of_levelwise adjH f g sq p P hf
    intro d
    exact IsLeftQuillenBifunctor.trivialFibrations_pullbackObjObjπ_of_trivialFibrations adjH
      (g.app d.unop) p (hg d.unop) hp (Functor.coendFlipHomPullbackObjObj g p P d)
  · intro X X' f Y Y' g hf hg sq
    rw [← fibrations_llp C₃]
    intro Z Z' p hp
    rw [trivialCofibrations_accessibleProjectiveModelCategory] at hf
    rw [cofibrations_accessibleInjectiveModelCategory] at hg
    let P := Functor.PullbackObjObj.ofHasPullback (Functor.coendFlipHom D H) g p
    apply Functor.hasLiftingProperty_coendTensor_of_levelwise adjH f g sq p P hf
    intro d
    exact IsLeftQuillenBifunctor.fibrations_pullbackObjObjπ adjH
      (g.app d.unop) p (hg d.unop) hp (Functor.coendFlipHomPullbackObjObj g p P d)
  · intro X X' f Y Y' g hf hg sq
    rw [← fibrations_llp C₃]
    intro Z Z' p hp
    rw [cofibrations_accessibleProjectiveModelCategory] at hf
    rw [trivialCofibrations_accessibleInjectiveModelCategory] at hg
    let P := Functor.PullbackObjObj.ofHasPullback (Functor.coendFlipHom D H) g p
    apply Functor.hasLiftingProperty_coendTensor_of_levelwise adjH f g sq p P hf
    intro d
    exact IsLeftQuillenBifunctor.trivialFibrations_pullbackObjObjπ_of_trivialCofibrations adjH
      (g.app d.unop) p (hg d.unop) hp (Functor.coendFlipHomPullbackObjObj g p P d)

end HomotopicalAlgebra
