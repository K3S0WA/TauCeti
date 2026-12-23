/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.QuillenBifunctor

/-!
# A concrete left Quillen bifunctor

The bifunctor constant at the initial object is left Quillen between any three model categories.
All its pushout-product corner maps are isomorphisms between initial objects. Applying the general
canonical derived pair to this example gives a concrete consumer of the new
definition.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.QuillenBifunctorConsumer

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable (C₁ : Type u₁) [Category.{v₁} C₁]
  (C₂ : Type u₂) [Category.{v₂} C₂]
  (C₃ : Type u₃) [Category.{v₃} C₃]

noncomputable section

section InitialObject

variable [HasInitial C₃]

/-- The bifunctor whose value at every pair of objects is the chosen initial object. -/
noncomputable def constantInitial : C₁ ⥤ C₂ ⥤ C₃ :=
  (Functor.const C₁).obj ((Functor.const C₂).obj (⊥_ C₃))

/-- The point of a pushout-product for the initial-valued bifunctor is initial. -/
noncomputable def isInitial_constantInitial_pushoutObjObj_pt {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) (sq : (constantInitial C₁ C₂ C₃).PushoutObjObj f₁ f₂) :
    IsInitial sq.pt := by
  haveI : IsIso (((constantInitial C₁ C₂ C₃).obj X₁).map f₂) := by
    -- A constant functor maps every morphism to the identity.
    change IsIso (𝟙 (⊥_ C₃))
    infer_instance
  exact initialIsInitial.ofIso
    (@asIso _ _ _ _ sq.inl (sq.isPushout.isIso_inl_of_isIso))

/-- Every pushout-product corner map of the initial-valued bifunctor is an isomorphism. -/
instance isIso_constantInitial_pushoutObjObjι {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) (sq : (constantInitial C₁ C₂ C₃).PushoutObjObj f₁ f₂) :
    IsIso sq.ι :=
  isIso_of_isInitial (isInitial_constantInitial_pushoutObjObj_pt C₁ C₂ C₃ f₁ f₂ sq)
    initialIsInitial sq.ι

end InitialObject

variable [ModelCategory C₁] [ModelCategory C₂] [ModelCategory C₃]

/-- The initial-valued bifunctor is left Quillen, providing explicit non-vacuity evidence for the
class without any adjunction-of-two-variables hypothesis. -/
instance isLeftQuillenBifunctor_constantInitial :
    IsLeftQuillenBifunctor (constantInitial C₁ C₂ C₃) where
  isInitial_left _ := ⟨initialIsInitial⟩
  isInitial_right _ := ⟨initialIsInitial⟩
  cofibration_pushoutObjObjι := by
    intro X₁ Y₁ f₁ X₂ Y₂ f₂ _ _ sq
    exact mem_cofibrations sq.ι
  trivialCofibration_pushoutObjObjι_of_left := by
    intro X₁ Y₁ f₁ X₂ Y₂ f₂ _ _ sq
    exact mem_trivialCofibrations sq.ι
  trivialCofibration_pushoutObjObjι_of_right := by
    intro X₁ Y₁ f₁ X₂ Y₂ f₂ _ _ sq
    exact mem_trivialCofibrations sq.ι

/-- The canonical derived pair of the initial-valued bifunctor is a left derived bifunctor for
any localizations of the three model categories. -/
theorem isLeftDerivedFunctor₂_totalLeftDerived₂_constantInitial
    {H : Type u₄} [Category.{v₄} H] (L : C₃ ⥤ H) [L.IsLocalization (weakEquivalences C₃)]
    {D₁ : Type u₅} [Category.{v₅} D₁] (L₁ : C₁ ⥤ D₁)
    [L₁.IsLocalization (weakEquivalences C₁)]
    {D₂ : Type u₆} [Category.{v₆} D₂] (L₂ : C₂ ⥤ D₂)
    [L₂.IsLocalization (weakEquivalences C₂)] :
    (IsLeftQuillenBifunctor.totalLeftDerived₂
      (constantInitial C₁ C₂ C₃) L L₁ L₂).IsLeftDerivedFunctor₂
        (IsLeftQuillenBifunctor.totalLeftDerivedCounit₂ (constantInitial C₁ C₂ C₃) L L₁ L₂)
        (weakEquivalences C₁) (weakEquivalences C₂) :=
  IsLeftQuillenBifunctor.isLeftDerivedFunctor₂_totalLeftDerived₂
    (constantInitial C₁ C₂ C₃) L L₁ L₂

end

end HomotopicalAlgebra.QuillenBifunctorConsumer
