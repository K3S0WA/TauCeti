/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Bifunctor

/-!
# Localization of a bifunctor from separate inversion hypotheses

A bifunctor which inverts a morphism property in each variable separately can be lifted in two
steps. The first step lifts every functor obtained by fixing the first variable. Essential
surjectivity of the constructed localization then proves inversion in the remaining variable, so
the second step produces a bifunctor between the two constructed localizations. The canonical
isomorphism attached to this lift identifies it with the original bifunctor, and product inversion
follows by transport across that isomorphism.
-/

@[expose] public section

namespace CategoryTheory.Localization

open CategoryTheory MorphismProperty
open CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C₁ : Type u₁} {C₂ : Type u₂} {H : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} H]
  (F : C₁ ⥤ C₂ ⥤ H) (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)

/-- Lift a bifunctor in its second variable, using a separate inversion witness for every fixed
first-variable object. Morphisms are lifted by the functoriality of localization. -/
@[reducible]
noncomputable def liftRight (h₂ : ∀ X₁, W₂.IsInvertedBy (F.obj X₁)) :
    C₁ ⥤ W₂.Localization ⥤ H where
  obj X₁ := lift (F.obj X₁) (h₂ X₁) W₂.Q
  map f := liftNatTrans W₂.Q W₂ _ _ _ _ (F.map f)
  map_id X₁ := by
    rw [F.map_id]
    exact liftNatTrans_id W₂.Q W₂ _ _
  map_comp f g := by
    rw [F.map_comp]
    symm
    apply comp_liftNatTrans

/-- The components of `liftRight` on an object in the image of `W₂.Q` are the canonical
localization comparisons conjugating the original morphism of bifunctors. -/
lemma liftRight_map_app {h₂ : ∀ X₁, W₂.IsInvertedBy (F.obj X₁)}
    {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁) (X₂ : C₂) :
    ((liftRight F W₂ h₂).map f₁).app (W₂.Q.obj X₂) =
      (fac (F.obj X₁) (h₂ X₁) W₂.Q).hom.app X₂ ≫ (F.map f₁).app X₂ ≫
        (fac (F.obj Y₁) (h₂ Y₁) W₂.Q).inv.app X₂ := by
  simpa only [liftRight, fac] using liftNatTrans_app W₂.Q W₂ _ _ _ _ (F.map f₁) X₂

variable {F W₁ W₂}

/-- If the flipped bifunctor also satisfies the separate inversion hypothesis, the partial lift
inverts the first-variable morphism property. -/
theorem liftRight_inverts (h₁ : ∀ X₂, W₁.IsInvertedBy (F.flip.obj X₂))
    (h₂ : ∀ X₁, W₂.IsInvertedBy (F.obj X₁)) :
    W₁.IsInvertedBy (liftRight F W₂ h₂) := by
  intro X₁ Y₁ f₁ hf₁
  rw [NatTrans.isIso_iff_isIso_app]
  intro Z₂
  obtain ⟨X₂, rfl⟩ := (Construction.objEquiv W₂).surjective Z₂
  rw [Construction.objEquiv_apply]
  -- On an object in the image of `W₂.Q`, the partial lift maps by `liftNatTrans`.
  change IsIso ((liftNatTrans W₂.Q W₂ (F.obj X₁) (F.obj Y₁) _ _
    (F.map f₁)).app (W₂.Q.obj X₂))
  rw [liftNatTrans_app]
  have := h₁ X₂ f₁ hf₁
  -- The flipped fixed-variable witness is exactly the middle component.
  dsimp at this ⊢
  infer_instance

/-- The named two-stage localization of a bifunctor with separate inversion hypotheses. -/
@[reducible]
noncomputable def separateLift₂ (h₁ : ∀ X₂, W₁.IsInvertedBy (F.flip.obj X₂))
    (h₂ : ∀ X₁, W₂.IsInvertedBy (F.obj X₁)) :
    W₁.Localization ⥤ W₂.Localization ⥤ H :=
  lift (liftRight F W₂ h₂) (liftRight_inverts h₁ h₂) W₁.Q

/-- The two-stage lift is a lifting of the original bifunctor along both constructed
localizations. Its isomorphism combines the two localization factorization isomorphisms. -/
@[instance_reducible]
noncomputable def separateLifting₂ (h₁ : ∀ X₂, W₁.IsInvertedBy (F.flip.obj X₂))
    (h₂ : ∀ X₁, W₂.IsInvertedBy (F.obj X₁)) :
    Lifting₂ W₁.Q W₂.Q W₁ W₂ F (separateLift₂ h₁ h₂) where
  iso := NatIso.ofComponents (fun X₁ =>
    Functor.isoWhiskerLeft W₂.Q
      ((fac (liftRight F W₂ h₂) (liftRight_inverts h₁ h₂) W₁.Q).app X₁) ≪≫
      fac (F.obj X₁) (h₂ X₁) W₂.Q) (by
        intro X₁ Y₁ f₁
        ext X₂
        have hfac := NatTrans.congr_app
          ((fac (liftRight F W₂ h₂) (liftRight_inverts h₁ h₂) W₁.Q).hom.naturality f₁)
          (W₂.Q.obj X₂)
        simp only [Functor.comp_map, NatTrans.comp_app] at hfac
        -- Expose the first-stage lift so its factorization naturality applies.
        dsimp [separateLift₂]
        simp only [Category.assoc]
        rw [← Category.assoc, hfac, Category.assoc]
        -- The remaining partial-lift map has the `liftNatTrans` component formula.
        change _ ≫ (liftNatTrans W₂.Q W₂ (F.obj X₁) (F.obj Y₁)
          (lift (F.obj X₁) (h₂ X₁) W₂.Q) (lift (F.obj Y₁) (h₂ Y₁) W₂.Q)
          (F.map f₁)).app (W₂.Q.obj X₂) ≫ _ = _
        rw [liftNatTrans_app]
        -- `fac` is the lifting comparison, so its inverse and hom cancel.
        dsimp only [fac]
        simp)

/-- Separate inversion in the two variables implies inversion of the product morphism property.
The proof transports inversion from the product localization along `separateLifting₂`. -/
theorem isInvertedBy₂_of_separate [W₁.ContainsIdentities] [W₂.ContainsIdentities]
    (h₁ : ∀ X₂, W₁.IsInvertedBy (F.flip.obj X₂))
    (h₂ : ∀ X₁, W₂.IsInvertedBy (F.obj X₁)) :
    IsInvertedBy₂ W₁ W₂ F := by
  let _ := separateLifting₂ h₁ h₂
  rw [IsInvertedBy₂]
  apply (IsInvertedBy.iff_of_iso (W₁.prod W₂)
    (Lifting.iso (W₁.Q.prod W₂.Q) (W₁.prod W₂)
      (uncurry.obj F) (uncurry.obj (separateLift₂ h₁ h₂)))).1
  exact IsInvertedBy.of_comp (W₁.prod W₂) (W₁.Q.prod W₂.Q)
    ((inverts W₁.Q W₁).prod (inverts W₂.Q W₂)) (uncurry.obj (separateLift₂ h₁ h₂))

end CategoryTheory.Localization
