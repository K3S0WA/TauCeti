/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.LiftingProperties.PushoutProduct

/-!
# Using the two-variable pushout-product lifting theorem

These examples check the public interface of
`CategoryTheory.MorphismProperty.llp_rlp_llp_pushoutObjObjι`, including both closure maps and a
subsequent transposition through a pullback corner.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.MorphismProperty

open CategoryTheory Opposite

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
  {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
  (I₁ : MorphismProperty C₁) (I₂ : MorphismProperty C₂) (K : MorphismProperty C₃)
  (adj₂G : F ⊣₂ G) (adj₂H : F.flip ⊣₂ H)
  (pushout : ∀ {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁) {X₂ Y₂ : C₂}
    (f₂ : X₂ ⟶ Y₂),
    F.PushoutObjObj f₁ f₂)
  (pullbackG : ∀ {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁) {X₃ Y₃ : C₃}
    (f₃ : X₃ ⟶ Y₃),
    G.PullbackObjObj f₁ f₃)
  (pullbackH : ∀ {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) {X₃ Y₃ : C₃}
    (f₃ : X₃ ⟶ Y₃),
    H.PullbackObjObj f₂ f₃)
  (h : ∀ {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁} {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂},
    I₁ f₁ → I₂ f₂ → ∀ sq : F.PushoutObjObj f₁ f₂, K.rlp.llp sq.ι)

example {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁} (hf₁ : I₁.rlp.llp f₁)
    {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂} (hf₂ : I₂.rlp.llp f₂)
    (sq : F.PushoutObjObj f₁ f₂) : K.rlp.llp sq.ι :=
  I₁.llp_rlp_llp_pushoutObjObjι I₂ K adj₂G adj₂H pushout pullbackG pullbackH h
    hf₁ hf₂ sq

example {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁} (hf₁ : I₁.rlp.llp f₁)
    {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂} (hf₂ : I₂.rlp.llp f₂)
    (sq : F.PushoutObjObj f₁ f₂) {X₃ Y₃ : C₃} {f₃ : X₃ ⟶ Y₃}
    (hf₃ : K.rlp f₃) :
    HasLiftingProperty f₂ (pullbackG f₁ f₃).π :=
  (adj₂G.hasLiftingProperty_iff sq (pullbackG f₁ f₃)).1
    ((I₁.llp_rlp_llp_pushoutObjObjι I₂ K adj₂G adj₂H pushout pullbackG pullbackH h
      hf₁ hf₂ sq) f₃ hf₃)

end CategoryTheory.MorphismProperty
