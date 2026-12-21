/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.LiftingProperties.PushoutProduct

/-!
# Consumer of the two-variable pushout-product theorem

This module checks the public API with both independent closure maps, both parametrized
adjoints, and an arbitrary explicitly supplied `Functor.PushoutObjObj` corner.
-/

public section

namespace CategoryTheory.MorphismProperty

open CategoryTheory Opposite

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]

example {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
    (adjG : F ⊣₂ G) (adjH : F.flip ⊣₂ H)
    {I₁ : MorphismProperty C₁} {I₂ : MorphismProperty C₂}
    {K : MorphismProperty C₃}
    (hF : F.ExistsPushoutObjObj I₁ I₂.rlp.llp)
    (hG : G.ExistsPullbackObjObj I₁ K.rlp)
    (hH : H.ExistsPullbackObjObj I₂.rlp.llp K.rlp)
    (h : ∀ {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁), I₁ f₁ →
      ∀ {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂), I₂ f₂ →
        ∀ (sq : F.PushoutObjObj f₁ f₂), K.rlp.llp sq.ι)
    {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁} (hf₁ : I₁.rlp.llp f₁)
    {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂} (hf₂ : I₂.rlp.llp f₂)
    (sq : F.PushoutObjObj f₁ f₂) : K.rlp.llp sq.ι :=
  pushoutProduct_ι_mem_llp_rlp adjG adjH hF hG hH h hf₁ hf₂ sq

end CategoryTheory.MorphismProperty
