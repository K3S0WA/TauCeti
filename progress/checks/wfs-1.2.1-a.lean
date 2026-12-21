/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Closure of pushout-products under lifting properties

Let `F` be a bifunctor with parametrized right adjoints `G` and `H` in its two variables. If every
pushout-product corner of maps in `I₁` and `I₂` belongs to `K.rlp.llp`, then the same holds for
maps in `I₁.rlp.llp` and `I₂.rlp.llp`
(`CategoryTheory.MorphismProperty.llp_rlp_llp_pushoutObjObjι`). The proof transposes lifting
problems through the two parametrized adjunctions, following Hovey's two-variable argument.

The required pushout and pullback corners are explicit arguments. In particular, no global
pushout or pullback existence assumptions are needed.

## References

* M. Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, American Mathematical
  Society, 1999, Section 1.2.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Opposite

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
  {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}

namespace MorphismProperty

variable (I₁ : MorphismProperty C₁) (I₂ : MorphismProperty C₂) (K : MorphismProperty C₃)

/-- The first-variable closure step for pushout-products. The second map is still a generator. -/
lemma hasLiftingProperty_pushoutObjObjι_of_left
    (adj₂ : F.flip ⊣₂ H)
    (pushout : ∀ {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁) {X₂ Y₂ : C₂}
      (f₂ : X₂ ⟶ Y₂),
      F.PushoutObjObj f₁ f₂)
    (pullback : ∀ {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) {X₃ Y₃ : C₃}
      (f₃ : X₃ ⟶ Y₃),
      H.PullbackObjObj f₂ f₃)
    (h : ∀ {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁} {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂},
      I₁ f₁ → I₂ f₂ → ∀ sq : F.PushoutObjObj f₁ f₂, K.rlp.llp sq.ι)
    {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁} (hf₁ : I₁.rlp.llp f₁)
    {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂} (hf₂ : I₂ f₂)
    (sq : F.PushoutObjObj f₁ f₂) {X₃ Y₃ : C₃} {f₃ : X₃ ⟶ Y₃}
      (hf₃ : K.rlp f₃) :
    HasLiftingProperty sq.ι f₃ := by
  let P := pullback f₂ f₃
  exact (adj₂.hasLiftingProperty_iff sq.flip P).2
    (hf₁ P.π (fun _ _ i hi ↦
      (adj₂.hasLiftingProperty_iff (pushout i f₂).flip P).1
        (h hi hf₂ (pushout i f₂) f₃ hf₃)))

/-- **The two-variable pushout-product lifting theorem.** If all pushout-product corners of
maps in `I₁` and `I₂` belong to `K.rlp.llp`, then so do all pushout-product corners of maps in
`I₁.rlp.llp` and `I₂.rlp.llp`. -/
theorem llp_rlp_llp_pushoutObjObjι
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
    {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁} (hf₁ : I₁.rlp.llp f₁)
    {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂} (hf₂ : I₂.rlp.llp f₂)
    (sq : F.PushoutObjObj f₁ f₂) : K.rlp.llp sq.ι := by
  intro X₃ Y₃ f₃ hf₃
  let P := pullbackG f₁ f₃
  exact (adj₂G.hasLiftingProperty_iff sq P).2
    (hf₂ P.π (fun _ _ j hj ↦
      (adj₂G.hasLiftingProperty_iff (pushout f₁ j) P).1
        (I₁.hasLiftingProperty_pushoutObjObjι_of_left I₂ K adj₂H pushout pullbackH h
          hf₁ hj (pushout f₁ j) hf₃)))

end MorphismProperty

end CategoryTheory
