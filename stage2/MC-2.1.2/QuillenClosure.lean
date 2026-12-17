/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Quillen
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.Adjunction.Opposites

/-!
# Closure properties of Quillen adjunctions

Identity and composite Quillen adjunctions are Quillen, and the opposite of a Quillen
adjunction is Quillen.
-/

public section

open CategoryTheory MorphismProperty

universe v v' v'' u u' u''

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {E : Type u''} [Category.{v''} E] [ModelCategory E]

/-- The identity adjunction on a model category is a Quillen adjunction. -/
lemma isQuillen_id (C : Type u) [Category.{v} C] [ModelCategory C] :
    (CategoryTheory.Adjunction.id : (𝟭 C) ⊣ (𝟭 C)).IsQuillen := by
  apply (CategoryTheory.Adjunction.isQuillen_iff_isLeftQuillen _).2
  exact
    { cofibrations_le := by simp
      trivialCofibrations_le := by simp }

/-- The composite of two Quillen adjunctions is a Quillen adjunction. -/
lemma IsQuillen.comp {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}
    {adj₁ : F ⊣ G} {adj₂ : H ⊣ I} (h₁ : adj₁.IsQuillen) (h₂ : adj₂.IsQuillen) :
    (adj₁.comp adj₂ : F ⋙ H ⊣ I ⋙ G).IsQuillen := by
  have hF : IsLeftQuillen F := (adj₁.isQuillen_iff_isLeftQuillen).1 h₁
  have hH : IsLeftQuillen H := (adj₂.isQuillen_iff_isLeftQuillen).1 h₂
  apply ((adj₁.comp adj₂).isQuillen_iff_isLeftQuillen).2
  exact
    { cofibrations_le := fun _ _ _ hf ↦ hH.cofibrations_le _ (hF.cofibrations_le _ hf)
      trivialCofibrations_le := fun _ _ _ hf ↦
        hH.trivialCofibrations_le _ (hF.trivialCofibrations_le _ hf) }

/-- The opposite of a Quillen adjunction is a Quillen adjunction. -/
lemma IsQuillen.op {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G}
    (h : adj.IsQuillen) : (adj.op : G.op ⊣ F.op).IsQuillen := by
  have hG : IsRightQuillen G := (adj.isQuillen_iff_isRightQuillen).1 h
  apply (adj.op.isQuillen_iff_isLeftQuillen).2
  -- The canonical opposite model structures make these goals definitionally the preservation
  -- of fibrations and trivial fibrations by `G`, after unfolding `Functor.op` on morphisms.
  exact
    { cofibrations_le := fun _ _ _ hf ↦ hG.fibrations_le _ hf
      trivialCofibrations_le := fun _ _ _ hf ↦ hG.trivialFibrations_le _ hf }

end CategoryTheory.Adjunction
