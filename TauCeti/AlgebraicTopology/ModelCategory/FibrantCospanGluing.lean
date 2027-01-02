/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.CofibrantSpanGluing
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite

/-!
# Gluing weak equivalences along fibrant cospans

This file proves the gluing clause of ModelCategories §3.2.7 by applying §3.2.5 in the
opposite category. A map of cospans reverses direction when it becomes a map of spans. Explicit
comparison isomorphisms then identify the opposite colimit map with the actual induced limit
morphism `lim.map`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

open scoped HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

private lemma isCofibrant_op [ModelCategory C] {X : C} (hX : IsFibrant X) :
    IsCofibrant (Opposite.op X) := by
  rw [isCofibrant_iff_of_isInitial (terminal.from X).op
    (initialOpOfTerminal terminalIsTerminal), cofibration_op_iff]
  exact hX

/-- The span in the opposite category associated to a cospan. -/
abbrev cospanOp (S : WalkingCospan ⥤ C) : WalkingSpan ⥤ Cᵒᵖ :=
  walkingCospanOpEquiv.inverse ⋙ S.op

/-- The map of opposite spans induced by a map of cospans. -/
abbrev cospanOpMap {S T : WalkingCospan ⥤ C} (φ : S ⟶ T) :
    cospanOp T ⟶ cospanOp S :=
  Functor.whiskerLeft walkingCospanOpEquiv.inverse (NatTrans.op φ)

/-- The opposite-span form of fibrant-cospan gluing. -/
theorem weakEquivalence_colim_map_cospanOp [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C] {S T : WalkingCospan ⥤ C} (φ : S ⟶ T)
    (hS₀ : IsFibrant (S.obj WalkingCospan.one))
    (hSₗ : IsFibrant (S.obj WalkingCospan.left))
    (hSᵣ : IsFibrant (S.obj WalkingCospan.right))
    (hSinl : Fibration (S.map WalkingCospan.Hom.inl))
    (hSinr : Fibration (S.map WalkingCospan.Hom.inr))
    (hT₀ : IsFibrant (T.obj WalkingCospan.one))
    (hTₗ : IsFibrant (T.obj WalkingCospan.left))
    (hTᵣ : IsFibrant (T.obj WalkingCospan.right))
    (hTinl : Fibration (T.map WalkingCospan.Hom.inl))
    (hTinr : Fibration (T.map WalkingCospan.Hom.inr))
    (hφ₀ : WeakEquivalence (φ.app WalkingCospan.one))
    (hφₗ : WeakEquivalence (φ.app WalkingCospan.left))
    (hφᵣ : WeakEquivalence (φ.app WalkingCospan.right)) :
    WeakEquivalence (colim.map (cospanOpMap φ)) := by
  refine weakEquivalence_colim_map_of_cofibrant_span (cospanOpMap φ)
    (isCofibrant_op hT₀) (isCofibrant_op hTₗ) (isCofibrant_op hTᵣ)
    ((cofibration_op_iff _).2 hTinl) ((cofibration_op_iff _).2 hTinr)
    (isCofibrant_op hS₀) (isCofibrant_op hSₗ) (isCofibrant_op hSᵣ)
    ((cofibration_op_iff _).2 hSinl) ((cofibration_op_iff _).2 hSinr)
    ((weakEquivalences_op_iff _).2 hφ₀) ((weakEquivalences_op_iff _).2 hφₗ)
    ((weakEquivalences_op_iff _).2 hφᵣ)

/-- The opposite colimit map and the actual limit map agree up to the canonical comparisons. -/
lemma colim_map_op_lim_map [HasLimitsOfShape WalkingCospan C]
    [HasColimitsOfShape WalkingCospanᵒᵖ Cᵒᵖ]
    {S T : WalkingCospan ⥤ C} (φ : S ⟶ T) :
    colim.map (NatTrans.op φ) ≫ (colimitOpIsoOpLimit S).hom =
      (colimitOpIsoOpLimit T).hom ≫ (lim.map φ).op := by
  apply colimit.hom_ext
  intro j
  simp only [Functor.op_obj, colim_obj, colim_map, ι_colimMap_assoc, NatTrans.op_app,
    ι_comp_colimitOpIsoOpLimit_hom, lim_obj, lim_map,
    ι_comp_colimitOpIsoOpLimit_hom_assoc]
  rw [← op_comp, ← op_comp, limMap_π]

/-- The actual induced limit map is identified with the opposite-span colimit map. -/
lemma weakEquivalence_lim_map_of_colim_map_cospanOp [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C] {S T : WalkingCospan ⥤ C} (φ : S ⟶ T)
    (h : WeakEquivalence (colim.map (cospanOpMap φ))) :
    WeakEquivalence (lim.map φ) := by
  apply (weakEquivalences_op_iff (lim.map φ)).1
  let _ : HasColimitsOfShape WalkingCospanᵒᵖ Cᵒᵖ :=
    hasColimitsOfShape_of_equivalence walkingCospanOpEquiv.symm
  let eT := asIso (colimit.pre T.op walkingCospanOpEquiv.inverse) ≪≫
    colimitOpIsoOpLimit T
  let eS := asIso (colimit.pre S.op walkingCospanOpEquiv.inverse) ≪≫
    colimitOpIsoOpLimit S
  have he : colim.map (cospanOpMap φ) ≫ eS.hom = eT.hom ≫ (lim.map φ).op := by
    dsimp [eT, eS]
    simp only [Category.assoc]
    rw [← Category.assoc, colimMap_eq]
    rw [← colimit.pre_map (NatTrans.op φ) walkingCospanOpEquiv.inverse]
    rw [Category.assoc, colim_map_op_lim_map, limMap_eq]
  have hi : weakEquivalences Cᵒᵖ (colim.map (cospanOpMap φ)) ↔
      weakEquivalences Cᵒᵖ (lim.map φ).op :=
    (weakEquivalences Cᵒᵖ).arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk eT eS he.symm)
  exact (weakEquivalence_iff _).2 (hi.1 ((weakEquivalence_iff _).1 h))

/-- **Gluing lemma for fibrant cospans**, ModelCategories §3.2.7.

If all three objects in each cospan are fibrant, both legs in each cospan are fibrations, and
all three components of a map of cospans are weak equivalences, then the actual induced limit
morphism `lim.map` is a weak equivalence. -/
theorem weakEquivalence_lim_map_of_fibrant_cospan [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C] {S T : WalkingCospan ⥤ C} (φ : S ⟶ T)
    (hS₀ : IsFibrant (S.obj WalkingCospan.one))
    (hSₗ : IsFibrant (S.obj WalkingCospan.left))
    (hSᵣ : IsFibrant (S.obj WalkingCospan.right))
    (hSinl : Fibration (S.map WalkingCospan.Hom.inl))
    (hSinr : Fibration (S.map WalkingCospan.Hom.inr))
    (hT₀ : IsFibrant (T.obj WalkingCospan.one))
    (hTₗ : IsFibrant (T.obj WalkingCospan.left))
    (hTᵣ : IsFibrant (T.obj WalkingCospan.right))
    (hTinl : Fibration (T.map WalkingCospan.Hom.inl))
    (hTinr : Fibration (T.map WalkingCospan.Hom.inr))
    (hφ₀ : WeakEquivalence (φ.app WalkingCospan.one))
    (hφₗ : WeakEquivalence (φ.app WalkingCospan.left))
    (hφᵣ : WeakEquivalence (φ.app WalkingCospan.right)) :
    WeakEquivalence (lim.map φ) :=
  weakEquivalence_lim_map_of_colim_map_cospanOp φ
    (weakEquivalence_colim_map_cospanOp φ hS₀ hSₗ hSᵣ hSinl hSinr
      hT₀ hTₗ hTᵣ hTinl hTinr hφ₀ hφₗ hφᵣ)

end HomotopicalAlgebra.Projective
