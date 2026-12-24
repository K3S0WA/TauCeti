/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.FibrantCospanGluing

/-!
# Consumers of one-sided span and cospan gluing

The span `gluingSpanSource f g` has first leg an identity and arbitrary second leg `f ≫ g`; its
map to `gluingSpanTarget f g` has outer components `f` and the identity. Thus `f` is an arbitrary
weak equivalence between cofibrant objects, `g` is arbitrary, and the conclusion concerns the
actual pushout comparison. The cospan construction is dual, with arbitrary maps `g : Z ⟶ X`.
Identity spans and cospans, together with their initial and terminal specializations, provide
additional concrete witnesses.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective.SpanCospanGluingOneSidedConsumer

variable {C : Type u} [Category.{v} C]

/-- A cofibrant span with identity first leg and arbitrary second leg. -/
abbrev gluingSpanSource {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : WalkingSpan ⥤ C :=
  Limits.span (𝟙 X) (f ≫ g)

/-- The target span, with the same first-leg weak equivalence on the left. -/
abbrev gluingSpanTarget {Y Z : C} (g : Y ⟶ Z) : WalkingSpan ⥤ C :=
  Limits.span (𝟙 Y) g

/-- The map of spans with components `f`, `f`, and `𝟙 Z`. -/
def gluingSpanMap {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    gluingSpanSource f g ⟶ gluingSpanTarget g :=
  spanHomMk f f (𝟙 Z) (by simp [gluingSpanSource, gluingSpanTarget])
    (by simp [gluingSpanSource, gluingSpanTarget])

@[simp]
lemma gluingSpanMap_app_zero {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (gluingSpanMap f g).app WalkingSpan.zero = f := by
  with_unfolding_all rfl

@[simp]
lemma gluingSpanMap_app_left {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (gluingSpanMap f g).app WalkingSpan.left = f := by
  with_unfolding_all rfl

@[simp]
lemma gluingSpanMap_app_right {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (gluingSpanMap f g).app WalkingSpan.right = 𝟙 Z := by
  with_unfolding_all rfl

/-- One-sided gluing applies to an arbitrary weak equivalence and an arbitrary second leg. -/
theorem weakEquivalence_colim_map_gluingSpanMap [ModelCategory C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Z]
    [WeakEquivalence f] : WeakEquivalence (colim.map (gluingSpanMap f g)) := by
  apply weakEquivalence_colim_map_of_cofibrant_span_fst
  all_goals dsimp [gluingSpanSource, gluingSpanTarget]
  all_goals try infer_instance
  · rw [gluingSpanMap_app_zero]
    infer_instance
  · rw [gluingSpanMap_app_left]
    infer_instance
  · rw [gluingSpanMap_app_right]
    infer_instance

/-- A cospan with identity first leg and arbitrary second leg. -/
abbrev gluingCospanSource {X Z : C} (g : Z ⟶ X) : WalkingCospan ⥤ C :=
  Limits.cospan (𝟙 X) g

/-- The target cospan, with second leg `g ≫ f`. -/
abbrev gluingCospanTarget {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ X) : WalkingCospan ⥤ C :=
  Limits.cospan (𝟙 Y) (g ≫ f)

/-- The map of cospans with components `f`, `f`, and `𝟙 Z`. -/
def gluingCospanMap {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ X) :
    gluingCospanSource g ⟶ gluingCospanTarget f g :=
  cospanHomMk f f (𝟙 Z) (by simp [gluingCospanSource, gluingCospanTarget])
    (by simp [gluingCospanSource, gluingCospanTarget])

@[simp]
lemma gluingCospanMap_app_one {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ X) :
    (gluingCospanMap f g).app WalkingCospan.one = f := by
  with_unfolding_all rfl

@[simp]
lemma gluingCospanMap_app_left {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ X) :
    (gluingCospanMap f g).app WalkingCospan.left = f := by
  with_unfolding_all rfl

@[simp]
lemma gluingCospanMap_app_right {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ X) :
    (gluingCospanMap f g).app WalkingCospan.right = 𝟙 Z := by
  with_unfolding_all rfl

/-- Dual one-sided gluing applies to an arbitrary weak equivalence and an arbitrary second leg. -/
theorem weakEquivalence_lim_map_gluingCospanMap [ModelCategory C]
    {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ X) [IsFibrant X] [IsFibrant Y] [IsFibrant Z]
    [WeakEquivalence f] : WeakEquivalence (lim.map (gluingCospanMap f g)) := by
  apply weakEquivalence_lim_map_of_fibrant_cospan_inl
  all_goals dsimp [gluingCospanSource, gluingCospanTarget]
  all_goals try infer_instance
  · rw [gluingCospanMap_app_one]
    infer_instance
  · rw [gluingCospanMap_app_left]
    infer_instance
  · rw [gluingCospanMap_app_right]
    infer_instance

/-- The identity map of an identity cofibrant span satisfies one-sided gluing. -/
theorem weakEquivalence_colim_map_identity_span [ModelCategory C] (X : C) [IsCofibrant X] :
    WeakEquivalence (colim.map (𝟙 (Limits.span (𝟙 X) (𝟙 X)))) := by
  apply weakEquivalence_colim_map_of_cofibrant_span_fst
  all_goals dsimp
  all_goals infer_instance

/-- The identity map of an identity fibrant cospan satisfies dual one-sided gluing. -/
theorem weakEquivalence_lim_map_identity_cospan [ModelCategory C] (X : C) [IsFibrant X] :
    WeakEquivalence (lim.map (𝟙 (Limits.cospan (𝟙 X) (𝟙 X)))) := by
  apply weakEquivalence_lim_map_of_fibrant_cospan_inl
  all_goals dsimp
  all_goals infer_instance

/-- The initial object gives an explicit identity-span witness. -/
theorem weakEquivalence_colim_map_initial_identity [ModelCategory C] :
    WeakEquivalence (colim.map (𝟙 (Limits.span (𝟙 (⊥_ C)) (𝟙 (⊥_ C))))) := by
  let _ : IsCofibrant (⊥_ C) := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to (⊥_ C)) (𝟙 _)]
    infer_instance
  exact weakEquivalence_colim_map_identity_span (⊥_ C)

/-- The terminal object gives an explicit identity-cospan witness. -/
theorem weakEquivalence_lim_map_terminal_identity [ModelCategory C] :
    WeakEquivalence (lim.map (𝟙 (Limits.cospan (𝟙 (⊤_ C)) (𝟙 (⊤_ C))))) := by
  let _ : IsFibrant (⊤_ C) := by
    rw [isFibrant_iff, Subsingleton.elim (terminal.from (⊤_ C)) (𝟙 _)]
    infer_instance
  exact weakEquivalence_lim_map_identity_cospan (⊤_ C)

end HomotopicalAlgebra.Projective.SpanCospanGluingOneSidedConsumer
