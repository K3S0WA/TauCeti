/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.FibrantCospanGluing
public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCartesianPasting

/-!
# Consumers of homotopy-cartesian squares and fibrant cospans

The terminal identity square is an explicit fibrant pullback. Further consumers check the
transpose round trip, transport across an actual levelwise weak equivalence of squares, and gluing
of cospans with two terminal legs. In the last example both outer components are an arbitrary weak
equivalence between fibrant objects, and all object-fibrancy and leg-fibration inputs are explicit.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The identity square on a fibrant object is a fibrant pullback square. -/
theorem id_isFibrantPullback [ModelCategory C] (X : C) [IsFibrant X] :
    IsFibrantPullback (id X) := by
  simp only [id]
  exact
    { isPullback := CategoryTheory.IsPullback.of_id_fst
      fibrant₁ := by change IsFibrant X; infer_instance
      fibrant₂ := by change IsFibrant X; infer_instance
      fibrant₃ := by change IsFibrant X; infer_instance
      fibrant₄ := by change IsFibrant X; infer_instance
      fibration₁₂ := by change Fibration (𝟙 X); infer_instance
      fibration₁₃ := by change Fibration (𝟙 X); infer_instance
      fibration₂₄ := by change Fibration (𝟙 X); infer_instance
      fibration₃₄ := by change Fibration (𝟙 X); infer_instance }

/-- Explicit non-vacuity: the terminal identity square is homotopy cartesian. -/
theorem terminal_isHomotopyCartesian_of_fibrantPullback [ModelCategory C]
    [HasLimitsOfShape WalkingSpanᵒᵖ C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)] :
    IsHomotopyCartesian (weakEquivalences C) L LJ (id (⊤_ C)) := by
  let _ : IsFibrant (⊤_ C) := by
    rw [isFibrant_iff_of_isTerminal (𝟙 (⊤_ C)) terminalIsTerminal]
    infer_instance
  exact (id_isFibrantPullback (⊤_ C)).isHomotopyCartesian L LJ

/-- A transpose round trip and the transpose equivalence at an identity fibrant pullback. -/
theorem id_transpose_roundTrip_and_isHomotopyCartesian [ModelCategory C]
    [HasLimitsOfShape WalkingSpanᵒᵖ C] [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    (X : C) [IsFibrant X] :
    transpose (transpose (id X)) = id X ∧
      IsHomotopyCartesian (weakEquivalences C) L LJ (transpose (id X)) := by
  refine ⟨transpose_transpose _, ?_⟩
  apply (isHomotopyCartesian_transpose_iff L LJ (id X)).1
  exact (id_isFibrantPullback X).isHomotopyCartesian L LJ

/-- Transposes compare along an actual levelwise weak equivalence of commutative squares. -/
theorem isHomotopyCartesian_transpose_iff_of_weakEquivalence [ModelCategory C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {S T : CommutativeSquare C} (φ : S ⟶ T) (hφ : WeakEquivalence φ) :
    IsHomotopyCartesian (weakEquivalences C) L LJ (transpose S) ↔
      IsHomotopyCartesian (weakEquivalences C) L LJ (transpose T) :=
  isHomotopyCartesian_iff_of_weakEquivalence L LJ (transposeFunctor.map φ)
    (weakEquivalence_transposeFunctor_map φ hφ)

/-- The cospan with vertex the terminal object and both outer objects `X`. -/
abbrev terminalLegCospan [HasTerminal C] (X : C) : WalkingSpanᵒᵖ ⥤ C :=
  walkingSpanOpEquiv.functor ⋙ Limits.cospan (terminal.from X) (terminal.from X)

/-- A morphism induces a map between cospans with two terminal legs. -/
def terminalLegCospanMap [HasTerminal C] {X Y : C} (f : X ⟶ Y) :
    terminalLegCospan X ⟶ terminalLegCospan Y :=
  cospanHomMk (𝟙 _) f f
    (by apply terminalIsTerminal.hom_ext) (by apply terminalIsTerminal.hom_ext)

/-- A terminal-leg cospan on a fibrant object has explicit fibrant objects and fibration legs. -/
lemma isFibrant_terminalLegCospan [ModelCategory C] (X : C) [IsFibrant X] :
    IsFibrant (terminalLegCospan X) := by
  have hT : IsFibrant (⊤_ C) := by
    rw [isFibrant_iff_of_isTerminal (𝟙 (⊤_ C)) terminalIsTerminal]
    infer_instance
  rw [Injective.isFibrant_cospan_iff]
  with_unfolding_all
  change (IsFibrant (⊤_ C) ∧ IsFibrant X ∧ IsFibrant X) ∧
    Fibration (terminal.from X) ∧ Fibration (terminal.from X)
  exact ⟨⟨hT, inferInstance, inferInstance⟩,
    (isFibrant_iff _).1 inferInstance, (isFibrant_iff _).1 inferInstance⟩

/-- Gluing applies to an arbitrary weak equivalence between terminal-leg cospans. -/
theorem weakEquivalence_lim_map_terminalLegCospanMap [ModelCategory C]
    [HasLimitsOfShape WalkingSpanᵒᵖ C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {X Y : C} (f : X ⟶ Y) [IsFibrant X] [IsFibrant Y] [WeakEquivalence f] :
    WeakEquivalence (lim.map (terminalLegCospanMap f)) := by
  refine weakEquivalence_lim_map_of_fibrant L LJ (terminalLegCospanMap f) ?_
    (isFibrant_terminalLegCospan X) (isFibrant_terminalLegCospan Y)
  rintro ⟨(_ | _ | _)⟩
  · with_unfolding_all
    change weakEquivalences C (𝟙 (⊤_ C))
    exact (weakEquivalences C).of_isIso _
  · with_unfolding_all
    change weakEquivalences C f
    exact (weakEquivalence_iff _).1 inferInstance
  · with_unfolding_all
    change weakEquivalences C f
    exact (weakEquivalence_iff _).1 inferInstance

end HomotopicalAlgebra.Projective.CommutativeSquare
