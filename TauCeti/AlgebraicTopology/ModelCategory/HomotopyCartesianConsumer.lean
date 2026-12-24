/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCartesian

/-!
# Consumers of homotopy-cartesian squares and fibrant-cospan gluing

Identity fibrant pullbacks and transpose round trips give non-vacuous square consumers. An
arbitrary weak equivalence `f` also gives a levelwise comparison between identity squares and
a comparison between cospans with two terminal legs. The cospan legs are fibrations precisely
by the assumed fibrancy of their outer objects, and the conclusion is the actual `lim.map`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.HomotopyCartesianConsumer

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

open CommutativeSquare

/-- The identity square on a fibrant object is a fibrant pullback square. -/
theorem id_isFibrantPullback [ModelCategory C] (X : C) [IsFibrant X] :
    IsFibrantPullback (CommutativeSquare.id X) := by
  refine
    { isPullback := CategoryTheory.IsPullback.of_id_fst
      fibrant₁ := by simpa [CommutativeSquare.id] using
        (show IsFibrant X from inferInstance)
      fibrant₂ := by simpa [CommutativeSquare.id] using
        (show IsFibrant X from inferInstance)
      fibrant₃ := by simpa [CommutativeSquare.id] using
        (show IsFibrant X from inferInstance)
      fibrant₄ := by simpa [CommutativeSquare.id] using
        (show IsFibrant X from inferInstance)
      fibration₁₂ := ?_
      fibration₁₃ := ?_
      fibration₂₄ := ?_
      fibration₃₄ := ?_ }
  all_goals change Fibration (𝟙 X)
  all_goals infer_instance

/-- The terminal identity square is an explicit fibrant pullback square. -/
theorem terminal_isFibrantPullback [ModelCategory C] :
    IsFibrantPullback (CommutativeSquare.id (⊤_ C)) := by
  let _ : IsFibrant (⊤_ C) := by
    rw [isFibrant_iff_of_isTerminal (𝟙 (⊤_ C)) terminalIsTerminal]
    infer_instance
  exact id_isFibrantPullback (⊤_ C)

/-- A fibrant identity pullback is homotopy cartesian by the new pullback theorem. -/
theorem id_isHomotopyCartesian_of_fibrantPullback [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    (X : C) [IsFibrant X] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (CommutativeSquare.id X) :=
  (id_isFibrantPullback X).isHomotopyCartesian L LJ

/-- Two applications of transpose return a fibrant identity square to a homotopy-cartesian one. -/
theorem id_transpose_roundTrip [ModelCategory C] [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    (X : C) [IsFibrant X] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)
      (transpose (transpose (CommutativeSquare.id X))) := by
  apply isHomotopyCartesian_transpose L LJ
  apply isHomotopyCartesian_transpose L LJ
  exact id_isHomotopyCartesian_of_fibrantPullback L LJ X

/-- The map of identity squares all of whose four components are the given morphism. -/
def idMap {X Y : C} (f : X ⟶ Y) : CommutativeSquare.id X ⟶ CommutativeSquare.id Y :=
  Square.toArrowArrowFunctor'.map
    { τ₁ := f, τ₂ := f, τ₃ := f, τ₄ := f }

/-- A weak equivalence induces a levelwise weak equivalence between identity squares. -/
lemma weakEquivalence_idMap [ModelCategory C] {X Y : C} (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence (idMap f) := by
  rw [Projective.weakEquivalence_square_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> change WeakEquivalence f <;> infer_instance

/-- The levelwise theorem applies to the explicit comparison `idMap f`, with no hypothesis on
`f` beyond weakness. -/
theorem id_iff_id_of_weakEquivalence [ModelCategory C] [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {X Y : C} (f : X ⟶ Y) [WeakEquivalence f] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (CommutativeSquare.id X) ↔
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (CommutativeSquare.id Y) :=
  isHomotopyCartesian_iff_of_weakEquivalence L LJ (idMap f) (weakEquivalence_idMap f)

/-- The cospan with centre the terminal object and both outer objects `X`. -/
abbrev terminalLegCospan (X : C) [HasTerminal C] : WalkingCospan ⥤ C :=
  cospan (terminal.from X) (terminal.from X)

/-- A morphism induces a map of terminal-leg cospans whose two outer components are itself. -/
def terminalLegCospanMap {X Y : C} [HasTerminal C] (f : X ⟶ Y) :
    terminalLegCospan X ⟶ terminalLegCospan Y :=
  cospanHomMk (𝟙 _) f f (by apply terminalIsTerminal.hom_ext)
    (by apply terminalIsTerminal.hom_ext)

/-- Fibrant-cospan gluing applies with explicit fibrancy and fibration data to an arbitrary
weak equivalence `f`, and concludes weakness of the actual induced limit map. -/
theorem weakEquivalence_lim_map_terminalLegCospanMap [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C] {X Y : C} (f : X ⟶ Y)
    [IsFibrant X] [IsFibrant Y] [WeakEquivalence f] :
    WeakEquivalence (lim.map (terminalLegCospanMap f)) := by
  let _ : IsFibrant (⊤_ C) := by
    rw [isFibrant_iff_of_isTerminal (𝟙 (⊤_ C)) terminalIsTerminal]
    infer_instance
  refine weakEquivalence_lim_map_of_fibrant_cospan (terminalLegCospanMap f)
    (by dsimp [terminalLegCospan]; infer_instance)
    (by dsimp [terminalLegCospan]; infer_instance)
    (by dsimp [terminalLegCospan]; infer_instance)
    (by dsimp [terminalLegCospan]; infer_instance)
    (by dsimp [terminalLegCospan]; infer_instance)
    (by dsimp [terminalLegCospan]; infer_instance)
    (by dsimp [terminalLegCospan]; infer_instance)
    (by dsimp [terminalLegCospan]; infer_instance)
    (by dsimp [terminalLegCospan]; infer_instance)
    (by dsimp [terminalLegCospan]; infer_instance)
    ?_ ?_ ?_
  · change WeakEquivalence (𝟙 (⊤_ C))
    infer_instance
  · change WeakEquivalence f
    infer_instance
  · change WeakEquivalence f
    infer_instance

end HomotopicalAlgebra.Projective.HomotopyCartesianConsumer
