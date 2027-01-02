/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.Homotopy.Opposites
public import TauCeti.CategoryTheory.Localization.Homotopy.Squares.Resolutions
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square

/-!
# Homotopy cocartesian and cartesian squares

A commutative square is homotopy cocartesian when its pushout cocone exhibits the terminal corner
as a homotopy colimit of the span formed by the other three corners. It is homotopy cartesian when
its pullback cone exhibits the initial corner as a homotopy limit of the cospan formed by the other
three corners. These are Cisinski's definitions 2.3.22; no ordinary pushout or pullback is assumed.

The properties are independent of the choices of localization and are invariant under levelwise
weak equivalences of squares. They are also invariant under flipping the square, proved by
reindexing the span or cospan along the equivalence that exchanges its two outer objects.

The cartesian forms are obtained from the cocartesian weak-equivalence and pasting laws by genuine
opposite-category duality, with the cospan localization induced by the span-cospan equivalence.
Fibrant pullbacks give the dual concrete models.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge Studies in Advanced
  Mathematics 180, Cambridge University Press, 2019, Definition 2.3.22, Examples 2.3.21 and
  2.3.23, Remark 2.3.24, and Propositions 2.3.25 and 2.3.26.
-/

public section

noncomputable section






namespace CategoryTheory.Square

open CategoryTheory Category Limits Localization

universe v u vD uD vDJ uDJ

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

private lemma unop_op (S : Square C) : S.op.unop = S := by
  cases S
  -- The four object and four map fields are definitionally unchanged by `op` followed by `unop`.
  rfl

private lemma op_unop (S : Square Cᵒᵖ) : S.unop.op = S := by
  cases S
  -- The four object and four map fields are definitionally unchanged by `unop` followed by `op`.
  rfl

/-- The cone obtained by exchanging the two legs of the opposite pushout cocone and taking its
left opposite. This is the cone whose homotopy limit is the opposite pushout's homotopy colimit. -/
private def spanCone (S : Square C) : Cone (span S.op.flip.f₁₂ S.op.flip.f₁₃).leftOp :=
  coneLeftOpOfCocone S.op.flip.pushoutCocone

@[simp]
private lemma spanCone_π_app (S : Square C) (j : WalkingSpanᵒᵖ) :
    (spanCone S).π.app j = (S.op.flip.pushoutCocone.ι.app j.unop).unop := (rfl)

/-- Reindexing `spanCone` by the span-cospan duality gives the square's pullback cone. -/
private lemma spanCone_whisker_walkingSpanOpEquiv (S : Square C) :
    (spanCone S).whisker walkingSpanOpEquiv.functor = S.pullbackCone := by
  cases S
  apply Cone.ext
  -- Both cone points are the initial object of the original square.
  · rfl
  · intro j
    -- The three cone components are computed by the span-cospan equivalence.
    cases j <;> rfl

/-- The localization of cospan diagrams induced by a localization of diagrams on the opposite
walking span, through the span-cospan duality. -/
def cospanDiagramLocalization (W : MorphismProperty C)
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory WalkingSpanᵒᵖ)] :
    (WalkingCospan ⥤ C) ⥤ DJ :=
  (reindexLocalizerMorphism W walkingSpanOpEquiv).functor ⋙ LJ

private instance cospanDiagramLocalization_isLocalization (W : MorphismProperty C)
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory WalkingSpanᵒᵖ)] :
    (cospanDiagramLocalization W LJ).IsLocalization (W.functorCategory WalkingCospan) := by
  dsimp [cospanDiagramLocalization]
  infer_instance

/-- The homotopy-cartesian predicate in the left-opposite form used by the
opposite-colimit theorem. -/
private def IsHomotopyCartesianLeftOp (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory WalkingSpanᵒᵖ)]
    (S : Square C) : Prop :=
  IsHomotopyLimitCone W L LJ (spanCone S)

/-- The left-opposite and direct cospan forms of homotopy-cartesianness agree. -/
private theorem isHomotopyCartesianLeftOp_iff {W : MorphismProperty C}
    {L : C ⥤ D} [L.IsLocalization W]
    {LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ} [LJ.IsLocalization (W.functorCategory WalkingSpanᵒᵖ)]
    (S : Square C) : IsHomotopyCartesianLeftOp W L LJ S ↔
      IsHomotopyCartesian W L (cospanDiagramLocalization W LJ) S := by
  -- Unfold only the two named homotopy-cartesian predicates, then apply reindexing.
  unfold IsHomotopyCartesianLeftOp IsHomotopyCartesian
  simpa only [spanCone_whisker_walkingSpanOpEquiv] using
    (isHomotopyLimitCone_reindex_iff W L LJ (cospanDiagramLocalization W LJ)
      walkingSpanOpEquiv (spanCone S))

/-- Homotopy-cocartesianness of a square in the flipped-span convention used in the resolution
arguments below. -/
private abbrev IsHomotopyCocartesianFlipped (W : MorphismProperty C) (L : C ⥤ D)
    [L.IsLocalization W]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory WalkingSpan)]
    (S : Square C) : Prop :=
  IsHomotopyCocartesian W L LJ S.flip

/-- Homotopy-cocartesianness of a square is homotopy-cartesianness of its unopposite. -/
private theorem isHomotopyCocartesianFlipped_unop_iff {W : MorphismProperty Cᵒᵖ}
    {LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ} [LJ.IsLocalization (W.functorCategory WalkingSpan)]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization W] (S : Square Cᵒᵖ) :
    IsHomotopyCocartesianFlipped W L LJ S ↔
      IsHomotopyCartesianLeftOp W.unop L.rightOp (diagramLocalizationLeftOp W LJ) S.unop := by
  -- Unfold the three named predicates and the opposite cone before applying duality.
  unfold IsHomotopyCocartesianFlipped IsHomotopyCocartesian IsHomotopyCartesianLeftOp spanCone
  rw [unop_op]
  exact isHomotopyColimitCocone_leftOp_iff W LJ L S.flip.pushoutCocone

/-- Homotopy-cartesianness of a square is homotopy-cocartesianness of its opposite. -/
private theorem isHomotopyCartesianLeftOp_op_iff {W : MorphismProperty Cᵒᵖ}
    {LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ} [LJ.IsLocalization (W.functorCategory WalkingSpan)]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization W] (S : Square C) :
    IsHomotopyCartesianLeftOp W.unop L.rightOp (diagramLocalizationLeftOp W LJ) S ↔
      IsHomotopyCocartesianFlipped W L LJ S.op := by
  simpa only [op_unop] using
    (isHomotopyCocartesianFlipped_unop_iff LJ L S.op).symm

/-- The direct cospan form of homotopy-cartesianness is homotopy-cocartesianness of the opposite
square. -/
theorem isHomotopyCartesian_op_iff {W : MorphismProperty Cᵒᵖ}
    {LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ} [LJ.IsLocalization (W.functorCategory WalkingSpan)]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization W] (S : Square C) :
    IsHomotopyCartesian W.unop L.rightOp
      (cospanDiagramLocalization W.unop (diagramLocalizationLeftOp W LJ)) S ↔
        IsHomotopyCocartesian W L LJ S.op := by
  rw [← isHomotopyCartesianLeftOp_iff, isHomotopyCartesianLeftOp_op_iff]
  exact isHomotopyCocartesian_flip_iff

end CategoryTheory.Square


private lemma isCofibrant_op [ModelCategory C] {X : C} (hX : IsFibrant X) :
    IsCofibrant (Opposite.op X) := by
  rw [isCofibrant_iff_of_isInitial (terminal.from X).op
    (initialOpOfTerminal terminalIsTerminal), cofibration_op_iff]
  exact hX

namespace CategoryTheory.Square

variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- A pullback square whose sides are fibrations between fibrant objects. -/
structure IsFibrantPullback (S : Square C) [ModelCategory C] : Prop where
  isPullback : IsPullback S.f₁₃ S.f₁₂ S.f₃₄ S.f₂₄
  fibrant₁ : IsFibrant S.X₁
  fibrant₂ : IsFibrant S.X₂
  fibrant₃ : IsFibrant S.X₃
  fibrant₄ : IsFibrant S.X₄
  fibration₁₂ : Fibration S.f₁₂
  fibration₁₃ : Fibration S.f₁₃
  fibration₂₄ : Fibration S.f₂₄
  fibration₃₄ : Fibration S.f₃₄

/-- The opposite of a fibrant pullback square is a cofibrant pushout square. -/
lemma IsFibrantPullback.op [ModelCategory C] {S : Square C}
    (h : IsFibrantPullback S) : IsCofibrantPushout (S.op) := by
  exact
    { isPushout := h.isPullback.op.flip
      cofibrant₁ := isCofibrant_op h.fibrant₄
      cofibrant₂ := isCofibrant_op h.fibrant₂
      cofibrant₃ := isCofibrant_op h.fibrant₃
      cofibrant₄ := isCofibrant_op h.fibrant₁
      cofibration₁₂ := (cofibration_op_iff _).2 h.fibration₂₄
      cofibration₁₃ := (cofibration_op_iff _).2 h.fibration₃₄
      cofibration₂₄ := (cofibration_op_iff _).2 h.fibration₁₂
      cofibration₃₄ := (cofibration_op_iff _).2 h.fibration₁₃ }

/-- A pullback square with fibration sides between fibrant objects is homotopy cartesian. -/
theorem IsFibrantPullback.isHomotopyCartesian [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : Square C} (h : IsFibrantPullback S) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) S := by
  apply (isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L S).2
  exact h.op.isHomotopyCocartesian L LJ

/-- A square whose horizontal maps are weak equivalences is homotopy cartesian. -/
theorem isHomotopyCartesian_of_weakEquivalence_horizontal [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : Square C} (h₁₂ : WeakEquivalence S.f₁₂)
    (h₃₄ : WeakEquivalence S.f₃₄) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) S := by
  apply (isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L S).2
  exact isHomotopyCocartesian_of_weakEquivalence_vertical L LJ
    ((weakEquivalences_op_iff _).2 h₃₄) ((weakEquivalences_op_iff _).2 h₁₂)

/-- A square whose vertical maps are weak equivalences is homotopy cartesian. -/
theorem isHomotopyCartesian_of_weakEquivalence_vertical [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : Square C} (h₁₃ : WeakEquivalence S.f₁₃)
    (h₂₄ : WeakEquivalence S.f₂₄) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) S := by
  apply (isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L S).2
  exact isHomotopyCocartesian_of_weakEquivalence_horizontal L LJ
    ((weakEquivalences_op_iff _).2 h₂₄) ((weakEquivalences_op_iff _).2 h₁₃)

/-- In a homotopy-cartesian square, weakness of the right map implies weakness of the left. -/
theorem weakEquivalence_left_of_isHomotopyCartesian [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : Square C}
    (hS : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) S)
    (h₂₄ : WeakEquivalence S.f₂₄) : WeakEquivalence S.f₁₃ := by
  apply (weakEquivalences_op_iff S.f₁₃).1
  exact weakEquivalence_bottom_of_isHomotopyCocartesian L LJ
    ((isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L S).1 hS)
    ((weakEquivalences_op_iff _).2 h₂₄)

/-- In a homotopy-cartesian square, weakness of the bottom map implies weakness of the top. -/
theorem weakEquivalence_top_of_isHomotopyCartesian [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : Square C}
    (hS : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) S)
    (h₃₄ : WeakEquivalence S.f₃₄) : WeakEquivalence S.f₁₂ := by
  apply (weakEquivalences_op_iff S.f₁₂).1
  exact weakEquivalence_right_of_isHomotopyCocartesian L LJ
    ((isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L S).1 hS)
    ((weakEquivalences_op_iff _).2 h₃₄)

namespace HorizontalRectangle

/-- The opposite of a horizontal rectangle. -/
private def op (R : HorizontalRectangle C) : HorizontalRectangle Cᵒᵖ where
  X₁ := Opposite.op R.X₆
  X₂ := Opposite.op R.X₅
  X₃ := Opposite.op R.X₄
  X₄ := Opposite.op R.X₃
  X₅ := Opposite.op R.X₂
  X₆ := Opposite.op R.X₁
  f₁₂ := R.f₅₆.op
  f₂₃ := R.f₄₅.op
  f₁₄ := R.f₃₆.op
  f₂₅ := R.f₂₅.op
  f₃₆ := R.f₁₄.op
  f₄₅ := R.f₂₃.op
  f₅₆ := R.f₁₂.op
  leftFac := Quiver.Hom.unop_inj R.rightFac.symm
  rightFac := Quiver.Hom.unop_inj R.leftFac.symm

private lemma leftSquare_op (R : HorizontalRectangle C) :
    leftSquare (op R) = flip ((rightSquare R).op) := by
  cases R
  -- All fields of the opposite rectangle and square are definitionally the displayed fields.
  rfl

private lemma rightSquare_op (R : HorizontalRectangle C) :
    rightSquare (op R) = flip ((leftSquare R).op) := by
  cases R
  -- All fields of the opposite rectangle and square are definitionally the displayed fields.
  rfl

private lemma compositeSquare_op (R : HorizontalRectangle C) :
    compositeSquare (op R) = flip ((compositeSquare R).op) := by
  cases R
  -- All fields of the opposite rectangle and square are definitionally the displayed fields.
  rfl

/-- With the right square, which contains the terminal corner, homotopy cartesian,
the left square is homotopy cartesian exactly when the actual composite rectangle is. -/
theorem isHomotopyCartesian_left_iff_composite [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hR : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) (rightSquare R)) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) (leftSquare R) ↔
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) (compositeSquare R) := by
  have hR' : IsHomotopyCocartesian (weakEquivalences Cᵒᵖ) L LJ
      (leftSquare (op R)) := by
    rw [leftSquare_op]
    exact (isHomotopyCocartesian_flip_iff L LJ _).2
      ((isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L (rightSquare R)).1 hR)
  have h := isHomotopyCocartesian_right_iff_composite L LJ (op R) hR'
  rw [rightSquare_op, compositeSquare_op,
    ← isHomotopyCocartesian_flip_iff L LJ ((leftSquare R).op),
    ← isHomotopyCocartesian_flip_iff L LJ ((compositeSquare R).op)] at h
  rw [isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L,
    isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L]
  exact h

/-- Pasting homotopy-cartesian squares horizontally. -/
theorem isHomotopyCartesian_composite_of_left [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hR : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) (rightSquare R))
    (hL : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) (leftSquare R)) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) (compositeSquare R) :=
  (isHomotopyCartesian_left_iff_composite L LJ R hR).1 hL

/-- Cancelling the terminal-corner square in horizontal pasting. -/
theorem isHomotopyCartesian_left_of_composite [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hR : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) (rightSquare R))
    (hC : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) (compositeSquare R)) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (cospanDiagramLocalization (weakEquivalences Cᵒᵖ).unop
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)) (leftSquare R) :=
  (isHomotopyCartesian_left_iff_composite L LJ R hR).2 hC

end HorizontalRectangle

end CategoryTheory.Square
