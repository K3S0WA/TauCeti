/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedColimitsConsumer
public import TauCeti.AlgebraicTopology.ModelCategory.HomotopySquare
public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Span
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite

/-!
# Identity homotopy-cocartesian and homotopy-cartesian squares

The identity square on a cofibrant object is homotopy cocartesian. The proof uses the identity
cofibrant resolution and the accepted characterization of homotopy-colimit cocones; it is not
the later general theorem about pushout squares. Dually, the identity square on a fibrant
object is homotopy cartesian. Specializing to initial and terminal objects gives explicit
non-vacuity in every model category.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization
open CategoryTheory.Functor

universe v u vD uD vDJ uDJ vJ uJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The identity square is an ordinary pushout square. -/
noncomputable def idIsColimit (X : C) : IsColimit (cocone (id X)) := by
  exact CategoryTheory.IsPushout.of_id_fst.isColimit

variable {J : Type uJ} [SmallCategory J]

private theorem isHomotopyColimitCocone_of_isColimit [ModelCategory C]
    [HasColimitsOfShape J C] [ModelCategory (J ⥤ C)]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (J ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory J)]
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (hF : IsCofibrant F) (c : Cocone F) (hc : IsColimit c) :
    IsHomotopyColimitCocone (weakEquivalences C) L LJ c := by
  apply (Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L LJ hW (𝟙 F) inferInstance hF c).2
  have hq : colimit.desc F ((Cocone.precompose (𝟙 F)).obj c) =
      ((colimit.isColimit F).coconePointUniqueUpToIso hc).hom := by
    apply colimit.hom_ext
    intro j
    simp
  rw [hq, weakEquivalence_iff]
  exact (weakEquivalences C).of_isIso _

private lemma id_span_isCofibrant [ModelCategory C] (X : C) [IsCofibrant X] :
    IsCofibrant (Limits.span (𝟙 X) (𝟙 X)) := by
  rw [Projective.isCofibrant_span_iff]
  have hX : IsCofibrant X := inferInstance
  refine ⟨⟨by simpa using hX, by simpa using hX, by simpa using hX⟩, ?_, ?_⟩ <;>
    change Cofibration (𝟙 X) <;> infer_instance

/-- The identity square on a cofibrant object is homotopy cocartesian. -/
theorem id_isHomotopyCocartesian [ModelCategory C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (X : C) [IsCofibrant X] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (id X) := by
  let _ : IsRightQuillen (Functor.const WalkingSpan : C ⥤ (WalkingSpan ⥤ C)) := by
    refine { fibrations_le := ?_, trivialFibrations_le := ?_ }
    · intro X Y f hf
      change fibrations (WalkingSpan ⥤ C) _
      rw [Projective.fibrations_span_def]
      exact fun _ ↦ hf
    · intro X Y f hf
      change trivialFibrations (WalkingSpan ⥤ C) _
      rw [Projective.trivialFibrations_span_eq]
      exact fun _ ↦ hf
  let _ : (colimConstAdj (J := WalkingSpan) (C := C)).IsQuillen := by
    rw [Adjunction.isQuillen_iff_isRightQuillen]
    infer_instance
  exact isHomotopyColimitCocone_of_isColimit L LJ Projective.weakEquivalences_span_def
    (id_span_isCofibrant X) (cocone (id X)) (idIsColimit X)

/-- The identity square on a fibrant object is homotopy cartesian, by opposite duality. -/
theorem id_isHomotopyCartesian [ModelCategory C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    (X : C) [IsFibrant X] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (id X) := by
  apply (isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L (id X)).2
  rw [op_id]
  let _ : IsCofibrant (Opposite.op X) := by
    rw [isCofibrant_iff_of_isInitial (terminal.from X).op
      (initialOpOfTerminal terminalIsTerminal), cofibration_op_iff]
    infer_instance
  exact id_isHomotopyCocartesian L LJ (Opposite.op X)

/-- Explicit non-vacuity: the identity square on the initial object is homotopy cocartesian. -/
theorem initial_isHomotopyCocartesian [ModelCategory C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (id (⊥_ C)) := by
  let _ : IsCofibrant (⊥_ C) := by
    rw [isCofibrant_iff_of_isInitial (𝟙 (⊥_ C)) initialIsInitial]
    infer_instance
  exact id_isHomotopyCocartesian L LJ (⊥_ C)

/-- Explicit non-vacuity: the identity square on the terminal object is homotopy cartesian. -/
theorem terminal_isHomotopyCartesian [ModelCategory C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (id (⊤_ C)) := by
  let _ : IsFibrant (⊤_ C) := by
    rw [isFibrant_iff_of_isTerminal (𝟙 (⊤_ C)) terminalIsTerminal]
    infer_instance
  exact id_isHomotopyCartesian L LJ (⊤_ C)

end HomotopicalAlgebra.Projective.CommutativeSquare
