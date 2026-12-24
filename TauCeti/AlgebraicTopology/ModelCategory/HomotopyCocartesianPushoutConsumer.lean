/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPushout

/-!
# Consumers of homotopy-cocartesian pushout squares

The identity square on a cofibrant object is an explicit cofibrant pushout. A second consumer
transports homotopy-cocartesianness across an arbitrary isomorphism in a localized category of
squares, using both directions of the cofibrant-pushout characterization. Initial-object examples
provide non-vacuity for the localized-isomorphism and transpose consumers.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ vDS uDS

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
  {DS : Type uDS} [Category.{vDS} DS]

/-- The identity square on a cofibrant object is a cofibrant pushout square. -/
theorem id_isCofibrantPushout [ModelCategory C] (X : C) [IsCofibrant X] :
    IsCofibrantPushout (id X) := by
  simp only [id]
  exact
    { isPushout := CategoryTheory.IsPushout.of_id_fst
      cofibrant₁ := by change IsCofibrant X; infer_instance
      cofibrant₂ := by change IsCofibrant X; infer_instance
      cofibrant₃ := by change IsCofibrant X; infer_instance
      cofibrant₄ := by change IsCofibrant X; infer_instance
      cofibration₁₂ := by change Cofibration (𝟙 X); infer_instance
      cofibration₁₃ := by change Cofibration (𝟙 X); infer_instance
      cofibration₂₄ := by change Cofibration (𝟙 X); infer_instance
      cofibration₃₄ := by change Cofibration (𝟙 X); infer_instance }

/-- The new cofibrant-pushout theorem applies to the identity square. -/
theorem id_isHomotopyCocartesian_of_cofibrantPushout [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (X : C) [IsCofibrant X] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (id X) :=
  (id_isCofibrantPushout X).isHomotopyCocartesian L LJ

/-- Explicit non-vacuity: the identity square on the initial object is a cofibrant pushout. -/
theorem initial_isCofibrantPushout [ModelCategory C] :
    IsCofibrantPushout (id (⊥_ C)) := by
  let _ : IsCofibrant (⊥_ C) := by
    rw [isCofibrant_iff_of_isInitial (𝟙 (⊥_ C)) initialIsInitial]
    infer_instance
  exact id_isCofibrantPushout (⊥_ C)

/-- Explicit non-vacuity of the cofibrant-pushout homotopy-cocartesian consumer. -/
theorem initial_isHomotopyCocartesian_of_cofibrantPushout [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (id (⊥_ C)) :=
  initial_isCofibrantPushout.isHomotopyCocartesian L LJ

/-- Homotopy-cocartesianness transports along an arbitrary isomorphism in a localized category
of commutative squares. The proof composes genuine localized isomorphisms and uses both directions
of the cofibrant-pushout characterization. -/
theorem isHomotopyCocartesian_of_localized_iso [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (LS : CommutativeSquare C ⥤ DS)
    [LS.IsLocalization (weakEquivalences (CommutativeSquare C))]
    {S T : CommutativeSquare C}
    (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S)
    (e : LS.obj T ≅ LS.obj S) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ T := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := (isHomotopyCocartesian_iff_iso_cofibrantPushout L LJ LS S).1 hS
  exact (isHomotopyCocartesian_iff_iso_cofibrantPushout L LJ LS T).2
    ⟨P, hP, ⟨e ≪≫ eP⟩⟩

/-- Explicit non-vacuity of the genuine localized-isomorphism consumer. -/
theorem initial_isHomotopyCocartesian_of_localized_iso [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (LS : CommutativeSquare C ⥤ DS)
    [LS.IsLocalization (weakEquivalences (CommutativeSquare C))] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (id (⊥_ C)) :=
  isHomotopyCocartesian_of_localized_iso L LJ LS
    (initial_isHomotopyCocartesian_of_cofibrantPushout L LJ) (Iso.refl _)

/-- The transpose of the initial identity square is also an explicit cofibrant pushout. -/
theorem transpose_initial_isCofibrantPushout [ModelCategory C] :
    IsCofibrantPushout (transpose (id (⊥_ C))) :=
  initial_isCofibrantPushout.transpose

/-- A round trip and the transpose equivalence, instantiated at an explicit nonempty example. -/
theorem initial_transpose_roundTrip_and_isHomotopyCocartesian [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] :
    transpose (transpose (id (⊥_ C))) = id (⊥_ C) ∧
      IsHomotopyCocartesian (weakEquivalences C) L LJ (transpose (id (⊥_ C))) :=
  ⟨transpose_transpose _, (isHomotopyCocartesian_transpose_iff L LJ _).1
    (initial_isHomotopyCocartesian_of_cofibrantPushout L LJ)⟩

end HomotopicalAlgebra.Projective.CommutativeSquare
