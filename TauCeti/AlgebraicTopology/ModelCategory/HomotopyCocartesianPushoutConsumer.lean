/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPushout

/-!
# Consumers of homotopy-cocartesian pushout squares

The identity square on a cofibrant object is a genuine cofibrant pushout square. Applying the
characterization to the initial object gives an explicit localized-square isomorphism in every
model category. The transpose consumers use both directions and the actual round trip.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ vDS uDS

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
  {DS : Type uDS} [Category.{vDS} DS]

/-- The identity square on a cofibrant object is a cofibrant pushout square. -/
lemma isCofibrantPushout_id (X : C) [IsCofibrant X] :
    IsCofibrantPushout (id X) := by
  have hX : IsCofibrant X := inferInstance
  exact
    { isPushout := CategoryTheory.IsPushout.of_id_fst
      cofibrant_initial := by change IsCofibrant X; exact hX
      cofibrant_left := by change IsCofibrant X; exact hX
      cofibrant_right := by change IsCofibrant X; exact hX
      cofibrant_terminal := by change IsCofibrant X; exact hX
      cofibration_top := by change Cofibration (𝟙 X); infer_instance
      cofibration_left := by change Cofibration (𝟙 X); infer_instance
      cofibration_bottom := by change Cofibration (𝟙 X); infer_instance
      cofibration_right := by change Cofibration (𝟙 X); infer_instance }

/-- The identity square on the initial object is an explicit cofibrant pushout square. -/
lemma initial_isCofibrantPushout_id : IsCofibrantPushout (id (⊥_ C)) := by
  let _ : IsCofibrant (⊥_ C) := by
    rw [isCofibrant_iff_of_isInitial (𝟙 (⊥_ C)) initialIsInitial]
    infer_instance
  exact isCofibrantPushout_id (⊥_ C)

/-- Ordinary-import consumer of the cofibrant-pushout theorem, specialized to identities. -/
theorem id_isHomotopyCocartesian_cofibrantPushout [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (X : C) [IsCofibrant X] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (id X) :=
  isHomotopyCocartesian_of_isCofibrantPushout L LJ (id X) (isCofibrantPushout_id X)

/-- A genuine localized-square isomorphism to a cofibrant pushout detects the homotopy-colimit
property; this consumes the `Iso`, not just its four underlying objects. -/
theorem isHomotopyCocartesian_of_localizedIso_cofibrantPushout
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (LS : CommutativeSquare C ⥤ DS) [LS.IsLocalization (weakEquivalences _)]
    {S P : CommutativeSquare C} (hP : IsCofibrantPushout P)
    (e : LS.obj S ≅ LS.obj P) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S :=
  (isHomotopyCocartesian_iff_exists_isCofibrantPushout_iso L LJ LS S).2
    ⟨P, hP, ⟨e⟩⟩

/-- Explicit non-vacuity for the localized-`Iso` characterization in the canonical homotopy
category of commutative squares. -/
theorem initial_exists_localized_cofibrantPushoutIso [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] :
    ∃ P : CommutativeSquare C, IsCofibrantPushout P ∧
      Nonempty ((weakEquivalences (CommutativeSquare C)).Q.obj (id (⊥_ C)) ≅
        (weakEquivalences (CommutativeSquare C)).Q.obj P) :=
  (isHomotopyCocartesian_iff_exists_isCofibrantPushout_iso L LJ
    (weakEquivalences (CommutativeSquare C)).Q (id (⊥_ C))).1
      (isHomotopyCocartesian_of_isCofibrantPushout L LJ (id (⊥_ C))
        initial_isCofibrantPushout_id)

omit [ModelCategory C] in
/-- The transpose round trip, specialized to an actual square rather than an opposite square. -/
lemma transpose_roundtrip_consumer (S : CommutativeSquare C) :
    transpose (transpose S) = S := transpose_transpose S

/-- Explicit non-vacuity for the forward transpose direction. -/
theorem initial_transpose_isHomotopyCocartesian [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (LS : CommutativeSquare C ⥤ DS) [LS.IsLocalization (weakEquivalences _)] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (transpose (id (⊥_ C))) :=
  (isHomotopyCocartesian_transpose_iff L LJ LS (id (⊥_ C))).1
    (isHomotopyCocartesian_of_isCofibrantPushout L LJ (id (⊥_ C))
      initial_isCofibrantPushout_id)

/-- Explicit consumer of the reverse transpose direction, transported back along the round trip. -/
theorem initial_of_transpose_isHomotopyCocartesian [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (LS : CommutativeSquare C ⥤ DS) [LS.IsLocalization (weakEquivalences _)]
    (h : IsHomotopyCocartesian (weakEquivalences C) L LJ (transpose (id (⊥_ C)))) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (id (⊥_ C)) :=
  (isHomotopyCocartesian_transpose_iff L LJ LS (id (⊥_ C))).2 h

end HomotopicalAlgebra.Projective.CommutativeSquare
