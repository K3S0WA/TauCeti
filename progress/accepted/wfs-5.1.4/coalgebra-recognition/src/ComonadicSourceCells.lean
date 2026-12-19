/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicNormalizedCells

/-!
# Identity-map and source cells for normalized first-factor coalgebras

The original strict co-EM comparison already supplies full source-connected coalgebra morphisms.
We transport those actual morphisms through the chosen comonad isomorphism.  Both underlying
squares and both identity/source compatibility equations are preserved unchanged.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open CategoryTheory.Comonad
open CategoryTheory.MorphismProperty.FunctorialFactorizationData
open TauCeti StrictDoubleCategory DoubleCategoryStruct

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)
  {L R : @MorphismProperty C H.toCategoryStruct}
  {G : @FunctorialFactorizationData C H L R}
  (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)

/-- The chosen original identity agrees with the original source-connected identity coalgebra. -/
theorem originalIdentity_eq_sourceIdentity (X : C) :
    P.originalIdentity H V U X = P.sourceConnectedData.identityCoalgebra X := by
  with_unfolding_all rfl

/-- Transport the original full horizontal identity-map coalgebra morphism. -/
noncomputable def normalizedIdentityHom {X Y : C} (p : Edge H X Y) :
    transportCoalgebra e (P.originalIdentity H V U X) ⟶
      transportCoalgebra e (P.originalIdentity H V U Y) := by
  rw [P.originalIdentity_eq_sourceIdentity H V U X,
    P.originalIdentity_eq_sourceIdentity H V U Y]
  exact transportHom e (P.sourceConnectedData.identityMapHom p)

/-- The transported identity map retains exactly the ordinary square `(p,p)`. -/
theorem normalizedIdentityHom_f {X Y : C} (p : Edge H X Y) :
    (P.normalizedIdentityHom H V U K e p).f = identityArrowMap H p := by
  exact P.sourceConnectedData.identityMapHom_f p

/-- Every horizontal edge gives a full cell between normalized identity coalgebras. -/
theorem normalizedIdentityCell {X Y : C} (p : Edge H X Y) :
    FactorizationComonad.Cell (P.normalizedIdentity H V U K e X)
      (P.normalizedIdentity H V U K e Y) (identityArrowMap H p) where
  h := by
    have h := (P.normalizedIdentityHom H V U K e p).h
    rw [P.normalizedIdentityHom_f H V U K e p] at h
    exact h

/-- Transport the original distinguished source coalgebra morphism. -/
noncomputable def normalizedSourceHom {f : CArrow H} (a : ExactArrowCoalgebra H G K f) :
    transportCoalgebra e (P.originalIdentity H V U f.left) ⟶
      transportCoalgebra e (P.originalCoalgebra H V U K e a) := by
  rw [P.originalIdentity_eq_sourceIdentity H V U f.left]
  exact transportHom e (P.sourceConnectedData.sourceHom (P.originalCoalgebra H V U K e a))

/-- The transported source map has precisely the ordinary square `(1,f)`. -/
theorem normalizedSourceHom_f {f : CArrow H} (a : ExactArrowCoalgebra H G K f) :
    (P.normalizedSourceHom H V U K e a).f = sourceArrowMap H f := by
  exact P.sourceConnectedData.sourceHom_f (P.originalCoalgebra H V U K e a)

/-- Every exact-arrow coalgebra has its full source cell. -/
theorem normalizedSourceCell {f : CArrow H} (a : ExactArrowCoalgebra H G K f) :
    FactorizationComonad.Cell (P.normalizedIdentity H V U K e f.left) a
      (sourceArrowMap H f) where
  h := by
    have h := (P.normalizedSourceHom H V U K e a).h
    rw [P.normalizedSourceHom_f H V U K e a] at h
    have ha : (transportCoalgebra e (P.originalCoalgebra H V U K e a)).a = a.str :=
      transport_untransport_a e a.toCoalgebra
    rw [ha] at h
    exact h

/-- The original source cell in the primitive hom-indexed `CoalgebraOn` interface. -/
theorem normalizedSourceCellOn {X Y : C} {f : Edge H X Y}
    (a : @FactorizationComonad.CoalgebraOn C H L R G K X Y f) :
    FactorizationComonad.Cell (P.normalizedIdentity H V U K e X) a
      (@Arrow.homMk C H _ _ (Hid H X) f (by simp [Hid])) :=
  P.normalizedSourceCell H V U K e (f := @Arrow.mk C H _ _ f) a

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
