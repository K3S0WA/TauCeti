/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicPresentation
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraProp4

/-!
# The raw first-factor comonad in source-connected recognition

Source normalization determines a functorial factorization. Its first-factor endofunctor agrees
with the normalized comonad on objects and on every square. We expose the resulting raw
`FactorizationComonad`. Separately, `originalComonadIsoNormalized` relates the original
adjunction comonad to its normalization; no separate isomorphism is asserted from the raw
first-factor comonad to the normalized or original comonads. Vertical composition is still
required separately.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Comonad.ArrowSourceConnected

open CategoryTheory
open CategoryTheory.MorphismProperty
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type u} [Category.{v} C] {G : Comonad (Arrow C)}
  (D : ArrowSourceConnected G) {L R : MorphismProperty C}
  (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
  (hp : ∀ f : Arrow C, R (D.factorizationP.app f))

/-- The normalized factorization's first-factor map is the normalized comonad map. -/
lemma factorizationMap {f g : Arrow C} (φ : f ⟶ g) :
    (D.factorizationData hi hp).lFun.map φ = D.normalizedComonad.map φ := by
  apply Arrow.hom_ext
  · exact (D.normalizedComonad_map_left φ).symm
  · rfl

/-- The factorization copoint is exactly the normalized comonad counit. -/
lemma factorizationCopoint (f : Arrow C) :
    (D.factorizationData hi hp).copoint.app f = D.normalizedComonad.ε.app f := by
  apply Arrow.hom_ext
  · exact (D.normalizedComonad_ε_app_left f).symm
  · rfl

/-- The normalized factorization and normalized comonad have the same object at every arrow. -/
lemma factorizationLFunctorObj (f : Arrow C) :
    (D.factorizationData hi hp).lFun.obj f = D.normalizedComonad.obj f := rfl

/-- The full raw first-factor comonad induced by source normalization. -/
def factorizationComonad : FactorizationComonad (D.factorizationData hi hp) where
  δ := {
    app f := D.normalizedComonad.δ.app f
    naturality f g φ := by
      apply Arrow.hom_ext
      · have h := congrArg Arrow.Hom.left (D.normalizedComonad.δ.naturality φ)
        simpa only [Arrow.comp_left, lFun_map_left, D.normalizedComonad_map_left,
          normalizedComonad_obj_left, D.factorizationLFunctorObj hi hp,
          D.factorizationMap hi hp, Functor.comp_map, Functor.comp_obj] using h
      · have h := congrArg Arrow.Hom.right (D.normalizedComonad.δ.naturality φ)
        simpa only [Arrow.comp_right, lFun_map_right, factorizationZ_map,
          D.factorizationLFunctorObj hi hp, D.factorizationMap hi hp,
          Functor.comp_map, Functor.comp_obj] using h }
  left_counit f := by
    rw [D.factorizationCopoint hi hp]
    apply Arrow.hom_ext
    · change (D.normalizedComonad.δ.app f).left ≫
        (D.normalizedComonad.ε.app (D.normalizedComonad.obj f)).left =
          𝟙 (D.normalizedComonad.obj f).left
      exact congrArg Arrow.Hom.left (D.normalizedComonad.left_counit f)
    · change (D.normalizedComonad.δ.app f).right ≫
        (D.normalizedComonad.ε.app (D.normalizedComonad.obj f)).right =
          𝟙 (D.normalizedComonad.obj f).right
      exact congrArg Arrow.Hom.right (D.normalizedComonad.left_counit f)
  right_counit f := by
    rw [D.factorizationMap hi hp, D.factorizationCopoint hi hp]
    apply Arrow.hom_ext
    · change (D.normalizedComonad.δ.app f).left ≫
        (D.normalizedComonad.map (D.normalizedComonad.ε.app f)).left =
          𝟙 (D.normalizedComonad.obj f).left
      exact congrArg Arrow.Hom.left (D.normalizedComonad.right_counit f)
    · change (D.normalizedComonad.δ.app f).right ≫
        (D.normalizedComonad.map (D.normalizedComonad.ε.app f)).right =
          𝟙 (D.normalizedComonad.obj f).right
      exact congrArg Arrow.Hom.right (D.normalizedComonad.right_counit f)
  coassoc f := by
    have h := D.normalizedComonad.coassoc f
    apply Arrow.hom_ext
    · simpa only [Arrow.comp_left, lFun_map_left, D.normalizedComonad_map_left,
        normalizedComonad_obj_left, D.factorizationMap hi hp,
        D.factorizationLFunctorObj hi hp, Functor.comp_obj, NatTrans.hcomp_app] using
        congrArg Arrow.Hom.left h
    · simpa only [Arrow.comp_right, lFun_map_right, factorizationZ_map,
        D.factorizationMap hi hp, D.factorizationLFunctorObj hi hp, Functor.comp_obj,
        NatTrans.hcomp_app] using congrArg Arrow.Hom.right h

@[simp] lemma factorizationComonad_δ (f : Arrow C) :
    (D.factorizationComonad hi hp).δ.app f = D.normalizedComonad.δ.app f := by
  with_unfolding_all rfl

/-- The normalized first-factor copoint has identity source component. -/
lemma factorizationComonad_counit_left (f : Arrow C) :
    ((D.factorizationComonad hi hp).toComonad.ε.app f).left = 𝟙 f.left :=
  (congrArg Arrow.Hom.left (D.factorizationCopoint hi hp f)).trans
    (D.normalizedComonad_ε_app_left f)

end CategoryTheory.Comonad.ArrowSourceConnected

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open CategoryTheory.Comonad
open CategoryTheory.MorphismProperty.FunctorialFactorizationData
open TauCeti StrictDoubleCategory DoubleCategoryStruct

universe s w

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)

/-- The concrete raw first-factor comonad on the normalized top-class factorization. -/
noncomputable def topSourceComonad : FactorizationComonad (P.topSourceFactorizationData H V U) :=
  P.sourceConnectedData.factorizationComonad (fun _ => by trivial) (fun _ => by trivial)

/-- The original strict adjunction comonad still has its genuine normalization isomorphism. -/
noncomputable abbrev originalComonadIsoNormalized :
    P.adj.toComonad ≅ P.normalizedComonad H V U := P.normalizedComonadIso H V U

/-- Public delta computation for the original concrete raw comonad. -/
theorem topSourceComonad_δ (f : CArrow H) :
    (P.topSourceComonad H V U).δ.app f = (P.normalizedComonad H V U).δ.app f :=
  P.sourceConnectedData.factorizationComonad_δ (fun _ => by trivial) (fun _ => by trivial) f

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
