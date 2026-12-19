/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicFactorization

/-!
# Genuine recovery of the original comonad

The normalized first factor and the raw factorization endofunctor have the same objects. We
compare their maps by the explicit computation rules and package the comparison as a natural
isomorphism. Compatibility with counit and comultiplication then gives comonad isomorphisms,
rather than an assertion of equality based only on normalization.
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

/-- The raw first-factor and normalized endofunctors agree on objects and on every square. -/
theorem firstFactorFunctorEq :
    (D.factorizationData hi hp).lFun = D.normalizedComonad.toFunctor :=
  Functor.hext (fun f => D.factorizationLFunctorObj hi hp f)
    (fun _ _ φ => heq_of_eq (D.factorizationMap hi hp φ))

/-- Componentwise heterogeneous equality of natural transformations after functor equality. -/
lemma natTrans_heq_of_functor_eq {A B : Type u} [Category.{v} A] [Category.{v} B]
    {F F' : A ⥤ B} (hF : F = F') {G G' : A ⥤ B} (hG : G = G')
    (α : F ⟶ G) (β : F' ⟶ G') (h : ∀ X, α.app X ≍ β.app X) : α ≍ β := by
  cases hF
  cases hG
  apply heq_of_eq
  ext X
  exact eq_of_heq (h X)

/-- The full raw comonad agrees with normalization, including counit and comultiplication. -/
theorem factorizationComonad_eq_normalized :
    (D.factorizationComonad hi hp).toComonad = D.normalizedComonad := by
  let M := (D.factorizationComonad hi hp).toComonad
  let N := D.normalizedComonad
  have hF : M.toFunctor = N.toFunctor := D.firstFactorFunctorEq hi hp
  have hFF : M.toFunctor ⋙ M.toFunctor = N.toFunctor ⋙ N.toFunctor :=
    congrArg (fun T : Arrow C ⥤ Arrow C => T ⋙ T) hF
  have hε : M.ε ≍ N.ε := natTrans_heq_of_functor_eq hF rfl M.ε N.ε
    (fun f => heq_of_eq (D.factorizationCopoint hi hp f))
  have hδ : M.δ ≍ N.δ := natTrans_heq_of_functor_eq hF hFF M.δ N.δ
    (fun f => heq_of_eq (D.factorizationComonad_δ hi hp f))
  change M = N
  generalize hM : M = M' at hF hε hδ ⊢
  generalize hN : N = N' at hF hε hδ ⊢
  cases M' with
  | mk Mto Mε Mδ Mco Mlc Mrc =>
    cases N' with
    | mk Nto Nε Nδ Nco Nlc Nrc =>
      congr <;> apply proof_irrel_heq

/-- The raw first-factor comonad is genuinely isomorphic to the normalized comonad. -/
def factorizationComonadIsoNormalized :
    (D.factorizationComonad hi hp).toComonad ≅ D.normalizedComonad :=
  eqToIso (D.factorizationComonad_eq_normalized hi hp)

/-- The original comonad is recovered by a genuine comonad isomorphism. -/
def comonadIsoFactorizationComonad :
    G ≅ (D.factorizationComonad hi hp).toComonad :=
  D.normalizationComonadIso.trans (D.factorizationComonadIsoNormalized hi hp).symm

end CategoryTheory.Comonad.ArrowSourceConnected

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open CategoryTheory.Comonad
open TauCeti StrictDoubleCategory DoubleCategoryStruct

universe s w

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)

/-- The concrete raw comonad is isomorphic to the normalized source comonad. -/
noncomputable def topSourceComonadIsoNormalized :
    (P.topSourceComonad H V U).toComonad ≅ P.normalizedComonad H V U :=
  P.sourceConnectedData.factorizationComonadIsoNormalized
    (fun _ => by trivial) (fun _ => by trivial)

/-- The original adjunction comonad is recovered by a genuine comonad isomorphism. -/
noncomputable def originalComonadIsoTopSourceComonad :
    P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad :=
  (P.normalizedComonadIso H V U).trans (P.topSourceComonadIsoNormalized H V U).symm

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
