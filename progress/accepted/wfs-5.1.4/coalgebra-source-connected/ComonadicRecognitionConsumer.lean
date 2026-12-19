/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicFactorization

/-!
# Ordinary-import consumer for source-connected coalgebra recognition support

Exercises carrier transport, exact source-square computations, normalized comonad recovery, the
raw factorization laws, and a concrete identity-comonad instance. This is deliberately a scoped
support consumer: no original AWFS comparison or strict-double iso is asserted.
-/

@[expose] public section

universe s v u w z

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open CategoryTheory.Comonad
open CategoryTheory.MorphismProperty.FunctorialFactorizationData
open TauCeti StrictDoubleCategory DoubleCategoryStruct

section Carrier

variable {C : Type u} [Category.{v} C] {G : Comonad C}

example (a : G.Coalgebra) {B : C} (e : a.A ≅ B) :
    (Comonad.Coalgebra.ofCarrierIso a e).a ≫ G.ε.app B = 𝟙 B :=
  (Comonad.Coalgebra.ofCarrierIso a e).counit

example (a : G.Coalgebra) {B : C} (e : a.A ≅ B) :
    (Comonad.Coalgebra.ofCarrierIso a e).a ≫ G.δ.app B =
      (Comonad.Coalgebra.ofCarrierIso a e).a ≫
        G.map (Comonad.Coalgebra.ofCarrierIso a e).a :=
  (Comonad.Coalgebra.ofCarrierIso a e).coassoc

example {a b : G.Coalgebra} {X Y : C} (e : a.A ≅ X) (e' : b.A ≅ Y)
    (f : a ⟶ b) : (Comonad.Coalgebra.mapOfCarrierIso e e' f).f =
      e.inv ≫ f.f ≫ e'.hom :=
  Comonad.Coalgebra.mapOfCarrierIso_f e e' f

end Carrier

section GenericCells

variable {C : Type u} [Category.{v} C] {B : Type z} [Category.{w} B]
  {L : B ⥤ Arrow C} {R : Arrow C ⥤ B} (adj : L ⊣ R)

example (cells : RawSourceCells adj) (inverse : StrictCoEMInverse adj)
    (a : adj.toComonad.Coalgebra) :
    (normalizedSourceViaInverse adj cells inverse a).f = sourceSquare a.A :=
  normalizedSourceViaInverse_f adj cells inverse a

example (cells : RawSourceCells adj) {X Y : C} (f : X ⟶ Y) :
    (cells.normalizedIdentityMap adj f).f = identityMap f :=
  cells.normalizedIdentityMap_f adj f

example (cells : RawSourceCells adj) (x : B) :
    (cells.normalizedSource adj x).f = sourceSquare ((Comonad.comparison adj).obj x).A :=
  cells.normalizedSource_f adj x

end GenericCells

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

noncomputable section

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)

/-- The final source-connected construction has exactly the original adjunction comonad. -/
example : ArrowSourceConnected P.adj.toComonad := P.sourceConnectedData H V U

/-- Full coassociativity of the original identity coalgebra is retained. -/
example (X : C) :
    P.sourceConnectedData.idStr X ≫ P.adj.toComonad.δ.app (Comonad.identityArrow X) =
      P.sourceConnectedData.idStr X ≫
        P.adj.toComonad.map (P.sourceConnectedData.idStr X) :=
  P.sourceConnectedData.idStr_coassoc X

/-- The horizontal identity-map compatibility is exact on original arrows. -/
example {X Y : C} (f : Edge H X Y) :
    P.sourceConnectedData.idStr X ≫ P.adj.toComonad.map (@Comonad.identityMap C H X Y f) =
      @Comonad.identityMap C H X Y f ≫ P.sourceConnectedData.idStr Y :=
  P.sourceConnectedData.idMap_h f

/-- The distinguished original source square has the expected coalgebra map equation. -/
example (a : P.adj.toComonad.Coalgebra) :
    P.sourceConnectedData.idStr a.A.left ≫
        P.adj.toComonad.map (Comonad.sourceSquare a.A) = Comonad.sourceSquare a.A ≫ a.a :=
  P.sourceConnectedData.source_h a

/-- The normalized comonad recovers the original one by a genuine comonad isomorphism. -/
example : P.adj.toComonad ≅ P.normalizedComonad H V U := P.normalizedComonadIso H V U

/-- The normalized counit is strictly source-preserving. -/
example (f : CArrow H) :
    ((P.normalizedComonad H V U).ε.app f).left = Hid H f.left :=
  P.normalizedComonad_counit_left H V U f

/-- The concrete factorization feeds exactly the accepted raw coalgebra input type. -/
noncomputable abbrev checkedTopSourceComonad :
    FactorizationComonad (P.topSourceFactorizationData H V U) :=
  P.topSourceComonad H V U

example (f : CArrow H) :
    (P.topSourceComonad H V U).δ.app f = (P.normalizedComonad H V U).δ.app f :=
  P.topSourceComonad_δ H V U f

example (f : CArrow H) :
    (P.topSourceComonad H V U).δ.app f ≫
        (P.topSourceFactorizationData H V U).copoint.app
          ((P.topSourceFactorizationData H V U).lFun.obj f) = 𝟙 _ :=
  (P.topSourceComonad H V U).left_counit f

example (f : CArrow H) :
    (P.topSourceComonad H V U).δ.app f ≫
        (P.topSourceFactorizationData H V U).lFun.map
          ((P.topSourceFactorizationData H V U).copoint.app f) = 𝟙 _ :=
  (P.topSourceComonad H V U).right_counit f

example (f : CArrow H) :
    (P.topSourceComonad H V U).δ.app f ≫
        (P.topSourceFactorizationData H V U).lFun.map
          ((P.topSourceComonad H V U).δ.app f) =
      (P.topSourceComonad H V U).δ.app f ≫
        (P.topSourceComonad H V U).δ.app
          ((P.topSourceFactorizationData H V U).lFun.obj f) :=
  (P.topSourceComonad H V U).coassoc f

end ComonadicPresentation
end
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

namespace CategoryTheory.Comonad.ArrowSourceConnected

open CategoryTheory
open CategoryTheory.MorphismProperty
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

/-- A genuine nonvacuous instance of the raw first-factor coalgebra reconstruction input. -/
noncomputable def identitySourceComonad {C : Type u} [Category.{v} C] :
    FactorizationComonad (identityComonadFactorizationData (C := C)) :=
  (ofIdentity (C := C)).factorizationComonad (fun _ => by trivial) (fun _ => by trivial)

example {C : Type u} [Category.{v} C] (f : Arrow C) :
    (identitySourceComonad (C := C)).δ.app f =
      ((ofIdentity (C := C)).normalizedComonad.δ.app f) :=
  ofIdentity.factorizationComonad_δ (fun _ => by trivial) (fun _ => by trivial) f

end CategoryTheory.Comonad.ArrowSourceConnected
