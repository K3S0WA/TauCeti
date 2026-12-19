/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDoubleCells

/-!
# Vertical pasting of coalgebra cells

The two-step composite lifting operation respects compatible squares. The first projected square
uses the lower square equation; the second projected square uses naturality of the upper
coalgebra's lifts. The final introduction rule therefore uses lifting naturality twice.

The intermediate `vCompOfRoundtrip` makes the general operation-reconstruction theorem an explicit
argument. The final assembly specializes it to the checked reconstruction theorem, rather than
adding any premise to an AWFS.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow

open CategoryTheory
open FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

/-- The full indexed coalgebra selected by a self-coherence proof of the two-step operation. -/
@[expose] def compOfCoherent {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) (h : (compOperation A f g).CoherentSelf) :
    CoalgebraArrow A X Z :=
  ofLiftOperation A (compOperation A f g) h

@[simp] lemma compOfCoherent_hom {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) (h : (compOperation A f g).CoherentSelf) :
    (compOfCoherent A f g h).hom = f.hom ≫ g.hom := rfl

namespace Cell

/-- The first two-step lift square for a vertically pasted pair is the upper coalgebra
morphism followed by the target's first square. -/
theorem compFirstSquare_vComp {a b c d e f : C} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : CoalgebraArrow A a c} {m : CoalgebraArrow A b d}
    {n : CoalgebraArrow A c e} {t : CoalgebraArrow A d f}
    (α : Cell A p q l m) (β : Cell A q r n t)
    (w : (l.hom ≫ n.hom) ≫ r = p ≫ (m.hom ≫ t.hom))
    (b : A.toMonad.Algebra) (σ : Arrow.mk (m.hom ≫ t.hom) ⟶ b.A) :
    compFirstSquare A l n b
        (Arrow.homMk (f := Arrow.mk (l.hom ≫ n.hom)) (g := Arrow.mk (m.hom ≫ t.hom))
          p r w.symm ≫ σ) =
      α.arrowHom ≫ compFirstSquare A m t b σ := by
  apply Arrow.hom_ext
  · rfl
  · change n.hom ≫ r ≫ σ.right = q ≫ t.hom ≫ σ.right
    rw [← Category.assoc, β.w, Category.assoc]

/-- The second two-step lift square for a vertically pasted pair is the lower coalgebra
morphism followed by the target's second square. -/
theorem compSecondSquare_vComp {a b c d e f : C} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : CoalgebraArrow A a c} {m : CoalgebraArrow A b d}
    {n : CoalgebraArrow A c e} {t : CoalgebraArrow A d f}
    (α : Cell A p q l m) (β : Cell A q r n t)
    (w : (l.hom ≫ n.hom) ≫ r = p ≫ (m.hom ≫ t.hom))
    (b : A.toMonad.Algebra) (σ : Arrow.mk (m.hom ≫ t.hom) ⟶ b.A) :
    compSecondSquare A l n b
        (Arrow.homMk (f := Arrow.mk (l.hom ≫ n.hom)) (g := Arrow.mk (m.hom ≫ t.hom))
          p r w.symm ≫ σ) =
      β.arrowHom ≫ compSecondSquare A m t b σ := by
  apply Arrow.hom_ext
  · change (LiftOperation.ofCoalgebraArrow A l).lift b
      (compFirstSquare A l n b
        (Arrow.homMk (f := Arrow.mk (l.hom ≫ n.hom)) (g := Arrow.mk (m.hom ≫ t.hom))
          p r w.symm ≫ σ)) = q ≫ (LiftOperation.ofCoalgebraArrow A m).lift b
        (compFirstSquare A m t b σ)
    calc
      _ = (LiftOperation.ofCoalgebraArrow A l).lift b
          (α.toHom.arrowHom ≫ compFirstSquare A m t b σ) :=
        congrArg ((LiftOperation.ofCoalgebraArrow A l).lift b)
          (compFirstSquare_vComp A α β w b σ)
      _ = _ := liftMap_naturality_coalgebra A α.toHom b (compFirstSquare A m t b σ)
  · rfl

/-- Vertical pasting, given the general operation/reconstruction roundtrip. -/
theorem vCompOfRoundtrip
    (roundtrip : ∀ {X Y : C} {hom : X ⟶ Y} (o : LiftOperation A (Arrow.mk hom))
      (h : o.CoherentSelf),
      LiftOperation.ofCoalgebraArrow A (ofLiftOperation A o h) = o)
    {a b c d e f : C} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : CoalgebraArrow A a c} {m : CoalgebraArrow A b d}
    {n : CoalgebraArrow A c e} {t : CoalgebraArrow A d f}
    (hl : (compOperation A l n).CoherentSelf) (hm : (compOperation A m t).CoherentSelf)
    (α : Cell A p q l m) (β : Cell A q r n t) :
    Cell A p r (compOfCoherent A l n hl) (compOfCoherent A m t hm) := by
  have w : (l.hom ≫ n.hom) ≫ r = p ≫ (m.hom ≫ t.hom) := by
    calc
      (l.hom ≫ n.hom) ≫ r = l.hom ≫ n.hom ≫ r := Category.assoc _ _ _
      _ = l.hom ≫ q ≫ t.hom := congrArg (fun k ↦ l.hom ≫ k) β.w
      _ = (l.hom ≫ q) ≫ t.hom := (Category.assoc _ _ _).symm
      _ = (p ≫ m.hom) ≫ t.hom := congrArg (fun k ↦ k ≫ t.hom) α.w
      _ = p ≫ m.hom ≫ t.hom := Category.assoc _ _ _
  apply Cell.ofLiftNaturality A w
  intro b σ
  have hleft : LiftOperation.ofCoalgebraArrow A (compOfCoherent A l n hl) =
      compOperation A l n := roundtrip (compOperation A l n) hl
  have hright : LiftOperation.ofCoalgebraArrow A (compOfCoherent A m t hm) =
      compOperation A m t := roundtrip (compOperation A m t) hm
  rw [hleft, hright]
  change (LiftOperation.ofCoalgebraArrow A n).lift b
      (compSecondSquare A l n b
        (Arrow.homMk (f := Arrow.mk (l.hom ≫ n.hom)) (g := Arrow.mk (m.hom ≫ t.hom))
          p r w.symm ≫ σ)) =
    r ≫ (LiftOperation.ofCoalgebraArrow A t).lift b (compSecondSquare A m t b σ)
  rw [compSecondSquare_vComp A α β w b σ]
  exact liftMap_naturality_coalgebra A β.toHom b (compSecondSquare A m t b σ)

end Cell

end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow
