/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDouble

/-!
# General coherence of composite coalgebra lifting operations

The two-step lifting operation on a composite of full first-factor coalgebras satisfies the general
form of Bourke--Garner's condition (2.9). The proof compares the first and second squares in the
composite lift with the coherent squares of its factors. Specializing at the unit square gives a
full coalgebra on the composite arrow.

## Main declarations

* `CoalgebraArrow.compFirstSquare_coherentSquareAt` and
  `CoalgebraArrow.compSecondSquare_coherentSquareAt`: the two projected square identities.
* `CoalgebraArrow.generalCoherent_compOperation`: general coherence of the two-step operation.
* `CoalgebraArrow.comp`: the reconstructed full indexed coalgebra on a composite.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow

open CategoryTheory
open FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

/-- The first square for the coherent composite square is the coherent first square of the upper
coalgebra. Its bottom component is the left triangle for the second lift. -/
theorem compFirstSquare_coherentSquareAt {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) (k : Arrow C)
    (σ : Arrow.mk (f.hom ≫ g.hom) ⟶ (LiftOperation.freeAlgebra A k).A) :
    compFirstSquare A f g (LiftOperation.freeAlgebra A (A.fact.lFun.obj k))
        (coherentSquareAt A (compOperation A f g) k σ) =
      coherentSquareAt A (LiftOperation.ofCoalgebraArrow A f) k
        (compFirstSquare A f g (LiftOperation.freeAlgebra A k) σ) := by
  apply Arrow.hom_ext
  · rfl
  · -- Expose only the two square projections and the defining second lift of `compOperation`.
    change g.hom ≫ (LiftOperation.ofCoalgebraArrow A g).lift (LiftOperation.freeAlgebra A k)
        (compSecondSquare A f g (LiftOperation.freeAlgebra A k) σ) =
      (LiftOperation.ofCoalgebraArrow A f).lift (LiftOperation.freeAlgebra A k)
        (compFirstSquare A f g (LiftOperation.freeAlgebra A k) σ)
    exact (LiftOperation.ofCoalgebraArrow A g).fac_left (LiftOperation.freeAlgebra A k)
      (compSecondSquare A f g (LiftOperation.freeAlgebra A k) σ)

/-- The second square for the coherent composite square is the coherent second square of the lower
coalgebra. Its top component uses the first projected identity and general coherence of the upper
coalgebra. -/
theorem compSecondSquare_coherentSquareAt {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) (k : Arrow C)
    (σ : Arrow.mk (f.hom ≫ g.hom) ⟶ (LiftOperation.freeAlgebra A k).A) :
    compSecondSquare A f g (LiftOperation.freeAlgebra A (A.fact.lFun.obj k))
        (coherentSquareAt A (compOperation A f g) k σ) =
      coherentSquareAt A (LiftOperation.ofCoalgebraArrow A g) k
        (compSecondSquare A f g (LiftOperation.freeAlgebra A k) σ) := by
  apply Arrow.hom_ext
  · -- Expose the top projection; no section-map expansion is involved.
    change (LiftOperation.ofCoalgebraArrow A f).lift
        (LiftOperation.freeAlgebra A (A.fact.lFun.obj k))
        (compFirstSquare A f g (LiftOperation.freeAlgebra A (A.fact.lFun.obj k))
          (coherentSquareAt A (compOperation A f g) k σ)) =
      (LiftOperation.ofCoalgebraArrow A f).lift (LiftOperation.freeAlgebra A k)
          (compFirstSquare A f g (LiftOperation.freeAlgebra A k) σ) ≫
        comultiplicationRight A k
    rw [compFirstSquare_coherentSquareAt]
    exact (generalCoherent_ofCoalgebraArrow A f k
      (compFirstSquare A f g (LiftOperation.freeAlgebra A k) σ)).symm
  · rfl

/-- The GKR two-step composite of canonical coalgebra lifting operations satisfies the general dual
of Bourke--Garner's coherence condition (2.9). -/
theorem generalCoherent_compOperation {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) : GeneralCoherent A (compOperation A f g) := by
  intro k σ
  -- Expose the two applications of the composite lift; the proof remains at operation level.
  change (LiftOperation.ofCoalgebraArrow A g).lift (LiftOperation.freeAlgebra A k)
      (compSecondSquare A f g (LiftOperation.freeAlgebra A k) σ) ≫ comultiplicationRight A k =
    (LiftOperation.ofCoalgebraArrow A g).lift
      (LiftOperation.freeAlgebra A (A.fact.lFun.obj k))
      (compSecondSquare A f g (LiftOperation.freeAlgebra A (A.fact.lFun.obj k))
        (coherentSquareAt A (compOperation A f g) k σ))
  calc
    _ = (LiftOperation.ofCoalgebraArrow A g).lift
        (LiftOperation.freeAlgebra A (A.fact.lFun.obj k))
        (coherentSquareAt A (LiftOperation.ofCoalgebraArrow A g) k
          (compSecondSquare A f g (LiftOperation.freeAlgebra A k) σ)) :=
      generalCoherent_ofCoalgebraArrow A g k
        (compSecondSquare A f g (LiftOperation.freeAlgebra A k) σ)
    _ = _ := congrArg ((LiftOperation.ofCoalgebraArrow A g).lift
      (LiftOperation.freeAlgebra A (A.fact.lFun.obj k)))
      (compSecondSquare_coherentSquareAt A f g k σ).symm

/-- The two-step composite operation satisfies exact self-coherence. -/
theorem coherentSelf_compOperation {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) : (compOperation A f g).CoherentSelf :=
  coherentSelf_of_general A _ (generalCoherent_compOperation A f g)

/-- The full indexed coalgebra reconstructed from the coherent two-step composite operation. -/
@[expose] def comp {X Y Z : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z) :
    CoalgebraArrow A X Z :=
  ofLiftOperation A (compOperation A f g) (coherentSelf_compOperation A f g)

@[simp] lemma comp_hom {X Y Z : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z) :
    (comp A f g).hom = f.hom ≫ g.hom := rfl

@[simp] lemma comp_str {X Y Z : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z) :
    (comp A f g).str = (compOperation A f g).str := rfl

end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow
