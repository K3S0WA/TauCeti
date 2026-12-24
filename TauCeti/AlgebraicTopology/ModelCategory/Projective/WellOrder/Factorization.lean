/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.LatchingLifting
public import Mathlib.CategoryTheory.SmallObject.Iteration.FunctorOfCocone

/-!
# Transfinite factorization for well-ordered diagrams
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

variable {C : Type u} [Category.{v} C]
  {J : Type w} [LinearOrder J]

/-- The objects of the terminal-tail extension. -/
noncomputable abbrev fullObj {Z : J ⥤ C} (t : J) (c : Cocone (diagramPrefix Z t))
    [HasTerminal C] (s : J) : C :=
  if h : s ≤ t then (SmallObject.SuccStruct.ofCocone c).obj ⟨s, h⟩ else ⊤_ C

/-- The maps of the terminal-tail extension. -/
noncomputable abbrev fullMap {Z : J ⥤ C} (t : J) (c : Cocone (diagramPrefix Z t))
    [HasTerminal C] {r s : J} (f : r ⟶ s) :
    fullObj t c r ⟶ fullObj t c s :=
  if h : s ≤ t then
    eqToHom (by dsimp [fullObj]; rw [dite_eq_left (f.le.trans h)]) ≫
      (SmallObject.SuccStruct.ofCocone c).map
        (homOfLE (show r ≤ s from f.le) :
          (⟨r, f.le.trans h⟩ : Set.Iic t) ⟶ ⟨s, h⟩) ≫
      eqToHom (by dsimp [fullObj]; rw [dite_eq_left h])
  else (by dsimp [fullObj]; rw [dite_eq_right h]; exact terminal.from _)

/-- Extend a diagram on a closed initial interval by a terminal-object tail. -/
noncomputable def fullDiagram {Z : J ⥤ C} (t : J) (c : Cocone (diagramPrefix Z t))
    [HasTerminal C] : J ⥤ C where
  obj := fullObj t c
  map := fullMap t c
  map_id s := by
    by_cases h : s ≤ t
    · simp [fullMap, fullObj, h]
    · apply Arrow.mk_injective
      dsimp [fullMap, fullObj]
      refine Arrow.ext (by rfl) (by rfl)
        (by simp [comp_eqToHom_heq_iff, Category.id_comp, Category.comp_id])
  map_comp {r s u} f g := by
    by_cases hu : u ≤ t
    · by_cases hs : s ≤ t
      · convert SmallObject.SuccStruct.ofCocone.map_comp c r s u f.le g.le hu using 1
        · dsimp [fullObj]
          simp only [dite_eq_left (f.le.trans (g.le.trans hu)), dite_eq_left hu]
          rfl
        · simp only [fullMap, dite_eq_left hu, eqToHom_comp_heq_iff,
            comp_eqToHom_heq_iff]
          rfl
        · dsimp [fullMap, fullObj]
          apply (comp_eqToHom_heq_iff _ _ _).1
          apply (comp_eqToHom_heq_iff _ _ _).1
          apply (comp_eqToHom_heq_iff _ _ _).1
          simp only [comp_eqToHom_heq_iff]
          exact SmallObject.SuccStruct.ofCocone.map_comp c r s u f.le g.le hu
      · exact (hs (g.le.trans hu)).elim
    · simp only [fullMap, fullObj, dite_eq_right hu]
      apply Arrow.mk_injective
      refine Arrow.ext (by rfl) (by rfl)
        (by simp [fullMap, terminal.comp_from, IsTerminal.from_self])


/-- A full factorization with properties only up to a specified stage. -/
structure TotalFactorization (I K : MorphismProperty C) {X Y : J ⥤ C}
    (φ : X ⟶ Y) (t : J) where
  /-- The intermediate diagram. -/
  Z : J ⥤ C
  /-- The first natural transformation. -/
  i : X ⟶ Z
  /-- The second natural transformation. -/
  p : Z ⟶ Y
  /-- The factorization equation. -/
  fac : i ≫ p = φ
  /-- The second map has the desired property through the current stage. -/
  hp (s : J) (hs : s ≤ t) : K (p.app s)
  /-- Relative latching data for the first map through the current stage. -/
  hi (s : J) (hs : s ≤ t) : ∃ d : RelativeLatchingData
    (Functor.whiskerLeft (Set.initialSegIic s).monotone.functor i)
      ⟨s, le_rfl⟩, I d.corner

namespace TotalFactorization

variable {I K : MorphismProperty C} {X Y : J ⥤ C} {φ : X ⟶ Y}

@[ext]
lemma ext_z {t : J} {P Q : TotalFactorization I K φ t} (h : P.Z = Q.Z)
    (hi : P.i ≍ Q.i) (hp : P.p ≍ Q.p) : P = Q := by
  cases P
  cases Q
  cases h
  cases hi
  cases hp
  rfl

/-- Weaken the stage through which a total factorization is known. -/
def trunc {t : J} (P : TotalFactorization I K φ t) {s : J} (h : s ≤ t) :
    TotalFactorization I K φ s where
  Z := P.Z
  i := P.i
  p := P.p
  fac := P.fac
  hp u hu := P.hp u (hu.trans h)
  hi u hu := P.hi u (hu.trans h)

end TotalFactorization

end HomotopicalAlgebra.Projective.WellOrder
