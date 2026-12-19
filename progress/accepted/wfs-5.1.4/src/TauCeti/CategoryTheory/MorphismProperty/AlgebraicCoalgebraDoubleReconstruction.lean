/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDouble

/-!
# Reconstruction of coalgebra lifting operations

For an algebraic weak factorization system, evaluation at the free second-factor algebra makes
natural lifting operations and full first-factor coalgebras into inverse presentations.  This file
proves both reconstruction identities and derives the indexed vertical identity and associativity
laws by comparing lifting operations.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS

open CategoryTheory
open FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

namespace LiftOperation

variable {f : Arrow C}

/-- Two natural lifting operations on the same arrow are equal when all their chosen lifts agree. -/
@[ext] theorem ext {o o' : LiftOperation A f}
    (h : ∀ (b : A.toMonad.Algebra) (φ : f ⟶ b.A), o.lift b φ = o'.lift b φ) : o = o' := by
  cases o
  cases o'
  simp only [LiftOperation.mk.injEq]
  funext b φ
  exact h b φ

variable {X Y : C} {a b : X ⟶ Y}

/-- Reindex the source of a square along an equality of its source arrow's underlying morphism. -/
@[expose] def castSourceSquare (h : a = b) {q : Arrow C} (φ : Arrow.mk b ⟶ q) :
    Arrow.mk a ⟶ q := by
  cases h
  exact φ

@[simp] lemma castSourceSquare_left (h : a = b) {q : Arrow C} (φ : Arrow.mk b ⟶ q) :
    (castSourceSquare h φ).left = φ.left := by
  cases h
  rfl

@[simp] lemma castSourceSquare_right (h : a = b) {q : Arrow C} (φ : Arrow.mk b ⟶ q) :
    (castSourceSquare h φ).right = φ.right := by
  cases h
  rfl

/-- Transporting an operation and evaluating a square is evaluation at the reindexed source
square.  Equality induction gives this computation without unfolding the operation's lift. -/
lemma transport_lift (h : a = b) (o : LiftOperation A (Arrow.mk a))
    (q : A.toMonad.Algebra) (φ : Arrow.mk b ⟶ q.A) :
    (h ▸ o).lift q φ = o.lift q (castSourceSquare h φ) := by
  cases h
  rfl

end LiftOperation

namespace CoalgebraArrow

/-- Equality of indexed coalgebras from equality of their arrows and dependent structure squares. -/
private theorem ext_of_hom_heq {X Y : C} {c c' : CoalgebraArrow A X Y}
    (hhom : c.hom = c'.hom) (hstr : HEq c.str c'.str) : c = c' := by
  cases c
  cases c'
  cases hhom
  cases hstr
  rfl

/-- Reconstruction respects equality of operations after the displayed underlying-arrow
transport. -/
theorem ofLiftOperation_congr {X Y : C} {a b : X ⟶ Y} (hab : a = b)
    {o : LiftOperation A (Arrow.mk a)} (ho : o.CoherentSelf)
    {o' : LiftOperation A (Arrow.mk b)} (ho' : o'.CoherentSelf)
    (e : hab ▸ o = o') : ofLiftOperation A o ho = ofLiftOperation A o' ho' := by
  cases hab
  cases e
  rfl

/-- Reconstructing a coalgebra from a self-coherent operation recomputes that operation. -/
@[simp] theorem ofCoalgebraArrow_ofLiftOperation {X Y : C} {hom : X ⟶ Y}
    (o : LiftOperation A (Arrow.mk hom)) (h : o.CoherentSelf) :
    LiftOperation.ofCoalgebraArrow A (ofLiftOperation A o h) = o := by
  apply LiftOperation.ext
  intro b φ
  calc
    (LiftOperation.ofCoalgebraArrow A (ofLiftOperation A o h)).lift b φ =
        (LiftOperation.ofCoalgebraArrow A (ofLiftOperation A o h)).sectionMap ≫
          A.fact.Z.map φ ≫ algebraRetractionMap A b :=
      LiftOperation.lift_eq_sectionMap A _ b φ
    _ = o.sectionMap ≫ A.fact.Z.map φ ≫ algebraRetractionMap A b := by
      rw [LiftOperation.ofCoalgebraArrow_sectionMap]
      rfl
    _ = o.lift b φ := (LiftOperation.lift_eq_sectionMap A o b φ).symm

/-- Reconstructing the canonical operation of a full coalgebra returns that coalgebra. -/
@[simp] theorem ofLiftOperation_ofCoalgebraArrow {X Y : C} (c : CoalgebraArrow A X Y) :
    ofLiftOperation A (LiftOperation.ofCoalgebraArrow A c)
      (LiftOperation.coherentSelf_ofCoalgebraArrow A c) = c := by
  refine ext_of_hom_heq A (c' := c) rfl ?_
  -- The two structure squares have the same endpoints, so heterogeneous equality is equality.
  apply heq_of_eq
  apply Arrow.hom_ext
  · exact (str_left A c).symm
  · exact LiftOperation.ofCoalgebraArrow_sectionMap A c

/-- The identity coalgebra is a strict left unit for reconstructed two-step composition. -/
@[simp] theorem id_comp_ofLiftOperation {X Y : C} (f : CoalgebraArrow A X Y)
    (h : (compOperation A (identityCoalgebra A X) f).CoherentSelf) :
    ofLiftOperation A (compOperation A (identityCoalgebra A X) f) h = f := by
  let hab : (identityCoalgebra A X).hom ≫ f.hom = f.hom := Category.id_comp f.hom
  have hid : LiftOperation.ofCoalgebraArrow A (identityCoalgebra A X) =
      LiftOperation.identity A X :=
    ofCoalgebraArrow_ofLiftOperation A (LiftOperation.identity A X)
      (LiftOperation.coherentSelf_identity A X)
  calc
    ofLiftOperation A (compOperation A (identityCoalgebra A X) f) h =
        ofLiftOperation A (LiftOperation.ofCoalgebraArrow A f)
          (LiftOperation.coherentSelf_ofCoalgebraArrow A f) := by
      apply ofLiftOperation_congr A hab
      apply LiftOperation.ext
      intro q φ
      rw [LiftOperation.transport_lift]
      have hs : compSecondSquare A (identityCoalgebra A X) f q
          (LiftOperation.castSourceSquare hab φ) = φ := by
        apply Arrow.hom_ext
        · rw [compSecondSquare_left]
          -- The second-square left projection is precisely the first structured lift.
          change (LiftOperation.ofCoalgebraArrow A (identityCoalgebra A X)).lift q _ = φ.left
          rw [hid]
          exact LiftOperation.castSourceSquare_left hab φ
        · rw [compSecondSquare_right]
          exact LiftOperation.castSourceSquare_right hab φ
      -- Evaluate the outer two-step operation only at its second square.
      change (LiftOperation.ofCoalgebraArrow A f).lift q
        (compSecondSquare A (identityCoalgebra A X) f q
          (LiftOperation.castSourceSquare hab φ)) = _
      rw [hs]
    _ = f := ofLiftOperation_ofCoalgebraArrow A f

/-- The identity coalgebra is a strict right unit for reconstructed two-step composition. -/
@[simp] theorem comp_id_ofLiftOperation {X Y : C} (f : CoalgebraArrow A X Y)
    (h : (compOperation A f (identityCoalgebra A Y)).CoherentSelf) :
    ofLiftOperation A (compOperation A f (identityCoalgebra A Y)) h = f := by
  let hab : f.hom ≫ (identityCoalgebra A Y).hom = f.hom := Category.comp_id f.hom
  have hid : LiftOperation.ofCoalgebraArrow A (identityCoalgebra A Y) =
      LiftOperation.identity A Y :=
    ofCoalgebraArrow_ofLiftOperation A (LiftOperation.identity A Y)
      (LiftOperation.coherentSelf_identity A Y)
  calc
    ofLiftOperation A (compOperation A f (identityCoalgebra A Y)) h =
        ofLiftOperation A (LiftOperation.ofCoalgebraArrow A f)
          (LiftOperation.coherentSelf_ofCoalgebraArrow A f) := by
      apply ofLiftOperation_congr A hab
      apply LiftOperation.ext
      intro q φ
      rw [LiftOperation.transport_lift]
      have hs : compFirstSquare A f (identityCoalgebra A Y) q
          (LiftOperation.castSourceSquare hab φ) = φ := by
        apply Arrow.hom_ext
        · rw [compFirstSquare_left]
          exact LiftOperation.castSourceSquare_left hab φ
        · calc
            (identityCoalgebra A Y).hom ≫ (LiftOperation.castSourceSquare hab φ).right =
                𝟙 Y ≫ (LiftOperation.castSourceSquare hab φ).right :=
              congrArg (fun t ↦ t ≫ (LiftOperation.castSourceSquare hab φ).right)
                (identityCoalgebra_hom A Y)
            _ = 𝟙 Y ≫ φ.right :=
              congrArg (fun t ↦ 𝟙 Y ≫ t) (LiftOperation.castSourceSquare_right hab φ)
            _ = φ.right := Category.id_comp _
      -- The right unit is obtained by evaluating the second, identity operation.
      change (LiftOperation.ofCoalgebraArrow A (identityCoalgebra A Y)).lift q _ =
        (LiftOperation.ofCoalgebraArrow A f).lift q φ
      rw [hid]
      -- The identity operation chooses the left component of its input square.
      change (compSecondSquare A f (identityCoalgebra A Y) q
        (LiftOperation.castSourceSquare hab φ)).left = _
      rw [compSecondSquare_left, hs]
    _ = f := ofLiftOperation_ofCoalgebraArrow A f


/-- Reconstructed two-step composition is associative, as shown by equality of its lifting
operations after the ordinary associativity transport. -/
theorem assoc_ofLiftOperation {X Y Z W : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) (k : CoalgebraArrow A Z W)
    (hfg : (compOperation A f g).CoherentSelf)
    (hfk : (compOperation A (ofLiftOperation A (compOperation A f g) hfg) k).CoherentSelf)
    (hgk : (compOperation A g k).CoherentSelf)
    (hfhk : (compOperation A f (ofLiftOperation A (compOperation A g k) hgk)).CoherentSelf) :
    ofLiftOperation A
        (compOperation A (ofLiftOperation A (compOperation A f g) hfg) k) hfk =
      ofLiftOperation A
        (compOperation A f (ofLiftOperation A (compOperation A g k) hgk)) hfhk := by
  let fg := ofLiftOperation A (compOperation A f g) hfg
  let gk := ofLiftOperation A (compOperation A g k) hgk
  let hab : fg.hom ≫ k.hom = f.hom ≫ gk.hom := Category.assoc f.hom g.hom k.hom
  have hfg_op : LiftOperation.ofCoalgebraArrow A fg = compOperation A f g :=
    ofCoalgebraArrow_ofLiftOperation A (compOperation A f g) hfg
  have hgk_op : LiftOperation.ofCoalgebraArrow A gk = compOperation A g k :=
    ofCoalgebraArrow_ofLiftOperation A (compOperation A g k) hgk
  -- Refold only the two reconstructed intermediate composites as `fg` and `gk`.
  change ofLiftOperation A (compOperation A fg k) hfk =
    ofLiftOperation A (compOperation A f gk) hfhk
  apply ofLiftOperation_congr A hab
  apply LiftOperation.ext
  intro q φ
  rw [LiftOperation.transport_lift]
  let σ := LiftOperation.castSourceSquare hab φ
  have hs₁ : compFirstSquare A f g q (compFirstSquare A fg k q σ) =
      compFirstSquare A f gk q φ := by
    apply Arrow.hom_ext
    -- Nested first-square left projections both reduce to the reindexed square's left map.
    · change σ.left = φ.left
      exact LiftOperation.castSourceSquare_left hab φ
    -- The right projections differ only by the ordinary associativity of `g`, `k`, and `φ.right`.
    · change g.hom ≫ k.hom ≫ σ.right = (g.hom ≫ k.hom) ≫ φ.right
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (fun t ↦ (g.hom ≫ k.hom) ≫ t)
          (LiftOperation.castSourceSquare_right hab φ))
  have hs₂ : compSecondSquare A f g q (compFirstSquare A fg k q σ) =
      compFirstSquare A g k q (compSecondSquare A f gk q φ) := by
    apply Arrow.hom_ext
    -- The two left projections leave `f`'s canonical lift at the squares identified by `hs₁`.
    · change (LiftOperation.ofCoalgebraArrow A f).lift q
        (compFirstSquare A f g q (compFirstSquare A fg k q σ)) =
        (LiftOperation.ofCoalgebraArrow A f).lift q (compFirstSquare A f gk q φ)
      rw [hs₁]
    -- The second-square right projection is its input's right projection.
    · change k.hom ≫ σ.right = k.hom ≫ φ.right
      exact congrArg (fun t ↦ k.hom ≫ t) (LiftOperation.castSourceSquare_right hab φ)
  have hs₃ : compSecondSquare A fg k q σ =
      compSecondSquare A g k q (compSecondSquare A f gk q φ) := by
    apply Arrow.hom_ext
    -- The outer left projections are the canonical lifts of `fg` and `g`.
    · change (LiftOperation.ofCoalgebraArrow A fg).lift q (compFirstSquare A fg k q σ) =
        (LiftOperation.ofCoalgebraArrow A g).lift q
          (compFirstSquare A g k q (compSecondSquare A f gk q φ))
      rw [hfg_op]
      -- After the round trip, the inner two-step lift is evaluated at the square in `hs₂`.
      change (LiftOperation.ofCoalgebraArrow A g).lift q
        (compSecondSquare A f g q (compFirstSquare A fg k q σ)) = _
      rw [hs₂]
    · exact LiftOperation.castSourceSquare_right hab φ
  -- Expose only the two outer two-step operation evaluations.
  change (LiftOperation.ofCoalgebraArrow A k).lift q (compSecondSquare A fg k q σ) =
    (LiftOperation.ofCoalgebraArrow A gk).lift q (compSecondSquare A f gk q φ)
  rw [hgk_op]
  -- The reconstructed `gk` operation is the two-step operation of `g` and `k`.
  change (LiftOperation.ofCoalgebraArrow A k).lift q (compSecondSquare A fg k q σ) =
    (LiftOperation.ofCoalgebraArrow A k).lift q
      (compSecondSquare A g k q (compSecondSquare A f gk q φ))
  rw [hs₃]


end CoalgebraArrow

end CategoryTheory.MorphismProperty.AlgebraicWFS
