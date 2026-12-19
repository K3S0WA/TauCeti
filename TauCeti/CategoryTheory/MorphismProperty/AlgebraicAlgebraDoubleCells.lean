/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraComposition

/-!
# Cells between algebras of an algebraic weak factorization system

For an algebraic weak factorization system `A`, an `AlgebraCell` is a commutative
square whose arrow morphism is compatible with the full second-factor-monad algebra
structures on its two vertical boundaries. The horizontal components are part of the
boundary, so the underlying arrow square is unique.

This file supplies construction, elimination and computation for these cells,
horizontal and vertical pasting, horizontal identity cells, and the vertical identity
cell on an ordinary horizontal map. Vertical pasting uses the reconstructed composite
algebras and two applications of canonical-lift naturality. The strict double category
and its edge categories are assembled in `AlgebraicAlgebraDoubleCategory`.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS

open CategoryTheory
open FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

/-- A square compatible with the full algebras on its vertical boundaries.

The fields `left` and `right` identify the components of the arrow square with the
specified horizontal maps. They are data in the boundary sense, but propositional,
and do not add a choice of square. -/
structure AlgebraCell {a b c d : C} (p : a ⟶ b) (q : c ⟶ d)
    (l : VerticalAlgebra A a c) (r : VerticalAlgebra A b d) where
  /-- The underlying morphism in the arrow category. -/
  square : l.toArrow ⟶ r.toArrow
  /-- The upper component of the square. -/
  left : square.left = p
  /-- The lower component of the square. -/
  right : square.right = q
  /-- Compatibility with the two full algebra structures. -/
  comm : A.fact.rFun.map square ≫ r.algebra.str = l.algebra.str ≫ square

namespace AlgebraHomOn

variable {g g' : Arrow C}

/-- Construct a full-algebra morphism from preservation of the canonical lifting
operations. No coherence assumption is needed: canonical operations come from full
algebras, and compatibility at the canonical self squares recovers the structure
square equation. -/
@[expose] def of_lift (a : AlgebraOn A g) (b : AlgebraOn A g') (square : g ⟶ g')
    (h : ∀ {f : Arrow C} (k : CoalgebraOn A f) (σ : f ⟶ g),
      (CoalgebraLiftOperation.ofAlgebra a).lift k σ ≫ square.left =
        (CoalgebraLiftOperation.ofAlgebra b).lift k (σ ≫ square)) :
    AlgebraHomOn A a b where
  square := square
  comm := by
    apply Arrow.hom_ext
    · -- The left component of `rFun.map square` is `Z.map square`.
      change A.fact.Z.map square ≫ b.retractionMap = a.retractionMap ≫ square.left
      let k := cofreeCoalgebraOn A g
      let s : A.fact.Z.obj g ⟶ A.fact.Z.obj (A.fact.lFun.obj g) := (A.δ.app g).right
      have hcounit : s ≫ A.fact.Z.map (selfSquare A g) = 𝟙 (A.fact.Z.obj g) := by
        have hδ := congrArg Arrow.Hom.right (A.right_counit g)
        -- Expose the middle-object component of the right counit triangle.
        change s ≫ A.fact.Z.map (selfSquare A g) = 𝟙 (A.fact.Z.obj g) at hδ
        exact hδ
      have h0 : A.fact.Z.map square ≫ b.retractionMap =
          𝟙 (A.fact.Z.obj g) ≫ (A.fact.Z.map square ≫ b.retractionMap) :=
        (Category.id_comp _).symm
      have h1 : 𝟙 (A.fact.Z.obj g) ≫ (A.fact.Z.map square ≫ b.retractionMap) =
          (s ≫ A.fact.Z.map (selfSquare A g)) ≫ A.fact.Z.map square ≫ b.retractionMap := by
        rw [hcounit]
      have h2 : (s ≫ A.fact.Z.map (selfSquare A g)) ≫
          A.fact.Z.map square ≫ b.retractionMap =
          (CoalgebraLiftOperation.ofAlgebra b).lift k ((selfSquare A g) ≫ square) := by
        rw [CoalgebraLiftOperation.ofAlgebra_lift]
        -- Expose the canonical lift and functoriality of the middle-object functor.
        change (s ≫ A.fact.Z.map (selfSquare A g)) ≫ A.fact.Z.map square ≫ b.retractionMap =
          s ≫ A.fact.Z.map ((selfSquare A g) ≫ square) ≫ b.retractionMap
        rw [A.fact.Z.map_comp]
        simp only [Category.assoc]
      have h3 : (CoalgebraLiftOperation.ofAlgebra b).lift k ((selfSquare A g) ≫ square) =
          (CoalgebraLiftOperation.ofAlgebra a).lift k (selfSquare A g) ≫ square.left :=
        (h k (selfSquare A g)).symm
      have h4 : (CoalgebraLiftOperation.ofAlgebra a).lift k (selfSquare A g) ≫ square.left =
          a.retractionMap ≫ square.left := by
        rw [show (CoalgebraLiftOperation.ofAlgebra a).lift k (selfSquare A g) = selfLift A a
          from rfl, selfLift_eq_retractionMap]
        rfl
      exact h0.trans (h1.trans (h2.trans (h3.trans h4)))
    · rw [Arrow.comp_right, Arrow.comp_right, rFun_map_right, a.str_right, b.str_right]
      exact (Category.comp_id square.right).trans (Category.id_comp square.right).symm

end AlgebraHomOn

namespace AlgebraCell

variable {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
  {l : VerticalAlgebra A a c} {r : VerticalAlgebra A b d}

/-- The underlying compatible full-algebra morphism. -/
@[expose] def toAlgebraHomOn (α : AlgebraCell A p q l r) :
    AlgebraHomOn A l.algebra r.algebra where
  square := α.square
  comm := α.comm

@[simp] lemma toAlgebraHomOn_square (α : AlgebraCell A p q l r) :
    α.toAlgebraHomOn.square = α.square := rfl

@[simp] lemma toAlgebraHomOn_left (α : AlgebraCell A p q l r) :
    α.toAlgebraHomOn.square.left = p := α.left

@[simp] lemma toAlgebraHomOn_right (α : AlgebraCell A p q l r) :
    α.toAlgebraHomOn.square.right = q := α.right

/-- The ordinary commutative-square equation, in top/right = left/bottom order. -/
lemma w (α : AlgebraCell A p q l r) : p ≫ r.hom = l.hom ≫ q := by
  have h := α.square.w
  rw [α.left, α.right] at h
  exact h

/-- Forget the algebra compatibility, retaining the ordinary commutative square. -/
abbrev toCommSq (α : AlgebraCell A p q l r) : CommSq p l.hom r.hom q where
  w := α.w

@[simp] lemma toCommSq_w (α : AlgebraCell A p q l r) : α.toCommSq.w = α.w := rfl

/-- Two algebra cells with the same underlying arrow square are equal. -/
@[ext] theorem ext {α β : AlgebraCell A p q l r} (h : α.square = β.square) : α = β := by
  cases α
  cases β
  cases h
  rfl

/-- Cells with fixed boundary are unique; no uniqueness of morphisms in `C` is assumed. -/
instance instSubsingleton : Subsingleton (AlgebraCell A p q l r) where
  allEq α β := by
    apply ext
    apply Arrow.hom_ext
    · rw [α.left, β.left]
    · rw [α.right, β.right]

/-- Construct a cell directly from its two horizontal components. -/
@[expose] def ofComponents (w : p ≫ r.hom = l.hom ≫ q)
    (comm : A.fact.rFun.map (Arrow.homMk p q w : l.toArrow ⟶ r.toArrow) ≫
      r.algebra.str = l.algebra.str ≫ (Arrow.homMk p q w : l.toArrow ⟶ r.toArrow)) :
    AlgebraCell A p q l r where
  square := Arrow.homMk p q w
  left := rfl
  right := rfl
  comm := comm

@[simp] lemma ofComponents_square (w : p ≫ r.hom = l.hom ≫ q)
    (comm : A.fact.rFun.map (Arrow.homMk p q w : l.toArrow ⟶ r.toArrow) ≫
      r.algebra.str = l.algebra.str ≫ (Arrow.homMk p q w : l.toArrow ⟶ r.toArrow)) :
    (ofComponents A w comm).square = (Arrow.homMk p q w : l.toArrow ⟶ r.toArrow) := rfl

/-- The horizontal identity cell on a vertical algebra. -/
@[expose] def hId (f : VerticalAlgebra A a c) :
    AlgebraCell A (𝟙 a) (𝟙 c) f f where
  square := 𝟙 f.toArrow
  left := rfl
  right := rfl
  comm := by
    -- Expose the indexed algebra structure square before simplifying the identity map.
    change A.fact.rFun.map (𝟙 f.toArrow) ≫ f.str = f.str ≫ 𝟙 f.toArrow
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]

@[simp] lemma hId_square (f : VerticalAlgebra A a c) :
    (hId A f).square = 𝟙 f.toArrow := rfl

/-- Horizontal pasting of compatible algebra squares. -/
@[expose] def hComp {e f : C} {v : b ⟶ e} {t : d ⟶ f}
    {m : VerticalAlgebra A b d} {n : VerticalAlgebra A e f}
    (α : AlgebraCell A p q l m) (β : AlgebraCell A v t m n) :
    AlgebraCell A (p ≫ v) (q ≫ t) l n where
  square := α.square ≫ β.square
  left := by
    -- Expose the upper components of the two arrow squares before composing them.
    change α.square.left ≫ β.square.left = p ≫ v
    rw [α.left, β.left]
    rfl
  right := by
    -- Expose the lower components of the two arrow squares before composing them.
    change α.square.right ≫ β.square.right = q ≫ t
    rw [α.right, β.right]
    rfl
  comm := by
    -- Expose the indexed structure squares before mapping the composite arrow square.
    change A.fact.rFun.map (α.square ≫ β.square) ≫ n.str = l.str ≫ (α.square ≫ β.square)
    have hα : A.fact.rFun.map α.square ≫ m.str = l.str ≫ α.square := α.comm
    have hβ : A.fact.rFun.map β.square ≫ n.str = m.str ≫ β.square := β.comm
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rw [hβ, ← Category.assoc, hα, Category.assoc]

@[simp] lemma hComp_square {e f : C} {v : b ⟶ e} {t : d ⟶ f}
    {m : VerticalAlgebra A b d} {n : VerticalAlgebra A e f}
    (α : AlgebraCell A p q l m) (β : AlgebraCell A v t m n) :
    (hComp A α β).square = α.square ≫ β.square := rfl

private lemma verticalComp_lift {X Y Z : C} (f : VerticalAlgebra A X Y)
    (g : VerticalAlgebra A Y Z) {x : Arrow C} (k : CoalgebraOn A x)
    (square : x ⟶ Arrow.mk (f.comp g).hom) :
    (CoalgebraLiftOperation.ofAlgebra (f.comp g).algebra).lift k square =
      (CoalgebraLiftOperation.ofAlgebra f.algebra).lift k
        (CoalgebraLiftOperation.compFirstSquare f g k
          (show x ⟶ Arrow.mk (f.hom ≫ g.hom) from square)) := by
  rw [VerticalAlgebra.ofAlgebra_comp]
  rfl

section VerticalPasting

variable {e f : C} {r : e ⟶ f} {m : VerticalAlgebra A b d}
  {n : VerticalAlgebra A c e} {t : VerticalAlgebra A d f}
  (α : AlgebraCell A p q l m) (β : AlgebraCell A q r n t)

/-- The underlying arrow square of vertical pasting, with upper component `p` and lower
component `r`. -/
@[expose] def vCompSquare : Arrow.mk (l.hom ≫ n.hom) ⟶ Arrow.mk (m.hom ≫ t.hom) :=
  Arrow.homMk p r (by
    symm
    -- Combine the two commutative-square equations along their common horizontal map `q`.
    change (l.hom ≫ n.hom) ≫ r = p ≫ (m.hom ≫ t.hom)
    calc
      (l.hom ≫ n.hom) ≫ r = l.hom ≫ (n.hom ≫ r) := Category.assoc _ _ _
      _ = l.hom ≫ (q ≫ t.hom) := congrArg (fun u ↦ l.hom ≫ u) β.w.symm
      _ = (l.hom ≫ q) ≫ t.hom := (Category.assoc _ _ _).symm
      _ = (p ≫ m.hom) ≫ t.hom := congrArg (fun u ↦ u ≫ t.hom) α.w.symm
      _ = p ≫ (m.hom ≫ t.hom) := Category.assoc _ _ _)

@[simp] lemma vCompSquare_left : (vCompSquare A α β).left = p := rfl
@[simp] lemma vCompSquare_right : (vCompSquare A α β).right = r := rfl

/-- The second-factor square used by (2.10) transports through a vertical cell. -/
lemma compSecondSquare_vComp {x : Arrow C} (square : x ⟶ Arrow.mk (l.hom ≫ n.hom)) :
    CoalgebraLiftOperation.compSecondSquare l n square ≫
    β.toAlgebraHomOn.square =
      CoalgebraLiftOperation.compSecondSquare m t (square ≫ vCompSquare A α β) := by
  apply Arrow.hom_ext
  · simp only [Arrow.comp_left, CoalgebraLiftOperation.compSecondSquare_left,
      toAlgebraHomOn_left, vCompSquare_left]
    rw [Category.assoc, Category.assoc, α.w]
  · simp only [Arrow.comp_right, CoalgebraLiftOperation.compSecondSquare_right,
      toAlgebraHomOn_right, vCompSquare_right]

/-- The first-factor square used by (2.10) transports through a vertical cell; its bottom
component is the lower cell's compatibility equation for canonical lifts. -/
lemma compFirstSquare_vComp {x : Arrow C} (k : CoalgebraOn A x)
    (square : x ⟶ Arrow.mk (l.hom ≫ n.hom)) :
    CoalgebraLiftOperation.compFirstSquare l n k square ≫
    α.toAlgebraHomOn.square =
      CoalgebraLiftOperation.compFirstSquare m t k (square ≫ vCompSquare A α β) := by
  apply Arrow.hom_ext
  · simp only [Arrow.comp_left, CoalgebraLiftOperation.compFirstSquare_left,
      toAlgebraHomOn_left, vCompSquare_left]
  · simp only [Arrow.comp_right, CoalgebraLiftOperation.compFirstSquare_right]
    -- The shared horizontal component is `α.right = q = β.left`.
    calc
      _ = (CoalgebraLiftOperation.ofAlgebra n.algebra).lift k
          (CoalgebraLiftOperation.compSecondSquare l n square) ≫
            β.toAlgebraHomOn.square.left :=
        congrArg (fun u ↦ (CoalgebraLiftOperation.ofAlgebra n.algebra).lift k
          (CoalgebraLiftOperation.compSecondSquare l n square) ≫ u)
          (α.toAlgebraHomOn_right.trans β.toAlgebraHomOn_left.symm)
      _ = _ := by
        rw [CoalgebraLiftOperation.ofAlgebra_naturality_right β.toAlgebraHomOn]
        rw [compSecondSquare_vComp A α β]

/-- Vertical pasting preserves full-algebra morphisms. The proof evaluates the two-step
composite lifting operations and applies canonical-lift naturality in each cell. -/
@[expose] def vCompAlgebraHom :
    AlgebraHomOn A (l.comp n).algebra (m.comp t).algebra :=
  AlgebraHomOn.of_lift A (l.comp n).algebra (m.comp t).algebra (vCompSquare A α β) (by
    intro x k square
    rw [vCompSquare_left]
    calc
      (CoalgebraLiftOperation.ofAlgebra (l.comp n).algebra).lift k square ≫ p =
          (CoalgebraLiftOperation.ofAlgebra (l.comp n).algebra).lift k square ≫
            α.toAlgebraHomOn.square.left :=
        congrArg (fun u ↦
          (CoalgebraLiftOperation.ofAlgebra (l.comp n).algebra).lift k square ≫ u)
          α.toAlgebraHomOn_left.symm
      _ = (CoalgebraLiftOperation.ofAlgebra (m.comp t).algebra).lift k
          (square ≫ vCompSquare A α β) := by
        rw [verticalComp_lift, verticalComp_lift]
        rw [CoalgebraLiftOperation.ofAlgebra_naturality_right α.toAlgebraHomOn]
        rw [compFirstSquare_vComp A α β]
        rfl)

/-- Vertical pasting of compatible algebra squares. -/
@[expose] def vComp : AlgebraCell A p r (l.comp n) (m.comp t) where
  square := vCompSquare A α β
  left := rfl
  right := rfl
  comm := (vCompAlgebraHom A α β).comm

@[simp] lemma vComp_square : (vComp A α β).square = vCompSquare A α β := rfl

end VerticalPasting

/-- Every horizontal map gives an algebra map between the reconstructed identity
algebras. This is the vertical identity cell used for vertical pasting. -/
@[expose] def vId {a b : C} (p : a ⟶ b) :
    AlgebraCell A p p (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) a)
      (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) b) where
  square := (Arrow.homMk p p (by simp) : Arrow.mk (𝟙 a) ⟶ Arrow.mk (𝟙 b))
  left := rfl
  right := rfl
  comm := by
    apply Arrow.hom_ext
    · -- The identity algebra's retraction is the second factor; use naturality of `p`.
      change A.fact.Z.map (Arrow.homMk p p (by simp) : Arrow.mk (𝟙 a) ⟶ Arrow.mk (𝟙 b)) ≫
          A.fact.p.app (Arrow.mk (𝟙 b)) = A.fact.p.app (Arrow.mk (𝟙 a)) ≫ p
      exact A.fact.p.naturality
        (Arrow.homMk p p (by simp) : Arrow.mk (𝟙 a) ⟶ Arrow.mk (𝟙 b))
    · -- Expose the right components; both identity-algebra components are identities.
      change p ≫ 𝟙 b = 𝟙 a ≫ p
      simp only [Category.comp_id, Category.id_comp]

@[simp] lemma vId_square {a b : C} (p : a ⟶ b) :
    (vId A p).square = (Arrow.homMk p p (by simp) : Arrow.mk (𝟙 a) ⟶ Arrow.mk (𝟙 b)) := rfl

end AlgebraCell

end CategoryTheory.MorphismProperty.AlgebraicWFS
