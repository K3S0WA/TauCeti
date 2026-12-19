/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicProp4
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicIdentity

/-! # A concrete input for the backward Prop4 construction

The identity-left factorization gives a nonvacuous example of the monad/composition input.  Only
its raw second-factor multiplication and laws are used; no AWFS is supplied to the reconstruction.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4.Nonvacuity

open CategoryTheory FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C]

local notation "F" => isomorphismsTopFactorizationData (C := C)

/-- The second-factor monad of the identity-left factorization as Prop4 input. -/
@[expose] def rightMonad : RightMonad F where
  μ := isomorphismsTopMultiplication
  left_unit := isomorphismsTop_left_unit
  right_unit := isomorphismsTop_right_unit
  assoc := isomorphismsTop_assoc

/-- The pointed unit on the identity-left factorization is literally the identity square. -/
lemma point_eq_id (f : Arrow C) : (FunctorialFactorizationData.point F).app f = 𝟙 f := by
  apply Arrow.hom_ext <;> rfl

/-- Every full algebra for the identity-left monad has identity structure square. -/
lemma str_eq_id {f : Arrow C} (a : AlgebraOn (rightMonad (C := C)) f) : a.str = 𝟙 f := by
  have h := a.unit
  rw [point_eq_id] at h
  exact (Category.id_comp _).symm.trans h

/-- The unique full algebra structure on an arrow for the identity-left monad. -/
lemma id_comp_id (f : Arrow C) : 𝟙 f ≫ 𝟙 f = 𝟙 f := by
  apply Arrow.hom_ext
  · exact Category.id_comp _
  · exact Category.id_comp _

lemma multiplication_eq_id (f : Arrow C) : rightMonad.μ.app f = 𝟙 f := by
  apply Arrow.hom_ext <;> rfl

/-- The unique full algebra structure on an arrow for the identity-left monad. -/
@[expose] def algebraOn (f : Arrow C) : AlgebraOn (rightMonad (C := C)) f where
  str := 𝟙 f
  unit := by
    rw [point_eq_id]
    exact id_comp_id f
  assoc := by
    have hmap : (FunctorialFactorizationData.rFun F).map (𝟙 f) = 𝟙 f := by
      apply Arrow.hom_ext <;> rfl
    apply Arrow.hom_ext
    · have hμ := congrArg Arrow.Hom.left (multiplication_eq_id f)
      have hr := congrArg Arrow.Hom.left hmap
      change Arrow.Hom.left ((rightMonad (C := C)).μ.app f) ≫ 𝟙 f.left =
        Arrow.Hom.left ((FunctorialFactorizationData.rFun F).map (𝟙 f)) ≫ 𝟙 f.left
      rw [hμ, hr]
      rfl
    · have hμ := congrArg Arrow.Hom.right (multiplication_eq_id f)
      have hr := congrArg Arrow.Hom.right hmap
      change Arrow.Hom.right ((rightMonad (C := C)).μ.app f) ≫ 𝟙 f.right =
        Arrow.Hom.right ((FunctorialFactorizationData.rFun F).map (𝟙 f)) ≫ 𝟙 f.right
      rw [hμ, hr]
      rfl

/-- Algebras over equal underlying arrows agree heterogeneously. -/
lemma algebraOn_heq {X Y : C} {f g : X ⟶ Y} (h : f = g)
    (a : AlgebraOn (rightMonad (C := C)) (Arrow.mk f))
    (b : AlgebraOn (rightMonad (C := C)) (Arrow.mk g)) :
    a ≍ b := by
  cases h
  exact heq_of_eq (AlgebraOn.ext ((str_eq_id a).trans (str_eq_id b).symm))

/-- Actual nullary and binary composition for the identity-left monad's full algebras. -/
@[expose] def ops : CompositionOps (rightMonad (C := C)) where
  identity (X : C) := algebraOn (C := C) (Arrow.mk (𝟙 X))
  comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} _ _ :=
    algebraOn (C := C) (Arrow.mk (f ≫ g))

namespace CompositionOps

/-- Unitality is an equality of actual full indexed algebras. -/
lemma id_comp {X Y : C} (f : VerticalAlgebra (rightMonad (C := C)) X Y) :
    CompositionOps.vcomp ops (CompositionOps.id ops X) f = f := by
  apply VerticalAlgebra.ext (Category.id_comp _)
  exact algebraOn_heq (Category.id_comp _) _ _

/-- Right unitality of the actual full indexed algebras. -/
lemma comp_id {X Y : C} (f : VerticalAlgebra (rightMonad (C := C)) X Y) :
    CompositionOps.vcomp ops f (CompositionOps.id ops Y) = f := by
  apply VerticalAlgebra.ext (Category.comp_id _)
  exact algebraOn_heq (Category.comp_id _) _ _

/-- Associativity of the actual full indexed algebras. -/
lemma assoc {X Y Z W : C} (f : VerticalAlgebra (rightMonad (C := C)) X Y)
    (g : VerticalAlgebra (rightMonad (C := C)) Y Z)
  (h : VerticalAlgebra (rightMonad (C := C)) Z W) :
    CompositionOps.vcomp ops (CompositionOps.vcomp ops f g) h =
      CompositionOps.vcomp ops f (CompositionOps.vcomp ops g h) := by
  apply VerticalAlgebra.ext (Category.assoc _ _ _)
  exact algebraOn_heq (Category.assoc _ _ _) _ _

end CompositionOps

/-- The identity-cell operation for the concrete composition law. -/
def identityCell {X Y : C} (p : X ⟶ Y) :
    Cell p p (CompositionOps.id ops X) (CompositionOps.id ops Y) where
  square := Arrow.homMk p p (by simp)
  left := rfl
  right := rfl
  comm := by
    rw [str_eq_id (CompositionOps.id ops Y).algebra,
      str_eq_id (CompositionOps.id ops X).algebra]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The concrete identity-left algebra composition, with all actual vertical laws. -/
@[expose] def composition : Composition (rightMonad (C := C)) where
  toCompositionOps := ops
  id_comp := CompositionOps.id_comp
  comp_id := CompositionOps.comp_id
  assoc := CompositionOps.assoc
  vId := identityCell
  vCompOn _ _ α β := by
    exact {
      comm := by
        rw [str_eq_id (ops.comp _ _)]
        rw [str_eq_id (ops.comp _ _)]
        exact (Category.comp_id _).trans (Category.id_comp _).symm }

/-- The AWFS reconstructed from that concrete monad/composition input, without an AWFS input. -/
@[expose] noncomputable def reconstructed : AlgebraicWFS (isomorphisms C) ⊤ :=
  composition.toAlgebraicWFS

@[simp] lemma reconstructed_μ : (reconstructed (C := C)).μ = isomorphismsTopMultiplication := rfl

end CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4.Nonvacuity
