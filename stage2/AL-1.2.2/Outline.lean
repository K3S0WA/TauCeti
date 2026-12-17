/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Equifiers of natural transformations

The equifier of two natural transformations `φ, ψ : F ⟶ G` is the object property of those `X`
for which `φ.app X = ψ.app X`. The joint equifier of an indexed family of such pairs imposes these
equations simultaneously. The index type is arbitrary; no smallness condition is needed for the
definition.

The category associated to either property is its existing `ObjectProperty.FullSubcategory`. An
object consists of an object of the ambient category and a proof of the component equation or
family of equations. A morphism is just a morphism between the underlying objects, constructed by
`ObjectProperty.homMk`; there is no additional equivariance condition. The fully faithful inclusion
into the ambient category is `ObjectProperty.ι`.

Repleteness, closure under limits or colimits, presentability, and accessibility are not asserted
in this file.
-/

public section

namespace CategoryTheory

universe v v' u u' t

variable {K : Type u} [Category.{v} K] {L : Type u'} [Category.{v'} L]

/-- The equifier of `φ, ψ : F ⟶ G` is the property of objects `X` at which their components
`φ.app X` and `ψ.app X` are equal. -/
def equifier {F G : K ⥤ L} (φ ψ : F ⟶ G) : ObjectProperty K :=
  fun X ↦ φ.app X = ψ.app X

/-- Membership in an equifier is equality of the two components at the object. -/
@[simp]
lemma mem_equifier_iff {F G : K ⥤ L} (φ ψ : F ⟶ G) (X : K) :
    equifier φ ψ X ↔ φ.app X = ψ.app X :=
  Iff.rfl

/-- Introduce a membership proof for an equifier from equality of components. -/
lemma mem_equifier {F G : K ⥤ L} (φ ψ : F ⟶ G) {X : K}
    (h : φ.app X = ψ.app X) : equifier φ ψ X :=
  (mem_equifier_iff φ ψ X).2 h

/-- Extract equality of components from membership in an equifier. -/
lemma eq_of_mem_equifier {F G : K ⥤ L} {φ ψ : F ⟶ G} {X : K}
    (h : equifier φ ψ X) : φ.app X = ψ.app X :=
  (mem_equifier_iff φ ψ X).1 h

/-- The equifier of a natural transformation with itself contains every object. -/
lemma equifier_self {F G : K ⥤ L} (φ : F ⟶ G) : equifier φ φ = ⊤ := by
  apply top_unique
  intro X _
  exact mem_equifier φ φ rfl

/-- The joint equifier of families `φ, ψ : ∀ i, F i ⟶ G i` is the property of objects `X` at
which `(φ i).app X = (ψ i).app X` for every index `i`. -/
def jointEquifier {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) : ObjectProperty K :=
  fun X ↦ ∀ i, (φ i).app X = (ψ i).app X

/-- Membership in a joint equifier is exactly the family of component equalities. -/
@[simp]
lemma mem_jointEquifier_iff {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) (X : K) :
    jointEquifier φ ψ X ↔ ∀ i, (φ i).app X = (ψ i).app X :=
  Iff.rfl

/-- Introduce a membership proof for a joint equifier from all component equalities. -/
lemma mem_jointEquifier {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) {X : K} (h : ∀ i, (φ i).app X = (ψ i).app X) :
    jointEquifier φ ψ X :=
  (mem_jointEquifier_iff φ ψ X).2 h

/-- Extract any component equality from membership in a joint equifier. -/
lemma app_eq_of_mem_jointEquifier {ι : Type t} {F G : ι → K ⥤ L}
    {φ ψ : ∀ i, F i ⟶ G i} {X : K} (h : jointEquifier φ ψ X) (i : ι) :
    (φ i).app X = (ψ i).app X :=
  (mem_jointEquifier_iff φ ψ X).1 h i

/-- The joint equifier of a family of natural transformations with itself contains every object. -/
lemma jointEquifier_self {ι : Type t} {F G : ι → K ⥤ L}
    (φ : ∀ i, F i ⟶ G i) : jointEquifier φ φ = ⊤ := by
  apply top_unique
  intro X _
  exact mem_jointEquifier φ φ (fun _ ↦ rfl)

/-- A constant family indexed by `Unit` has the ordinary equifier as its joint equifier. -/
lemma jointEquifier_unit {F G : K ⥤ L} (φ ψ : F ⟶ G) :
    jointEquifier (F := fun _ : Unit ↦ F) (G := fun _ : Unit ↦ G)
      (fun _ ↦ φ) (fun _ ↦ ψ) = equifier φ ψ := by
  apply le_antisymm
  · intro X hX
    exact mem_equifier φ ψ (app_eq_of_mem_jointEquifier hX ())
  · intro X hX
    exact mem_jointEquifier _ _ (fun _ ↦ eq_of_mem_equifier hX)

open Limits

universe w w'

/-- The equifier of two natural transformations is closed under isomorphisms. -/
instance equifier_isClosedUnderIsomorphisms {F G : K ⥤ L} (φ ψ : F ⟶ G) :
    (equifier φ ψ).IsClosedUnderIsomorphisms := by
  sorry

/-- If `F` preserves a colimit cocone whose diagram objects lie in the equifier of `φ` and `ψ`,
then its cocone point also lies in that equifier. -/
lemma mem_equifier_of_isColimit {F G : K ⥤ L} (φ ψ : F ⟶ G)
    {J : Type w} [Category.{w'} J] {D : J ⥤ K} {c : Cocone D}
    [PreservesColimit D F] (hc : IsColimit c) (hD : ∀ j, equifier φ ψ (D.obj j)) :
    equifier φ ψ c.pt := by
  sorry

/-- If `G` preserves a limit cone whose diagram objects lie in the equifier of `φ` and `ψ`,
then its cone point also lies in that equifier. -/
lemma mem_equifier_of_isLimit {F G : K ⥤ L} (φ ψ : F ⟶ G)
    {J : Type w} [Category.{w'} J] {D : J ⥤ K} {c : Cone D}
    [PreservesLimit D G] (hc : IsLimit c) (hD : ∀ j, equifier φ ψ (D.obj j)) :
    equifier φ ψ c.pt := by
  sorry

/-- If `F` preserves all colimits of shape `J`, then the equifier of `φ` and `ψ` is closed under
colimits of shape `J`. -/
instance equifier_isClosedUnderColimitsOfShape {F G : K ⥤ L} (φ ψ : F ⟶ G)
    (J : Type w) [Category.{w'} J] [PreservesColimitsOfShape J F] :
    (equifier φ ψ).IsClosedUnderColimitsOfShape J := by
  sorry

/-- If `G` preserves all limits of shape `J`, then the equifier of `φ` and `ψ` is closed under
limits of shape `J`. -/
instance equifier_isClosedUnderLimitsOfShape {F G : K ⥤ L} (φ ψ : F ⟶ G)
    (J : Type w) [Category.{w'} J] [PreservesLimitsOfShape J G] :
    (equifier φ ψ).IsClosedUnderLimitsOfShape J := by
  sorry

/-- The identity natural transformation on the identity functor has the universal equifier. -/
example : equifier (F := 𝟭 K) (G := 𝟭 K) (𝟙 (𝟭 K)) (𝟙 (𝟭 K)) = ⊤ :=
  equifier_self (𝟙 (𝟭 K))

/-- The inclusion from the identity full subcategory recovers every original object. -/
example (X : K) :
    (equifier (F := 𝟭 K) (G := 𝟭 K) (𝟙 (𝟭 K)) (𝟙 (𝟭 K))).ι.obj
      (⟨X, mem_equifier _ _ rfl⟩ :
        (equifier (F := 𝟭 K) (G := 𝟭 K)
          (𝟙 (𝟭 K)) (𝟙 (𝟭 K))).FullSubcategory) = X :=
  ObjectProperty.ι_obj _

/-- A constant singleton family of identity transformations has the universal joint equifier. -/
example :
    jointEquifier (F := fun _ : Unit ↦ 𝟭 K) (G := fun _ : Unit ↦ 𝟭 K)
      (fun _ ↦ 𝟙 (𝟭 K)) (fun _ ↦ 𝟙 (𝟭 K)) = ⊤ :=
  jointEquifier_self (fun _ : Unit ↦ 𝟙 (𝟭 K))

/-- For a set equipped with an endomorphism, equifying the endomorphism with the identity says
precisely that every point is fixed. -/
example (A : Endofunctor.Algebra (𝟭 (Type u))) :
    equifier
      ({ app := fun A ↦ A.str
         naturality := fun _ _ f ↦ f.h } : Endofunctor.Algebra.forget (𝟭 (Type u)) ⟶
        Endofunctor.Algebra.forget (𝟭 (Type u))) (𝟙 _) A ↔
      ∀ x : A.a, A.str x = x := by
  rw [mem_equifier_iff]
  -- Expose the components `A.str` and `𝟙 A.a` to compare these Type morphisms as functions.
  change A.str = 𝟙 A.a ↔ ∀ x : A.a, A.str x = x
  constructor
  · intro h x
    exact (ConcreteCategory.congr_hom h x).trans (ConcreteCategory.id_apply (C := Type u) x)
  · intro h
    apply ConcreteCategory.hom_ext
    intro x
    exact (h x).trans (ConcreteCategory.id_apply (C := Type u) x).symm

end CategoryTheory
