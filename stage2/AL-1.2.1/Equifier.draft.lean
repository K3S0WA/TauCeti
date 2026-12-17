/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Equifiers of natural transformations

Draft outline only. The final file replaces every `sorry` below.
-/

public section

namespace CategoryTheory

universe v v' u u' t

variable {K : Type u} [Category.{v} K] {L : Type u'} [Category.{v'} L]

/-- The objects on which two natural transformations agree. -/
def equifier {F G : K ⥤ L} (φ ψ : F ⟶ G) : ObjectProperty K :=
  fun X ↦ φ.app X = ψ.app X

@[simp] lemma mem_equifier_iff {F G : K ⥤ L} (φ ψ : F ⟶ G) (X : K) :
    equifier φ ψ X ↔ φ.app X = ψ.app X := by
  sorry

lemma mem_equifier {F G : K ⥤ L} (φ ψ : F ⟶ G) {X : K}
    (h : φ.app X = ψ.app X) : equifier φ ψ X := by
  sorry

lemma eq_of_mem_equifier {F G : K ⥤ L} {φ ψ : F ⟶ G} {X : K}
    (h : equifier φ ψ X) : φ.app X = ψ.app X := by
  sorry

lemma equifier_self {F G : K ⥤ L} (φ : F ⟶ G) : equifier φ φ = ⊤ := by
  sorry

/-- The objects on which every indexed pair of natural transformations agrees. -/
def jointEquifier {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) : ObjectProperty K :=
  fun X ↦ ∀ i, (φ i).app X = (ψ i).app X

@[simp] lemma mem_jointEquifier_iff {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) (X : K) :
    jointEquifier φ ψ X ↔ ∀ i, (φ i).app X = (ψ i).app X := by
  sorry

lemma mem_jointEquifier {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) {X : K} (h : ∀ i, (φ i).app X = (ψ i).app X) :
    jointEquifier φ ψ X := by
  sorry

lemma app_eq_of_mem_jointEquifier {ι : Type t} {F G : ι → K ⥤ L}
    {φ ψ : ∀ i, F i ⟶ G i} {X : K} (h : jointEquifier φ ψ X) (i : ι) :
    (φ i).app X = (ψ i).app X := by
  sorry

lemma jointEquifier_self {ι : Type t} {F G : ι → K ⥤ L}
    (φ : ∀ i, F i ⟶ G i) : jointEquifier φ φ = ⊤ := by
  sorry

lemma jointEquifier_unit {F G : K ⥤ L} (φ ψ : F ⟶ G) :
    jointEquifier (F := fun _ : Unit ↦ F) (G := fun _ : Unit ↦ G)
      (fun _ ↦ φ) (fun _ ↦ ψ) = equifier φ ψ := by
  sorry

example {K : Type u} [Category.{v} K] :
    equifier (F := 𝟭 K) (G := 𝟭 K) (𝟙 (𝟭 K)) (𝟙 (𝟭 K)) = ⊤ := by
  sorry

example (A : Endofunctor.Algebra (𝟭 (Type u))) :
    equifier
      ({ app := fun A ↦ A.str
         naturality := fun _ _ f ↦ f.h } : Endofunctor.Algebra.forget (𝟭 (Type u)) ⟶
        Endofunctor.Algebra.forget (𝟭 (Type u))) (𝟙 _) A ↔
      ∀ x : A.a, A.str x = x := by
  sorry

end CategoryTheory
