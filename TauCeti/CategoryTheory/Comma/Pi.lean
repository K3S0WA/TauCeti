/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# Arrow categories of product categories

An arrow in a product of categories is equivalently a family of arrows in the component
categories. The functor `CategoryTheory.Arrow.pi` implements this comparison explicitly.
-/

public section

namespace CategoryTheory.Arrow

open CategoryTheory

universe w v u

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- Take the component arrows of an arrow in a product category. -/
@[expose]
def pi : Arrow (∀ i, C i) ⥤ ∀ i, Arrow (C i) where
  obj f i := Arrow.mk (f.hom i)
  map φ i := Arrow.homMk (φ.left i) (φ.right i) (congrFun φ.w i)
  map_id _ := by
    funext i
    apply Arrow.hom_ext <;> rfl
  map_comp _ _ := by
    funext i
    apply Arrow.hom_ext <;> rfl

@[simp]
lemma pi_obj_left (f : Arrow (∀ i, C i)) (i : I) :
    ((pi (C := C)).obj f i).left = f.left i :=
  rfl

@[simp]
lemma pi_obj_right (f : Arrow (∀ i, C i)) (i : I) :
    ((pi (C := C)).obj f i).right = f.right i :=
  rfl

@[simp]
lemma pi_obj_hom (f : Arrow (∀ i, C i)) (i : I) :
    ((pi (C := C)).obj f i).hom = f.hom i :=
  rfl

@[simp]
lemma pi_map_left {f g : Arrow (∀ i, C i)} (φ : f ⟶ g) (i : I) :
    (((pi (C := C)).map φ) i).left = φ.left i :=
  rfl

@[simp]
lemma pi_map_right {f g : Arrow (∀ i, C i)} (φ : f ⟶ g) (i : I) :
    (((pi (C := C)).map φ) i).right = φ.right i :=
  rfl

/-- The component-arrow functor is faithful because a square in a product is determined by its
component squares. -/
instance pi_faithful : (pi (C := C)).Faithful where
  map_injective {f g} φ ψ h := by
    apply Arrow.hom_ext
    · funext i
      exact congrArg Arrow.Hom.left (congrFun h i)
    · funext i
      exact congrArg Arrow.Hom.right (congrFun h i)

/-- Every family of component squares assembles into a square in the product category. -/
instance pi_full : (pi (C := C)).Full where
  map_surjective {f g} φ := by
    let ψ : f ⟶ g := Arrow.homMk (fun i => (φ i).left) (fun i => (φ i).right)
      (funext fun i => (φ i).w)
    refine ⟨ψ, ?_⟩
    funext i
    apply Arrow.hom_ext <;> rfl

/-- Every family of arrows is, up to a componentwise identity isomorphism, the family of
components of its assembled arrow. -/
instance pi_essSurj : (pi (C := C)).EssSurj where
  mem_essImage f := by
    let g : Arrow (∀ i, C i) := Arrow.mk (fun i => (f i).hom)
    refine ⟨g, ⟨Pi.isoMk (fun i => ?_)⟩⟩
    exact Arrow.isoMk (Iso.refl _) (Iso.refl _)

/-- Componentwise arrows form an equivalence of categories. -/
instance pi_isEquivalence : (pi (C := C)).IsEquivalence where
  faithful := pi_faithful
  full := pi_full
  essSurj := pi_essSurj

end CategoryTheory.Arrow
