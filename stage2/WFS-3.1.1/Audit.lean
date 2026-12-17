/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.MorphismProperty.Concrete

/-!
# Pointed endofunctors of a functorial factorization

A functorial factorization sends an arrow `f` to `i_f ≫ p_f`. The first and second factors define
endofunctors `lFun` and `rFun` of the arrow category. These have a canonical copoint and point,
respectively. No weak-factorization-system or accessibility hypothesis is needed.

Realization of a weak factorization system and the later coalgebra and algebra constructions are
not proved here; they are deferred to §3.1.2 and the subsequent roadmap targets.
-/

public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R)

/-- The endofunctor of `Arrow C` sending an arrow to the first factor `i_f` of its
factorization. Functoriality follows from naturality of `F.i`. -/
@[expose]
def lFun : Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (F.i.app f)
  map φ := Arrow.homMk φ.left (F.Z.map φ) (F.i.naturality φ)

/-- The endofunctor of `Arrow C` sending an arrow to the second factor `p_f` of its
factorization. Functoriality follows from naturality of `F.p`. -/
@[expose]
def rFun : Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (F.p.app f)
  map φ := Arrow.homMk (F.Z.map φ) φ.right (F.p.naturality φ)

/-- The copoint of the first-factor endofunctor. At `f`, it is the square from `i_f` to `f` with
components `𝟙 f.left` and `p_f`; its commutativity is the factorization identity `i_f ≫ p_f = f`. -/
@[expose]
def copoint : lFun F ⟶ 𝟭 (Arrow C) where
  app f := Arrow.homMk (𝟙 f.left) (F.p.app f) (by simp [lFun])
  naturality f g φ := by
    -- Equality of Arrow morphisms is checked separately on their two components.
    ext
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact F.p.naturality φ

/-- The point of the second-factor endofunctor. At `f`, it is the square from `f` to `p_f` with
components `i_f` and `𝟙 f.right`; its commutativity is the factorization identity. -/
@[expose]
def point : 𝟭 (Arrow C) ⟶ rFun F where
  app f := Arrow.homMk (F.i.app f) (𝟙 f.right) (by simp [rFun])
  naturality f g φ := by
    -- Equality of Arrow morphisms is checked separately on their two components.
    ext
    · exact F.i.naturality φ
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

lemma lFun_obj (f : Arrow C) : (lFun F).obj f = Arrow.mk (F.i.app f) := rfl

@[simp]
lemma lFun_obj_left (f : Arrow C) : ((lFun F).obj f).left = f.left := rfl

@[simp]
lemma lFun_obj_right (f : Arrow C) : ((lFun F).obj f).right = F.Z.obj f := rfl

@[simp]
lemma lFun_obj_hom (f : Arrow C) : ((lFun F).obj f).hom = F.i.app f := rfl

@[simp]
lemma lFun_map_left {f g : Arrow C} (φ : f ⟶ g) : ((lFun F).map φ).left = φ.left := rfl

@[simp]
lemma lFun_map_right {f g : Arrow C} (φ : f ⟶ g) :
    ((lFun F).map φ).right = F.Z.map φ := rfl

lemma rFun_obj (f : Arrow C) : (rFun F).obj f = Arrow.mk (F.p.app f) := rfl

@[simp]
lemma rFun_obj_left (f : Arrow C) : ((rFun F).obj f).left = F.Z.obj f := rfl

@[simp]
lemma rFun_obj_right (f : Arrow C) : ((rFun F).obj f).right = f.right := rfl

@[simp]
lemma rFun_obj_hom (f : Arrow C) : ((rFun F).obj f).hom = F.p.app f := rfl

@[simp]
lemma rFun_map_left {f g : Arrow C} (φ : f ⟶ g) :
    ((rFun F).map φ).left = F.Z.map φ := rfl

@[simp]
lemma rFun_map_right {f g : Arrow C} (φ : f ⟶ g) : ((rFun F).map φ).right = φ.right := rfl

@[simp]
lemma copoint_app_left (f : Arrow C) : ((copoint F).app f).left = 𝟙 f.left := rfl

@[simp]
lemma copoint_app_right (f : Arrow C) : ((copoint F).app f).right = F.p.app f := rfl

@[simp]
lemma point_app_left (f : Arrow C) : ((point F).app f).left = F.i.app f := rfl

@[simp]
lemma point_app_right (f : Arrow C) : ((point F).app f).right = 𝟙 f.right := rfl

section ConcreteExample

/-- The range factorization of `Bool ⟶ PUnit` has a nontrivial middle object computed by the
first-factor endofunctor. -/
example :
    ((lFun CategoryTheory.functorialSurjectiveInjectiveFactorizationData).obj
      (Arrow.mk (T := Type 0) (↾fun _ : Bool ↦ PUnit.unit))).right =
        Set.range (fun _ : Bool ↦ PUnit.unit) := rfl

/-- The middle object of the second-factor arrow is the same range subtype. -/
example :
    ((rFun CategoryTheory.functorialSurjectiveInjectiveFactorizationData).obj
      (Arrow.mk (T := Type 0) (↾fun _ : Bool ↦ PUnit.unit))).left =
        Set.range (fun _ : Bool ↦ PUnit.unit) := rfl

/-- The copoint on this explicit map is the inclusion of the range into `PUnit`. -/
example :
    ((copoint CategoryTheory.functorialSurjectiveInjectiveFactorizationData).app
      (Arrow.mk (T := Type 0) (↾fun _ : Bool ↦ PUnit.unit))).right =
        ↾fun y : Set.range (fun _ : Bool ↦ PUnit.unit) ↦ y.1 := rfl

/-- The point on this explicit map sends each Boolean to its range witness. -/
example :
    ((point CategoryTheory.functorialSurjectiveInjectiveFactorizationData).app
      (Arrow.mk (T := Type 0) (↾fun _ : Bool ↦ PUnit.unit))).left =
        ↾fun b : Bool ↦
          (⟨PUnit.unit, ⟨b, rfl⟩⟩ : Set.range (fun _ : Bool ↦ PUnit.unit)) := rfl

end ConcreteExample

end CategoryTheory.MorphismProperty.FunctorialFactorizationData

open CategoryTheory.MorphismProperty

#check @FunctorialFactorizationData.lFun
#check @FunctorialFactorizationData.rFun
#check @FunctorialFactorizationData.copoint
#check @FunctorialFactorizationData.point
#check @FunctorialFactorizationData.lFun_obj
#check @FunctorialFactorizationData.lFun_obj_left
#check @FunctorialFactorizationData.lFun_obj_right
#check @FunctorialFactorizationData.lFun_obj_hom
#check @FunctorialFactorizationData.lFun_map_left
#check @FunctorialFactorizationData.lFun_map_right
#check @FunctorialFactorizationData.rFun_obj
#check @FunctorialFactorizationData.rFun_obj_left
#check @FunctorialFactorizationData.rFun_obj_right
#check @FunctorialFactorizationData.rFun_obj_hom
#check @FunctorialFactorizationData.rFun_map_left
#check @FunctorialFactorizationData.rFun_map_right
#check @FunctorialFactorizationData.copoint_app_left
#check @FunctorialFactorizationData.copoint_app_right
#check @FunctorialFactorizationData.point_app_left
#check @FunctorialFactorizationData.point_app_right

#print axioms FunctorialFactorizationData.lFun
#print axioms FunctorialFactorizationData.rFun
#print axioms FunctorialFactorizationData.copoint
#print axioms FunctorialFactorizationData.point
