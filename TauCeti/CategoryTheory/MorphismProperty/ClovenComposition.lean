/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Cloven

/-!
# Composition with a cloven left map

Let `F` be a functorial factorization for a weak factorization system `(L, R)`. If `A` is a
cloven left map and `g` belongs to `L` with `A.obj.right` as its source, this module constructs a
cloven left structure on `A.obj.hom ≫ g`. The square with components
`𝟙 A.obj.left` and `g` is a morphism of cloven left maps from `A` to the composite.

The section is a chosen diagonal in the square whose left vertical map is `g`, whose right
vertical map is the second factor of `A.obj.hom ≫ g`, whose top is
`A.sectionMap ≫ F.Z.map (𝟙, g)`, and whose bottom is the identity.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovL

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  {F : FunctorialFactorizationData L R}

/-- The square `(𝟙, g)` from a cloven left arrow to its composite with `g`. -/
def compSquare (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y) :
    A.obj ⟶ Arrow.mk (A.obj.hom ≫ g) :=
  Arrow.homMk (𝟙 A.obj.left) g (by simp)

@[simp]
lemma compSquare_left (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y) :
    (compSquare A g).left = 𝟙 A.obj.left :=
  rfl

@[simp]
lemma compSquare_right (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y) :
    (compSquare A g).right = g :=
  rfl

/-- The square against the composite's second factor whose diagonal defines the new section. -/
theorem compLiftSquare (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y) :
    CommSq (sectionMap A ≫ F.Z.map (compSquare A g)) g
      (F.p.app (Arrow.mk (A.obj.hom ≫ g))) (𝟙 Y) where
  w := by
    calc
      (sectionMap A ≫ F.Z.map (compSquare A g)) ≫
          F.p.app (Arrow.mk (A.obj.hom ≫ g)) =
          sectionMap A ≫ (F.Z.map (compSquare A g) ≫
            F.p.app (Arrow.mk (A.obj.hom ≫ g))) :=
        Category.assoc _ _ _
      _ = sectionMap A ≫ (F.p.app A.obj ≫ (compSquare A g).right) :=
        congrArg (fun k ↦ sectionMap A ≫ k) (F.p.naturality (compSquare A g))
      _ = (sectionMap A ≫ F.p.app A.obj) ≫ (compSquare A g).right :=
        (Category.assoc _ _ _).symm
      _ = 𝟙 A.obj.right ≫ g :=
        congrArg (fun k ↦ k ≫ g) (sectionMap_p A)
      _ = g ≫ 𝟙 Y := by simp

/-- A diagonal supplied by left lifting of `g` against the composite's second factor. -/
noncomputable def compLiftStruct (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) : CommSq.LiftStruct (compLiftSquare A g) :=
  ((hasLiftingProperty_of_wfs g (F.p.app (Arrow.mk (A.obj.hom ≫ g))) hg
    (F.hp (Arrow.mk (A.obj.hom ≫ g)))).sq_hasLift
      (compLiftSquare A g)).exists_lift.some

/-- The section selected for the composite of a cloven left arrow with `g`. -/
noncomputable def compSection (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) : Y ⟶ F.Z.obj (Arrow.mk (A.obj.hom ≫ g)) :=
  (compLiftStruct F A g hg).l

@[simp]
lemma compLiftStruct_l (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) : (compLiftStruct F A g hg).l = compSection F A g hg :=
  rfl

/-- The upper triangle of the lifting square defining `compSection`. -/
lemma g_compSection (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) :
    g ≫ compSection F A g hg = sectionMap A ≫ F.Z.map (compSquare A g) :=
  (compLiftStruct F A g hg).fac_left

/-- The lower triangle of the lifting square defining `compSection`. -/
lemma compSection_p (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) :
    compSection F A g hg ≫ F.p.app (Arrow.mk (A.obj.hom ≫ g)) = 𝟙 Y :=
  (compLiftStruct F A g hg).fac_right

/-- The composite and its selected section form the first factor of the composite. -/
lemma hom_compSection (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) :
    (A.obj.hom ≫ g) ≫ compSection F A g hg =
      F.i.app (Arrow.mk (A.obj.hom ≫ g)) := by
  calc
    (A.obj.hom ≫ g) ≫ compSection F A g hg =
        A.obj.hom ≫ (g ≫ compSection F A g hg) :=
      Category.assoc _ _ _
    _ = A.obj.hom ≫ (sectionMap A ≫ F.Z.map (compSquare A g)) :=
      congrArg (fun k ↦ A.obj.hom ≫ k) (g_compSection F A g hg)
    _ = (A.obj.hom ≫ sectionMap A) ≫ F.Z.map (compSquare A g) :=
      (Category.assoc _ _ _).symm
    _ = F.i.app A.obj ≫ F.Z.map (compSquare A g) :=
      congrArg (fun k ↦ k ≫ F.Z.map (compSquare A g)) (hom_sectionMap A)
    _ = (compSquare A g).left ≫ F.i.app (Arrow.mk (A.obj.hom ≫ g)) :=
      (F.i.naturality (compSquare A g)).symm
    _ = F.i.app (Arrow.mk (A.obj.hom ≫ g)) := by simp

/-- The cloven left structure on the composite with `g`, using exactly its two section laws. -/
noncomputable def compClovL (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) : ClovL F :=
  ofSection F (Arrow.mk (A.obj.hom ≫ g)) (compSection F A g hg)
    (hom_compSection F A g hg) (compSection_p F A g hg)

@[simp]
lemma compClovL_obj (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) :
    (compClovL F A g hg).obj = Arrow.mk (A.obj.hom ≫ g) :=
  rfl

@[simp]
lemma compClovL_str_left (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) :
    (compClovL F A g hg).str.left = 𝟙 A.obj.left :=
  rfl

@[simp]
lemma compClovL_str_right (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) :
    (compClovL F A g hg).str.right = compSection F A g hg :=
  rfl

@[simp]
lemma compClovL_sectionMap (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) :
    sectionMap (compClovL F A g hg) = compSection F A g hg :=
  rfl

@[simp]
lemma compClovL_forget_obj (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) :
    (forget F).obj (compClovL F A g hg) = Arrow.mk (A.obj.hom ≫ g) :=
  rfl

/-- The square `(𝟙, g)` is compatible with the original and composite cloven structures. -/
noncomputable def compClovLMor (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) : A ⟶ compClovL F A g hg :=
  homMk (compSquare A g) (g_compSection F A g hg).symm

@[simp]
lemma compClovLMor_f (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) :
    (compClovLMor F A g hg).f = compSquare A g :=
  rfl

@[simp]
lemma compClovLMor_left (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) :
    (compClovLMor F A g hg).f.left = 𝟙 A.obj.left :=
  rfl

@[simp]
lemma compClovLMor_right (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) :
    (compClovLMor F A g hg).f.right = g :=
  rfl

@[simp]
lemma compClovLMor_forget (F : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] (A : ClovL F) {Y : C} (g : A.obj.right ⟶ Y)
    (hg : L g) :
    (forget F).map (compClovLMor F A g hg) = compSquare A g :=
  rfl

end CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovL
