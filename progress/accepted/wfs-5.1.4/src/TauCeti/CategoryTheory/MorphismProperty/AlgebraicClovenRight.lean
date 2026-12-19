/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Realization

/-!
# Right-cloven maps for a functorial factorization

For a fixed functorial factorization `F`, `ClovR F` is the category of pointed second-factor
algebras. The constructors use the right-cloven equations; no accessibility premise is added.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}

/-- Cloven right maps for the chosen functorial factorization: algebras for `(Rfun, η)`. -/
abbrev ClovR (F : FunctorialFactorizationData L R) :=
  PointedEndofunctor.Algebra F.rFun F.point


namespace ClovR

variable {F : FunctorialFactorizationData L R}

/-- Construct a cloven right map from its retraction and precisely the two equations in GKR 2.8. -/
def ofRetraction (F : FunctorialFactorizationData L R) (g : Arrow C)
    (r : F.Z.obj g ⟶ g.left) (i_r : F.i.app g ≫ r = 𝟙 g.left)
    (r_hom : r ≫ g.hom = F.p.app g) : ClovR F where
  obj := g
  str := Arrow.homMk r (𝟙 g.right) (r_hom.trans (Category.comp_id _).symm)
  unit := by
    apply Arrow.hom_ext
    · -- The left component is exactly the supplied retraction equation.
      change F.i.app g ≫ r = 𝟙 g.left
      exact i_r
    · -- The right component of the point is the identity.
      change 𝟙 g.right ≫ 𝟙 g.right = 𝟙 g.right
      exact Category.id_comp _

@[simp]
lemma ofRetraction_obj (F : FunctorialFactorizationData L R) (g : Arrow C)
    (r : F.Z.obj g ⟶ g.left) (i_r : F.i.app g ≫ r = 𝟙 g.left)
    (r_hom : r ≫ g.hom = F.p.app g) :
    (ofRetraction F g r i_r r_hom).obj = g := rfl

@[simp]
lemma ofRetraction_str_left (F : FunctorialFactorizationData L R) (g : Arrow C)
    (r : F.Z.obj g ⟶ g.left) (i_r : F.i.app g ≫ r = 𝟙 g.left)
    (r_hom : r ≫ g.hom = F.p.app g) :
    (ofRetraction F g r i_r r_hom).str.left = r := rfl

@[simp]
lemma ofRetraction_str_right (F : FunctorialFactorizationData L R) (g : Arrow C)
    (r : F.Z.obj g ⟶ g.left) (i_r : F.i.app g ≫ r = 𝟙 g.left)
    (r_hom : r ≫ g.hom = F.p.app g) :
    (ofRetraction F g r i_r r_hom).str.right = 𝟙 g.right := rfl

/-- The retraction selected by a cloven right map. -/
abbrev retractionMap (A : ClovR F) : F.Z.obj A.obj ⟶ A.obj.left := A.str.left

/-- Elimination of the first cloven-right equation. -/
lemma i_retractionMap (A : ClovR F) : F.i.app A.obj ≫ retractionMap A = 𝟙 A.obj.left :=
  PointedEndofunctor.Algebra.point_str_left A

/-- Elimination of the second cloven-right equation. -/
lemma retractionMap_hom (A : ClovR F) : retractionMap A ≫ A.obj.hom = F.p.app A.obj :=
  PointedEndofunctor.Algebra.str_left_hom A

/-- The right component of a cloven-right structure square is the identity. -/
lemma str_right (A : ClovR F) : A.str.right = 𝟙 A.obj.right :=
  PointedEndofunctor.Algebra.str_right A

/-- Compatibility of cloven-right retractions with a morphism of algebras. -/
lemma retractionMap_naturality {A B : ClovR F} (φ : A ⟶ B) :
    F.Z.map φ.f ≫ retractionMap B = retractionMap A ≫ φ.f.left :=
  congrArg Arrow.Hom.left φ.comm

/-- The strict forgetful functor from cloven right maps to arrows. -/
def forget (F : FunctorialFactorizationData L R) : ClovR F ⥤ Arrow C :=
  CategoryTheory.PointedEndofunctor.Algebra.forget F.rFun F.point

@[simp]
lemma forget_obj (F : FunctorialFactorizationData L R) (A : ClovR F) :
    (forget F).obj A = A.obj := rfl

@[simp]
lemma forget_map (F : FunctorialFactorizationData L R) {A B : ClovR F} (φ : A ⟶ B) :
    (forget F).map φ = φ.f := rfl

/-- Construct a morphism of right cloven maps from a square compatible with the retractions. -/
def homMk {A B : ClovR F} (φ : A.obj ⟶ B.obj)
    (h : F.Z.map φ ≫ retractionMap B = retractionMap A ≫ φ.left) : A ⟶ B where
  f := φ
  comm := by
    apply Arrow.hom_ext
    -- The left component is exactly the supplied retraction compatibility.
    · change F.Z.map φ ≫ retractionMap B = retractionMap A ≫ φ.left
      exact h
    -- The right components are identities, so their compatibility is automatic.
    · change φ.right ≫ B.str.right = A.str.right ≫ φ.right
      rw [PointedEndofunctor.Algebra.str_right, PointedEndofunctor.Algebra.str_right]
      exact (Category.comp_id _).trans (Category.id_comp _).symm

@[simp]
lemma homMk_f {A B : ClovR F} (φ : A.obj ⟶ B.obj)
    (h : F.Z.map φ ≫ retractionMap B = retractionMap A ≫ φ.left) : (homMk φ h).f = φ :=
  rfl

@[simp]
lemma forget_homMk {A B : ClovR F} (φ : A.obj ⟶ B.obj)
    (h : F.Z.map φ ≫ retractionMap B = retractionMap A ≫ φ.left) :
    (forget F).map (homMk φ h) = φ :=
  rfl


end ClovR

end CategoryTheory.MorphismProperty.FunctorialFactorizationData
