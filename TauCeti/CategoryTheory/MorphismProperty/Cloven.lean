/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Realization

/-!
# Cloven maps for a functorial factorization

For a fixed functorial factorization `F`, `ClovL F` is the category of coalgebras for its
copointed first-factor endofunctor and `ClovR F` is the category of algebras for its pointed
second-factor endofunctor. Thus the categories depend on `F`, not merely on its enclosing
morphism classes.

The public constructors use exactly the cloven-map equations. A left structure is `s` with
`f ≫ s = i_f` and `s ≫ p_f = 𝟙`; a right structure is `r` with `i_g ≫ r = 𝟙` and
`r ≫ g = p_g`. The remaining identity components of the structure squares and the (co)unit
laws are construction details, not additional mathematical inputs. The projection laws are the
corresponding eliminators. No weak-factorization-system or accessibility hypothesis is used.

The canonical structured lift and its two triangle laws are exposed for cloven objects.

## Main definitions

* `CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovL`
* `CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovR`
* `CategoryTheory.MorphismProperty.FunctorialFactorizationData.clovenLift`

-/

@[expose] public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}

/-- Cloven left maps for the chosen functorial factorization: coalgebras for `(Lfun, ε)`. -/
abbrev ClovL (F : FunctorialFactorizationData L R) :=
  CopointedEndofunctor.Coalgebra F.lFun F.copoint

/-- Cloven right maps for the chosen functorial factorization: algebras for `(Rfun, η)`. -/
abbrev ClovR (F : FunctorialFactorizationData L R) :=
  PointedEndofunctor.Algebra F.rFun F.point

namespace ClovL

variable {F : FunctorialFactorizationData L R}

/-- Construct a cloven left map from its section and precisely the two equations in GKR 2.8. -/
def ofSection (F : FunctorialFactorizationData L R) (f : Arrow C)
    (s : f.right ⟶ F.Z.obj f) (hom_s : f.hom ≫ s = F.i.app f)
    (s_p : s ≫ F.p.app f = 𝟙 f.right) : ClovL F where
  obj := f
  str := Arrow.homMk (𝟙 f.left) s ((Category.id_comp _).trans hom_s.symm)
  counit := by
    apply Arrow.hom_ext
    · -- The left component of the copoint is the identity.
      change 𝟙 f.left ≫ 𝟙 f.left = 𝟙 f.left
      exact Category.id_comp _
    · -- The right component is exactly the supplied section equation.
      change s ≫ F.p.app f = 𝟙 f.right
      exact s_p

@[simp]
lemma ofSection_obj (F : FunctorialFactorizationData L R) (f : Arrow C)
    (s : f.right ⟶ F.Z.obj f) (hom_s : f.hom ≫ s = F.i.app f)
    (s_p : s ≫ F.p.app f = 𝟙 f.right) :
    (ofSection F f s hom_s s_p).obj = f := rfl

@[simp]
lemma ofSection_str_left (F : FunctorialFactorizationData L R) (f : Arrow C)
    (s : f.right ⟶ F.Z.obj f) (hom_s : f.hom ≫ s = F.i.app f)
    (s_p : s ≫ F.p.app f = 𝟙 f.right) :
    (ofSection F f s hom_s s_p).str.left = 𝟙 f.left := rfl

@[simp]
lemma ofSection_str_right (F : FunctorialFactorizationData L R) (f : Arrow C)
    (s : f.right ⟶ F.Z.obj f) (hom_s : f.hom ≫ s = F.i.app f)
    (s_p : s ≫ F.p.app f = 𝟙 f.right) :
    (ofSection F f s hom_s s_p).str.right = s := rfl

/-- The section selected by a cloven left map. -/
abbrev sectionMap (A : ClovL F) : A.obj.right ⟶ F.Z.obj A.obj := A.str.right

/-- Elimination of the first cloven-left equation. -/
lemma hom_sectionMap (A : ClovL F) : A.obj.hom ≫ sectionMap A = F.i.app A.obj :=
  CopointedEndofunctor.Coalgebra.hom_str_right A

/-- Elimination of the second cloven-left equation. -/
lemma sectionMap_p (A : ClovL F) : sectionMap A ≫ F.p.app A.obj = 𝟙 A.obj.right :=
  CopointedEndofunctor.Coalgebra.str_right_copoint A

/-- The left component of a cloven-left structure square is the identity. -/
lemma str_left (A : ClovL F) : A.str.left = 𝟙 A.obj.left :=
  CopointedEndofunctor.Coalgebra.str_left A

/-- Compatibility of cloven-left sections with a morphism of coalgebras. -/
lemma sectionMap_naturality {A B : ClovL F} (φ : A ⟶ B) :
    sectionMap A ≫ F.Z.map φ.f = φ.f.right ≫ sectionMap B :=
  congrArg Arrow.Hom.right φ.comm

/-- The strict forgetful functor from cloven left maps to arrows. -/
def forget (F : FunctorialFactorizationData L R) : ClovL F ⥤ Arrow C :=
  CategoryTheory.CopointedEndofunctor.Coalgebra.forget F.lFun F.copoint

@[simp]
lemma forget_obj (F : FunctorialFactorizationData L R) (A : ClovL F) :
    (forget F).obj A = A.obj := rfl

@[simp]
lemma forget_map (F : FunctorialFactorizationData L R) {A B : ClovL F} (φ : A ⟶ B) :
    (forget F).map φ = φ.f := rfl

/-- Construct a morphism of left cloven maps from a square compatible with the sections. -/
def homMk {A B : ClovL F} (φ : A.obj ⟶ B.obj)
    (h : sectionMap A ≫ F.Z.map φ = φ.right ≫ sectionMap B) : A ⟶ B where
  f := φ
  comm := by
    apply Arrow.hom_ext
    -- The left components are identities, so their compatibility is automatic.
    · change A.str.left ≫ φ.left = φ.left ≫ B.str.left
      rw [CopointedEndofunctor.Coalgebra.str_left, CopointedEndofunctor.Coalgebra.str_left]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    -- The right component is exactly the supplied section compatibility.
    · change sectionMap A ≫ F.Z.map φ = φ.right ≫ sectionMap B
      exact h

@[simp]
lemma homMk_f {A B : ClovL F} (φ : A.obj ⟶ B.obj)
    (h : sectionMap A ≫ F.Z.map φ = φ.right ≫ sectionMap B) : (homMk φ h).f = φ :=
  rfl

@[simp]
lemma forget_homMk {A B : ClovL F} (φ : A.obj ⟶ B.obj)
    (h : sectionMap A ≫ F.Z.map φ = φ.right ≫ sectionMap B) :
    (forget F).map (homMk φ h) = φ :=
  rfl



/-- The canonical cloven left structure on an isomorphism. -/
noncomputable abbrev ofIsIso (F : FunctorialFactorizationData L R) (f : Arrow C)
    [IsIso f.hom] : ClovL F :=
  ofSection F f (inv f.hom ≫ F.i.app f) (by simp) (by simp [F.fac_app])

/-- The underlying arrow of the canonical iso-cloven structure is the given arrow. -/
@[simp] lemma ofIsIso_obj (F : FunctorialFactorizationData L R)
    (f : Arrow C) [IsIso f.hom] : (ofIsIso F f).obj = f := rfl

/-- The section of the canonical left iso-cloven structure is `inv f ≫ i_f`. -/
@[simp] lemma ofIsIso_sectionMap (F : FunctorialFactorizationData L R)
    (f : Arrow C) [IsIso f.hom] :
    sectionMap (ofIsIso F f) = inv f.hom ≫ F.i.app f := rfl

/-- Every square out of an isomorphism is compatible with its canonical cloven structure. -/
lemma ofIsIso_compatibility (F : FunctorialFactorizationData L R)
    {A : Arrow C} [IsIso A.hom] (B : ClovL F) (φ : A ⟶ B.obj) :
    (inv A.hom ≫ F.i.app A) ≫ F.Z.map φ = φ.right ≫ sectionMap B := by
  simp only [Category.assoc]
  rw [← F.i.naturality, ← hom_sectionMap, Arrow.leftFunc_map,
    ← Category.assoc φ.left B.obj.hom (sectionMap B), φ.w]
  simp

/-- Lift a square out of an isomorphism to a morphism of cloven left maps. -/
noncomputable def homMkOfIsIso (F : FunctorialFactorizationData L R)
    {A : Arrow C} [IsIso A.hom] (B : ClovL F) (φ : A ⟶ B.obj) :
    ofIsIso F A ⟶ B :=
  homMk φ (by
    simpa only [ofIsIso_obj, ofIsIso_sectionMap] using
      ofIsIso_compatibility F B φ)

/-- The square underlying `homMkOfIsIso` is the given square. -/
@[simp] lemma homMkOfIsIso_f (F : FunctorialFactorizationData L R)
    {A : Arrow C} [IsIso A.hom] (B : ClovL F) (φ : A ⟶ B.obj) :
    (homMkOfIsIso F B φ).f = φ := rfl

/-- The forgetful image of `homMkOfIsIso` is the given square. -/
@[simp] lemma homMkOfIsIso_forget (F : FunctorialFactorizationData L R)
    {A : Arrow C} [IsIso A.hom] (B : ClovL F) (φ : A ⟶ B.obj) :
    (forget F).map (homMkOfIsIso F B φ) = φ := rfl

end ClovL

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



/-- The canonical cloven right structure on an isomorphism. -/
noncomputable abbrev ofIsIso (F : FunctorialFactorizationData L R) (f : Arrow C)
    [IsIso f.hom] : ClovR F :=
  ofRetraction F f (F.p.app f ≫ inv f.hom) (by simp) (by simp)

/-- The underlying arrow of the canonical iso-cloven structure is the given arrow. -/
@[simp] lemma ofIsIso_obj (F : FunctorialFactorizationData L R)
    (f : Arrow C) [IsIso f.hom] : (ofIsIso F f).obj = f := rfl

/-- The retraction of the canonical right iso-cloven structure is `p_f ≫ inv f`. -/
@[simp] lemma ofIsIso_retractionMap (F : FunctorialFactorizationData L R)
    (f : Arrow C) [IsIso f.hom] :
    retractionMap (ofIsIso F f) = F.p.app f ≫ inv f.hom := rfl

/-- Every square into an isomorphism is compatible with its canonical cloven structure. -/
lemma ofIsIso_compatibility (F : FunctorialFactorizationData L R)
    (A : ClovR F) {B : Arrow C} [IsIso B.hom] (φ : A.obj ⟶ B) :
    F.Z.map φ ≫ F.p.app B ≫ inv B.hom = retractionMap A ≫ φ.left := by
  rw [← Category.assoc, F.p.naturality, ← retractionMap_hom,
    Arrow.rightFunc_map, Category.assoc A.retractionMap A.obj.hom φ.right, ← φ.w]
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Lift a square into an isomorphism to a morphism of cloven right maps. -/
noncomputable def homMkIntoIsIso (F : FunctorialFactorizationData L R)
    (A : ClovR F) {B : Arrow C} [IsIso B.hom] (φ : A.obj ⟶ B) :
    A ⟶ ofIsIso F B :=
  homMk φ (by
    simpa only [ofIsIso_obj, ofIsIso_retractionMap, Category.assoc] using
      ofIsIso_compatibility F A φ)

/-- The square underlying `homMkIntoIsIso` is the given square. -/
@[simp] lemma homMkIntoIsIso_f (F : FunctorialFactorizationData L R)
    (A : ClovR F) {B : Arrow C} [IsIso B.hom] (φ : A.obj ⟶ B) :
    (homMkIntoIsIso F A φ).f = φ := rfl

/-- The forgetful image of `homMkIntoIsIso` is the given square. -/
@[simp] lemma homMkIntoIsIso_forget (F : FunctorialFactorizationData L R)
    (A : ClovR F) {B : Arrow C} [IsIso B.hom] (φ : A.obj ⟶ B) :
    (forget F).map (homMkIntoIsIso F A φ) = φ := rfl

end ClovR

/-- The canonical diagonal fill-in from a cloven left map to a cloven right map. -/
def clovenLift (F : FunctorialFactorizationData L R) (A : ClovL F) (B : ClovR F)
    (φ : A.obj ⟶ B.obj) : Arrow.LiftStruct φ :=
  structuredLift F A B φ

@[simp]
lemma clovenLift_l (F : FunctorialFactorizationData L R) (A : ClovL F) (B : ClovR F)
    (φ : A.obj ⟶ B.obj) :
    (clovenLift F A B φ).l = A.str.right ≫ F.Z.map φ ≫ B.str.left :=
  structuredLift_l F A B φ

/-- The left triangle of the canonical cloven lift. -/
lemma clovenLift_fac_left (F : FunctorialFactorizationData L R) (A : ClovL F) (B : ClovR F)
    (φ : A.obj ⟶ B.obj) : A.obj.hom ≫ (clovenLift F A B φ).l = φ.left :=
  structuredLift_fac_left F A B φ

/-- The right triangle of the canonical cloven lift. -/
lemma clovenLift_fac_right (F : FunctorialFactorizationData L R) (A : ClovL F) (B : ClovR F)
    (φ : A.obj ⟶ B.obj) : (clovenLift F A B φ).l ≫ B.obj.hom = φ.right :=
  structuredLift_fac_right F A B φ

/-- A cloven left arrow lifts against every cloven right arrow for the same factorization. -/
theorem hasLiftingProperty_cloven (F : FunctorialFactorizationData L R)
    (A : ClovL F) (B : ClovR F) : HasLiftingProperty A.obj.hom B.obj.hom :=
  hasLiftingProperty_of_coalgebra_algebra F A B

end CategoryTheory.MorphismProperty.FunctorialFactorizationData
