/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Realization
public import TauCeti.CategoryTheory.Presentable.AlgebraEquifiers
public import TauCeti.CategoryTheory.Inserter.Algebra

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

Both categories are also compared, strictly over `Arrow C`, with the existing endofunctor
inserters and pointed/copointed equifiers. The canonical structured lift and its two triangle
laws are exposed for cloven objects.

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

/-- Forget the copoint equation, retaining the underlying endofunctor coalgebra. -/
def toEndofunctorCoalgebra (F : FunctorialFactorizationData L R) :
    ClovL F ⥤ Endofunctor.Coalgebra F.lFun where
  obj A := { V := A.obj, str := A.str }
  map φ := { f := φ.f, h := φ.comm }

/-- Forgetting the copoint equation is strictly compatible with both forgetful functors. -/
lemma toEndofunctorCoalgebra_comp_forget (F : FunctorialFactorizationData L R) :
    toEndofunctorCoalgebra F ⋙ Endofunctor.Coalgebra.forget F.lFun = forget F := rfl

/-- View a cloven left map in the inserter of the identity and the first-factor endofunctor. -/
def toInserter (F : FunctorialFactorizationData L R) :
    ClovL F ⥤ Inserter (𝟭 (Arrow C)) F.lFun :=
  toEndofunctorCoalgebra F ⋙ Endofunctor.Coalgebra.toInserter F.lFun

/-- The inserter comparison is strictly over `Arrow C`. -/
lemma toInserter_comp_proj (F : FunctorialFactorizationData L R) :
    toInserter F ⋙ Inserter.proj (𝟭 (Arrow C)) F.lFun = forget F := rfl

/-- The existing equivalence with the full subcategory cut out by the counit equifier. -/
def counitEquifierEquivalence (F : FunctorialFactorizationData L R) :
    ClovL F ≌
      (CategoryTheory.CopointedEndofunctor.Coalgebra.counitEquifier
        F.lFun F.copoint).FullSubcategory :=
  CategoryTheory.CopointedEndofunctor.Coalgebra.counitEquifierEquivalence F.lFun F.copoint

/-- The inserter and equifier comparisons agree strictly, including on morphisms. -/
lemma toInserter_eq_counitEquifier (F : FunctorialFactorizationData L R) :
    toInserter F = (counitEquifierEquivalence F).functor ⋙
      (CategoryTheory.CopointedEndofunctor.Coalgebra.counitEquifier
        F.lFun F.copoint).ι := rfl

/-- The counit-equifier equivalence is strictly over `Arrow C`. -/
lemma counitEquifierEquivalence_forget (F : FunctorialFactorizationData L R) :
    (counitEquifierEquivalence F).functor ⋙
      (CategoryTheory.CopointedEndofunctor.Coalgebra.counitEquifier
        F.lFun F.copoint).ι ⋙ Inserter.proj (𝟭 (Arrow C)) F.lFun = forget F :=
  CategoryTheory.CopointedEndofunctor.Coalgebra.toCounitEquifier_comp_forget
    F.lFun F.copoint

/-- The inverse counit-equifier comparison is also strictly over `Arrow C`. -/
lemma counitEquifierEquivalence_inverse_forget (F : FunctorialFactorizationData L R) :
    (counitEquifierEquivalence F).inverse ⋙ forget F =
      (CategoryTheory.CopointedEndofunctor.Coalgebra.counitEquifier
        F.lFun F.copoint).ι ⋙ Inserter.proj (𝟭 (Arrow C)) F.lFun :=
  CategoryTheory.CopointedEndofunctor.Coalgebra.ofCounitEquifier_comp_forget
    F.lFun F.copoint

@[simp]
lemma counitEquifierEquivalence_unit_app_f (F : FunctorialFactorizationData L R)
    (A : ClovL F) : ((counitEquifierEquivalence F).unit.app A).f = 𝟙 A.obj :=
  CategoryTheory.CopointedEndofunctor.Coalgebra.counitEquifierEquivalence_unit_app_f
    F.lFun F.copoint A

@[simp]
lemma counitEquifierEquivalence_counit_app_hom (F : FunctorialFactorizationData L R)
    (X : (CategoryTheory.CopointedEndofunctor.Coalgebra.counitEquifier
      F.lFun F.copoint).FullSubcategory) :
    ((counitEquifierEquivalence F).counit.app X).hom.hom = 𝟙 X.obj.obj :=
  CategoryTheory.CopointedEndofunctor.Coalgebra.counitEquifierEquivalence_counit_app_hom
    F.lFun F.copoint X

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

/-- Forget the point equation, retaining the underlying endofunctor algebra. -/
def toEndofunctorAlgebra (F : FunctorialFactorizationData L R) :
    ClovR F ⥤ Endofunctor.Algebra F.rFun where
  obj A := { a := A.obj, str := A.str }
  map φ := { f := φ.f, h := φ.comm }

/-- Forgetting the point equation is strictly compatible with both forgetful functors. -/
lemma toEndofunctorAlgebra_comp_forget (F : FunctorialFactorizationData L R) :
    toEndofunctorAlgebra F ⋙ Endofunctor.Algebra.forget F.rFun = forget F := rfl

/-- View a cloven right map in the inserter of the second-factor endofunctor and identity. -/
def toInserter (F : FunctorialFactorizationData L R) :
    ClovR F ⥤ Inserter F.rFun (𝟭 (Arrow C)) :=
  toEndofunctorAlgebra F ⋙ Endofunctor.Algebra.toInserter F.rFun

/-- The inserter comparison is strictly over `Arrow C`. -/
lemma toInserter_comp_proj (F : FunctorialFactorizationData L R) :
    toInserter F ⋙ Inserter.proj F.rFun (𝟭 (Arrow C)) = forget F := rfl

/-- The existing equivalence with the full subcategory cut out by the unit equifier. -/
def unitEquifierEquivalence (F : FunctorialFactorizationData L R) :
    ClovR F ≌
      (CategoryTheory.PointedEndofunctor.Algebra.unitEquifier
        F.rFun F.point).FullSubcategory :=
  CategoryTheory.PointedEndofunctor.Algebra.unitEquifierEquivalence F.rFun F.point

/-- The inserter and equifier comparisons agree strictly, including on morphisms. -/
lemma toInserter_eq_unitEquifier (F : FunctorialFactorizationData L R) :
    toInserter F = (unitEquifierEquivalence F).functor ⋙
      (CategoryTheory.PointedEndofunctor.Algebra.unitEquifier F.rFun F.point).ι := rfl

/-- The unit-equifier equivalence is strictly over `Arrow C`. -/
lemma unitEquifierEquivalence_forget (F : FunctorialFactorizationData L R) :
    (unitEquifierEquivalence F).functor ⋙
      (CategoryTheory.PointedEndofunctor.Algebra.unitEquifier F.rFun F.point).ι ⋙
        Inserter.proj F.rFun (𝟭 (Arrow C)) = forget F :=
  CategoryTheory.PointedEndofunctor.Algebra.toUnitEquifier_comp_forget F.rFun F.point

/-- The inverse unit-equifier comparison is also strictly over `Arrow C`. -/
lemma unitEquifierEquivalence_inverse_forget (F : FunctorialFactorizationData L R) :
    (unitEquifierEquivalence F).inverse ⋙ forget F =
      (CategoryTheory.PointedEndofunctor.Algebra.unitEquifier F.rFun F.point).ι ⋙
        Inserter.proj F.rFun (𝟭 (Arrow C)) :=
  CategoryTheory.PointedEndofunctor.Algebra.ofUnitEquifier_comp_forget F.rFun F.point

@[simp]
lemma unitEquifierEquivalence_unit_app_f (F : FunctorialFactorizationData L R)
    (A : ClovR F) : ((unitEquifierEquivalence F).unit.app A).f = 𝟙 A.obj :=
  CategoryTheory.PointedEndofunctor.Algebra.unitEquifierEquivalence_unit_app_f
    F.rFun F.point A

@[simp]
lemma unitEquifierEquivalence_counit_app_hom (F : FunctorialFactorizationData L R)
    (X : (CategoryTheory.PointedEndofunctor.Algebra.unitEquifier
      F.rFun F.point).FullSubcategory) :
    ((unitEquifierEquivalence F).counit.app X).hom.hom = 𝟙 X.obj.obj :=
  CategoryTheory.PointedEndofunctor.Algebra.unitEquifierEquivalence_counit_app_hom
    F.rFun F.point X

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
