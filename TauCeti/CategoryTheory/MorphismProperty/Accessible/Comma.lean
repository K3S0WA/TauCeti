/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Accessible
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.LiftingProperties.Over
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.WithTerminal.Cone

/-!
# Accessible weak factorization systems in slice categories

Weak factorization systems restrict to over and under categories by forgetting to the underlying
category. A functorial factorization restricts by giving its middle object the structure map
determined by its second or first factor, respectively. These middle-object functors are
accessible, so the restricted weak factorization systems are accessible as well.
-/

public section

namespace CategoryTheory.MorphismProperty

open CategoryTheory CategoryTheory.Limits

universe w v u v₂ u₂

variable {C : Type u} [Category.{v} C]
variable {L R : MorphismProperty C}

namespace MapFactorizationData

/-- Restrict a factorization along `f.left` to the over category. The middle object has
structure map `d.p ≫ B.hom`. -/
@[expose]
def over {X : C} {A B : CategoryTheory.Over X} {f : A ⟶ B}
    (d : MapFactorizationData L R f.left) : MapFactorizationData L.over R.over f where
  Z := CategoryTheory.Over.mk (d.p ≫ B.hom)
  i := CategoryTheory.Over.homMk d.i (by
      change d.i ≫ d.p ≫ B.hom = A.hom
      rw [← Category.assoc, d.fac, CategoryTheory.Over.w f])
  p := CategoryTheory.Over.homMk d.p
  fac := by
    ext
    exact d.fac
  hi := d.hi
  hp := d.hp

/-- Restrict a factorization along `f.right` to the under category. The middle object has
structure map `A.hom ≫ d.i`. -/
@[expose]
def under {X : C} {A B : CategoryTheory.Under X} {f : A ⟶ B}
    (d : MapFactorizationData L R f.right) : MapFactorizationData L.under R.under f where
  Z := CategoryTheory.Under.mk (A.hom ≫ d.i)
  i := CategoryTheory.Under.homMk d.i
  p := CategoryTheory.Under.homMk d.p (by
      change (A.hom ≫ d.i) ≫ d.p = B.hom
      rw [Category.assoc, d.fac, CategoryTheory.Under.w f])
  fac := by
    ext
    exact d.fac
  hi := d.hi
  hp := d.hp

@[simp] lemma over_Z_left {X : C} {A B : CategoryTheory.Over X} {f : A ⟶ B}
    (d : MapFactorizationData L R f.left) : (d.over (f := f)).Z.left = d.Z := rfl

@[simp] lemma over_Z_hom {X : C} {A B : CategoryTheory.Over X} {f : A ⟶ B}
    (d : MapFactorizationData L R f.left) : (d.over (f := f)).Z.hom = d.p ≫ B.hom := rfl

@[simp] lemma over_i_left {X : C} {A B : CategoryTheory.Over X} {f : A ⟶ B}
    (d : MapFactorizationData L R f.left) : (d.over (f := f)).i.left = d.i := rfl

@[simp] lemma over_p_left {X : C} {A B : CategoryTheory.Over X} {f : A ⟶ B}
    (d : MapFactorizationData L R f.left) : (d.over (f := f)).p.left = d.p := rfl

@[simp] lemma under_Z_right {X : C} {A B : CategoryTheory.Under X} {f : A ⟶ B}
    (d : MapFactorizationData L R f.right) : (d.under (f := f)).Z.right = d.Z := rfl

@[simp] lemma under_Z_hom {X : C} {A B : CategoryTheory.Under X} {f : A ⟶ B}
    (d : MapFactorizationData L R f.right) : (d.under (f := f)).Z.hom = A.hom ≫ d.i := rfl

@[simp] lemma under_i_right {X : C} {A B : CategoryTheory.Under X} {f : A ⟶ B}
    (d : MapFactorizationData L R f.right) : (d.under (f := f)).i.right = d.i := rfl

@[simp] lemma under_p_right {X : C} {A B : CategoryTheory.Under X} {f : A ⟶ B}
    (d : MapFactorizationData L R f.right) : (d.under (f := f)).p.right = d.p := rfl

end MapFactorizationData

namespace FunctorialFactorizationData

variable (F : FunctorialFactorizationData L R)

/-- The underlying middle-object functor of the restricted over factorization. -/
@[expose]
def overZ (F : FunctorialFactorizationData L R) (X : C) :
    Arrow (CategoryTheory.Over X) ⥤ CategoryTheory.Over X where
  obj f := CategoryTheory.Over.mk
    (F.p.app ((CategoryTheory.Over.forget X).mapArrow.obj f) ≫ f.right.hom)
  map φ := CategoryTheory.Over.homMk (F.Z.map ((CategoryTheory.Over.forget X).mapArrow.map φ)) (by
    dsimp
    rw [← Category.assoc, F.p.naturality, Category.assoc]
    dsimp
    rw [CategoryTheory.Over.w φ.right])
  map_id f := by
    ext
    exact F.Z.map_id _
  map_comp φ ψ := by
    ext
    simp only [Functor.map_comp]
    rfl

/-- The underlying middle-object functor of the restricted under factorization. -/
@[expose]
def underZ (F : FunctorialFactorizationData L R) (X : C) :
    Arrow (CategoryTheory.Under X) ⥤ CategoryTheory.Under X where
  obj f := CategoryTheory.Under.mk
    (f.left.hom ≫ F.i.app ((CategoryTheory.Under.forget X).mapArrow.obj f))
  map φ := CategoryTheory.Under.homMk
    (F.Z.map ((CategoryTheory.Under.forget X).mapArrow.map φ)) (by
    dsimp
    rw [Category.assoc, ← F.i.naturality]
    dsimp
    rw [← Category.assoc, CategoryTheory.Under.w φ.left])
  map_id f := by
    ext
    exact F.Z.map_id _
  map_comp φ ψ := by
    ext
    simp only [Functor.map_comp]
    rfl

/-- Restrict a functorial factorization to `CategoryTheory.Over X`. -/
@[expose]
def overFactorizationData (F : FunctorialFactorizationData L R) (X : C) :
    FunctorialFactorizationData (L.over (X := X)) (R.over (X := X)) where
  Z := F.overZ X
  i :=
    { app f := CategoryTheory.Over.homMk (F.i.app ((CategoryTheory.Over.forget X).mapArrow.obj f))
        (by
          change F.i.app ((CategoryTheory.Over.forget X).mapArrow.obj f) ≫
            F.p.app ((CategoryTheory.Over.forget X).mapArrow.obj f) ≫ f.right.hom = f.left.hom
          rw [← Category.assoc, F.fac_app]
          change f.hom.left ≫ f.right.hom = f.left.hom
          exact CategoryTheory.Over.w f.hom)
      naturality f g φ := by
        ext
        exact F.i.naturality ((CategoryTheory.Over.forget X).mapArrow.map φ) }
  p :=
    { app f := CategoryTheory.Over.homMk (F.p.app ((CategoryTheory.Over.forget X).mapArrow.obj f))
      naturality f g φ := by
        ext
        exact F.p.naturality ((CategoryTheory.Over.forget X).mapArrow.map φ) }
  fac := by
    ext f
    exact F.fac_app
  hi f := F.hi _
  hp f := F.hp _

/-- Restrict a functorial factorization to `CategoryTheory.Under X`. -/
@[expose]
def underFactorizationData (F : FunctorialFactorizationData L R) (X : C) :
    FunctorialFactorizationData (L.under (X := X)) (R.under (X := X)) where
  Z := F.underZ X
  i :=
    { app f := CategoryTheory.Under.homMk (F.i.app ((CategoryTheory.Under.forget X).mapArrow.obj f))
      naturality f g φ := by
        ext
        exact F.i.naturality ((CategoryTheory.Under.forget X).mapArrow.map φ) }
  p :=
    { app f := CategoryTheory.Under.homMk (F.p.app ((CategoryTheory.Under.forget X).mapArrow.obj f))
        (by
          change (f.left.hom ≫ F.i.app ((CategoryTheory.Under.forget X).mapArrow.obj f)) ≫
            F.p.app ((CategoryTheory.Under.forget X).mapArrow.obj f) = f.right.hom
          rw [Category.assoc, F.fac_app]
          change f.left.hom ≫ f.hom.right = f.right.hom
          exact CategoryTheory.Under.w f.hom)
      naturality f g φ := by
        ext
        exact F.p.naturality ((CategoryTheory.Under.forget X).mapArrow.map φ) }
  fac := by
    ext f
    exact F.fac_app
  hi f := F.hi _
  hp f := F.hp _

@[simp] lemma overZ_obj_left (f : Arrow (CategoryTheory.Over X)) :
    ((F.overZ X).obj f).left = F.Z.obj ((CategoryTheory.Over.forget X).mapArrow.obj f) := rfl

@[simp] lemma overZ_obj_hom (f : Arrow (CategoryTheory.Over X)) :
    ((F.overZ X).obj f).hom =
      F.p.app ((CategoryTheory.Over.forget X).mapArrow.obj f) ≫ f.right.hom := rfl

@[simp] lemma overZ_map_left {f g : Arrow (CategoryTheory.Over X)} (φ : f ⟶ g) :
    ((F.overZ X).map φ).left = F.Z.map ((CategoryTheory.Over.forget X).mapArrow.map φ) := rfl

@[simp] lemma underZ_obj_right (f : Arrow (CategoryTheory.Under X)) :
    ((F.underZ X).obj f).right = F.Z.obj ((CategoryTheory.Under.forget X).mapArrow.obj f) := rfl

@[simp] lemma underZ_obj_hom (f : Arrow (CategoryTheory.Under X)) :
    ((F.underZ X).obj f).hom =
      f.left.hom ≫ F.i.app ((CategoryTheory.Under.forget X).mapArrow.obj f) := rfl

@[simp] lemma underZ_map_right {f g : Arrow (CategoryTheory.Under X)} (φ : f ⟶ g) :
    ((F.underZ X).map φ).right = F.Z.map ((CategoryTheory.Under.forget X).mapArrow.map φ) := rfl

@[simp] lemma overFactorizationData_Z : (F.overFactorizationData X).Z = F.overZ X := rfl

@[simp] lemma underFactorizationData_Z : (F.underFactorizationData X).Z = F.underZ X := rfl

@[simp] lemma overFactorizationData_i_app_left (f : Arrow (CategoryTheory.Over X)) :
    ((F.overFactorizationData X).i.app f).left =
      F.i.app ((CategoryTheory.Over.forget X).mapArrow.obj f) := rfl

@[simp] lemma overFactorizationData_p_app_left (f : Arrow (CategoryTheory.Over X)) :
    ((F.overFactorizationData X).p.app f).left =
      F.p.app ((CategoryTheory.Over.forget X).mapArrow.obj f) := rfl

@[simp] lemma underFactorizationData_i_app_right (f : Arrow (CategoryTheory.Under X)) :
    ((F.underFactorizationData X).i.app f).right =
      F.i.app ((CategoryTheory.Under.forget X).mapArrow.obj f) := rfl

@[simp] lemma underFactorizationData_p_app_right (f : Arrow (CategoryTheory.Under X)) :
    ((F.underFactorizationData X).p.app f).right =
      F.p.app ((CategoryTheory.Under.forget X).mapArrow.obj f) := rfl

lemma overFactorizationData_factorizationData {A B : CategoryTheory.Over X} (f : A ⟶ B) :
    (F.overFactorizationData X).factorizationData f =
      (F.factorizationData f.left).over (f := f) := rfl

lemma underFactorizationData_factorizationData {A B : CategoryTheory.Under X} (f : A ⟶ B) :
    (F.underFactorizationData X).factorizationData f =
      (F.factorizationData f.right).under (f := f) := rfl

private lemma isCardinalAccessible_mapArrow {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory C κ] [IsCardinalAccessibleCategory D κ]
    [G.IsCardinalAccessible κ] : G.mapArrow.IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := (Arrow.leftFunc : Arrow C ⥤ C).preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := (Arrow.rightFunc : Arrow C ⥤ C).preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact { preserves {c} hc := ⟨by
    apply Comma.fstSndJointlyReflectColimit
    · exact isColimitOfPreserves G (isColimitOfPreserves Arrow.leftFunc hc)
    · exact isColimitOfPreserves G (isColimitOfPreserves Arrow.rightFunc hc)⟩ }

private lemma isCardinalAccessible_overZ (F : FunctorialFactorizationData L R) (X : C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    [IsCardinalAccessibleCategory (CategoryTheory.Over X) κ]
    [IsCardinalAccessibleCategory (Arrow C) κ]
    [(CategoryTheory.Over.forget X).IsCardinalAccessible κ] [F.Z.IsCardinalAccessible κ] :
    (F.overZ X).IsCardinalAccessible κ := by
  have := isCardinalAccessible_mapArrow (CategoryTheory.Over.forget X) κ
  let G := (CategoryTheory.Over.forget X).mapArrow ⋙ F.Z
  let _ : G.IsCardinalAccessible κ := by
    dsimp [G]
    infer_instance
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact { preserves {c} hc := ⟨by
    apply Comma.fstSndJointlyReflectColimit
    · exact isColimitOfPreserves G hc
    · exact punitCoconeIsColimit⟩ }

private lemma isCardinalAccessible_underZ (F : FunctorialFactorizationData L R) (X : C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    [IsCardinalAccessibleCategory (CategoryTheory.Under X) κ]
    [IsCardinalAccessibleCategory (Arrow C) κ]
    [(CategoryTheory.Under.forget X).IsCardinalAccessible κ] [F.Z.IsCardinalAccessible κ] :
    (F.underZ X).IsCardinalAccessible κ := by
  have := isCardinalAccessible_mapArrow (CategoryTheory.Under.forget X) κ
  let G := (CategoryTheory.Under.forget X).mapArrow ⋙ F.Z
  let _ : G.IsCardinalAccessible κ := by
    dsimp [G]
    infer_instance
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact { preserves {c} hc := ⟨by
    let _ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    let _ : IsConnected J := IsFiltered.isConnected J
    let _ : PreservesColimit ((K ⋙ F.underZ X) ⋙ Comma.fst (Functor.fromPUnit X) (𝟭 C))
        (Functor.fromPUnit X) := by
      refine preservesColimit_of_preserves_colimit_cocone
        (t := (Comma.fst (Functor.fromPUnit X) (𝟭 C)).mapCocone
          ((F.underZ X).mapCocone c)) punitCoconeIsColimit ?_
      exact isColimitConstCocone J X
    apply Comma.fstSndJointlyReflectColimit
    · exact punitCoconeIsColimit
    · exact isColimitOfPreserves G hc⟩ }

/-- The actual middle-object functor of the restricted over factorization is accessible. -/
lemma overFactorizationData_Z_isAccessible [IsAccessibleCategory.{w} C]
    (F : FunctorialFactorizationData L R) (X : C) [F.Z.IsAccessible.{w}] :
    (F.overFactorizationData X).Z.IsAccessible.{w} := by
  change (F.overZ X).IsAccessible.{w}
  obtain ⟨κ, _, h₁, h₂, h₃, _, h₄, h₅, _, _⟩ :=
    IsCardinalAccessibleCategory.uniformization_pair (CategoryTheory.Over.forget X) F.Z
  let _ : IsCardinalAccessibleCategory (CategoryTheory.Over X) κ := h₁
  let _ : IsCardinalAccessibleCategory C κ := h₂
  let _ : IsCardinalAccessibleCategory (Arrow C) κ := h₃
  let _ : (CategoryTheory.Over.forget X).IsCardinalAccessible κ := h₄
  let _ : F.Z.IsCardinalAccessible κ := h₅
  exact ⟨κ, inferInstance, isCardinalAccessible_overZ F X κ⟩

/-- The actual middle-object functor of the restricted under factorization is accessible. -/
lemma underFactorizationData_Z_isAccessible [IsAccessibleCategory.{w} C]
    (F : FunctorialFactorizationData L R) (X : C) [F.Z.IsAccessible.{w}] :
    (F.underFactorizationData X).Z.IsAccessible.{w} := by
  change (F.underZ X).IsAccessible.{w}
  obtain ⟨κ, _, h₁, h₂, h₃, _, h₄, h₅, _, _⟩ :=
    IsCardinalAccessibleCategory.uniformization_pair (CategoryTheory.Under.forget X) F.Z
  let _ : IsCardinalAccessibleCategory (CategoryTheory.Under X) κ := h₁
  let _ : IsCardinalAccessibleCategory C κ := h₂
  let _ : IsCardinalAccessibleCategory (Arrow C) κ := h₃
  let _ : (CategoryTheory.Under.forget X).IsCardinalAccessible κ := h₄
  let _ : F.Z.IsCardinalAccessible κ := h₅
  exact ⟨κ, inferInstance, isCardinalAccessible_underZ F X κ⟩

end FunctorialFactorizationData

/-- Factorization of underlying morphisms gives factorization in an over category. -/
lemma hasFactorization_over (L R : MorphismProperty C) (X : C) [HasFactorization L R] :
    HasFactorization (L.over (X := X)) (R.over (X := X)) where
  nonempty_mapFactorizationData f :=
    ⟨(MorphismProperty.factorizationData L R f.left).over (f := f)⟩

/-- Factorization of underlying morphisms gives factorization in an under category. -/
lemma hasFactorization_under (L R : MorphismProperty C) (X : C) [HasFactorization L R] :
    HasFactorization (L.under (X := X)) (R.under (X := X)) where
  nonempty_mapFactorizationData f :=
    ⟨(MorphismProperty.factorizationData L R f.right).under (f := f)⟩

/-- Weak factorization systems restrict to over categories by forgetting structure maps. -/
lemma isWeakFactorizationSystem_over (h : IsWeakFactorizationSystem L R) (X : C) :
    IsWeakFactorizationSystem (L.over (X := X)) (R.over (X := X)) := by
  let _ : IsWeakFactorizationSystem L R := h
  let _ : HasFactorization (L.over (X := X)) (R.over (X := X)) :=
    hasFactorization_over L R X
  let _ : (L.over (X := X)).IsStableUnderRetracts := by
    rw [L.over_eq_inverseImage X]
    let _ : L.IsStableUnderRetracts := by
      rw [← h.llp]
      infer_instance
    infer_instance
  let _ : (R.over (X := X)).IsStableUnderRetracts := by
    rw [R.over_eq_inverseImage X]
    let _ : R.IsStableUnderRetracts := by
      rw [← h.rlp]
      infer_instance
    infer_instance
  apply IsWeakFactorizationSystem.mk'
  intro A B Y Z i p hi hp
  let _ : HasLiftingProperty i.left p.left :=
    hasLiftingProperty_of_wfs i.left p.left hi hp
  exact HasLiftingProperty.over i p

/-- Weak factorization systems restrict to under categories by forgetting structure maps. -/
lemma isWeakFactorizationSystem_under (h : IsWeakFactorizationSystem L R) (X : C) :
    IsWeakFactorizationSystem (L.under (X := X)) (R.under (X := X)) := by
  let _ : IsWeakFactorizationSystem L R := h
  let _ : HasFactorization (L.under (X := X)) (R.under (X := X)) :=
    hasFactorization_under L R X
  let _ : (L.under (X := X)).IsStableUnderRetracts := by
    rw [L.under_eq_inverseImage X]
    let _ : L.IsStableUnderRetracts := by
      rw [← h.llp]
      infer_instance
    infer_instance
  let _ : (R.under (X := X)).IsStableUnderRetracts := by
    rw [R.under_eq_inverseImage X]
    let _ : R.IsStableUnderRetracts := by
      rw [← h.rlp]
      infer_instance
    infer_instance
  apply IsWeakFactorizationSystem.mk'
  intro A B Y Z i p hi hp
  let _ : HasLiftingProperty i.right p.right :=
    hasLiftingProperty_of_wfs i.right p.right hi hp
  exact HasLiftingProperty.under i p

/-- An over category of a locally presentable category is locally presentable. -/
lemma isLocallyPresentable_over [IsLocallyPresentable.{w} C] (X : C) :
    IsLocallyPresentable.{w} (CategoryTheory.Over X) := by
  obtain ⟨κ, hκ, hC⟩ := IsAccessibleCategory.exists_cardinal.{w} (CategoryTheory.Over X)
  let _ : IsCardinalAccessibleCategory (CategoryTheory.Over X) κ := hC
  exact ⟨κ, hκ, { }⟩

/-- An under category of a locally presentable category is locally presentable. -/
lemma isLocallyPresentable_under [IsLocallyPresentable.{w} C] (X : C) :
    IsLocallyPresentable.{w} (CategoryTheory.Under X) := by
  obtain ⟨κ, hκ, hC⟩ := IsAccessibleCategory.exists_cardinal.{w} (CategoryTheory.Under X)
  let _ : IsCardinalAccessibleCategory (CategoryTheory.Under X) κ := hC
  exact ⟨κ, hκ, { }⟩

/-- Accessible weak factorization systems are stable under passage to over categories. -/
theorem isAccessibleWFS_over (h : IsAccessibleWFS.{w} L R) (X : C) :
    IsAccessibleWFS.{w} (L.over (X := X)) (R.over (X := X)) := by
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  let F := h.functorialFactorizationData
  let _ : F.Z.IsAccessible.{w} := h.functorialFactorizationData_Z_isAccessible
  exact IsAccessibleWFS.of (isLocallyPresentable_over X)
    (isWeakFactorizationSystem_over h.isWeakFactorizationSystem X)
    (F.overFactorizationData X) (F.overFactorizationData_Z_isAccessible X)

/-- Accessible weak factorization systems are stable under passage to under categories. -/
theorem isAccessibleWFS_under (h : IsAccessibleWFS.{w} L R) (X : C) :
    IsAccessibleWFS.{w} (L.under (X := X)) (R.under (X := X)) := by
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  let F := h.functorialFactorizationData
  let _ : F.Z.IsAccessible.{w} := h.functorialFactorizationData_Z_isAccessible
  exact IsAccessibleWFS.of (isLocallyPresentable_under X)
    (isWeakFactorizationSystem_under h.isWeakFactorizationSystem X)
    (F.underFactorizationData X) (F.underFactorizationData_Z_isAccessible X)

/-- The isomorphism/all-morphism WFS on types restricts to an accessible WFS over `PUnit`. -/
theorem isAccessibleWFS_over_type_punit :
    IsAccessibleWFS.{w}
      ((isomorphisms (Type w)).over (X := (PUnit : Type w)))
      ((⊤ : MorphismProperty (Type w)).over (X := (PUnit : Type w))) :=
  isAccessibleWFS_over (isAccessibleWFS_isomorphisms_top (C := Type w)) PUnit

/-- The isomorphism/all-morphism WFS on types restricts to an accessible WFS under `PEmpty`. -/
theorem isAccessibleWFS_under_type_pempty :
    IsAccessibleWFS.{w}
      ((isomorphisms (Type w)).under (X := (PEmpty : Type w)))
      ((⊤ : MorphismProperty (Type w)).under (X := (PEmpty : Type w))) :=
  isAccessibleWFS_under (isAccessibleWFS_isomorphisms_top (C := Type w)) PEmpty

namespace AccessibleWFSSliceChecks

open FunctorialFactorizationData

/-- The `Bool ⟶ PUnit` map as a morphism in `Over PUnit`. -/
@[expose]
def boolUnitOverMorph :
    CategoryTheory.Over.mk AccessibleWFSChecks.boolUnitArrow.hom ⟶
      CategoryTheory.Over.mk (𝟙 (PUnit : Type 0)) :=
  CategoryTheory.Over.homMk AccessibleWFSChecks.boolUnitArrow.hom (by
    exact Category.comp_id _)

/-- Its over factorization by the identity-left construction. -/
@[expose]
def boolUnitOverFactorization :=
  (overFactorizationData (isomorphismsTopFactorizationData (C := Type 0))
    (PUnit : Type 0)).factorizationData boolUnitOverMorph

/-- The `Bool ⟶ PUnit` map as a morphism in `Under PEmpty`. -/
@[expose]
def boolUnitUnderMorph :
    CategoryTheory.Under.mk (↾PEmpty.elim : (PEmpty : Type 0) ⟶ Bool) ⟶
      CategoryTheory.Under.mk (↾PEmpty.elim : (PEmpty : Type 0) ⟶ (PUnit : Type 0)) :=
  CategoryTheory.Under.homMk AccessibleWFSChecks.boolUnitArrow.hom (by
    ext x
    exact PEmpty.elim x)

/-- Its under factorization by the identity-left construction. -/
@[expose]
def boolUnitUnderFactorization :=
  (underFactorizationData (isomorphismsTopFactorizationData (C := Type 0))
    (PEmpty : Type 0)).factorizationData boolUnitUnderMorph

@[simp]
lemma boolUnitOverFactorization_Z_left : boolUnitOverFactorization.Z.left = Bool := rfl

@[simp]
lemma boolUnitOverFactorization_i_left : boolUnitOverFactorization.i.left = 𝟙 Bool := rfl

@[simp]
lemma boolUnitOverFactorization_p_left :
    boolUnitOverFactorization.p.left = AccessibleWFSChecks.boolUnitArrow.hom := rfl

/-- The functorial and map-level over constructions agree on this concrete morphism. -/
lemma boolUnitOverFactorization_eq_map_over :
    boolUnitOverFactorization =
      ((isomorphismsTopFactorizationData (C := Type 0)).factorizationData
        boolUnitOverMorph.left).over (f := boolUnitOverMorph) := rfl

/-- The concrete over factorization composes to the original morphism. -/
lemma boolUnitOverFactorization_fac :
    boolUnitOverFactorization.i ≫ boolUnitOverFactorization.p = boolUnitOverMorph :=
  boolUnitOverFactorization.fac

@[simp]
lemma boolUnitUnderFactorization_Z_right : boolUnitUnderFactorization.Z.right = Bool := rfl

@[simp]
lemma boolUnitUnderFactorization_i_right : boolUnitUnderFactorization.i.right = 𝟙 Bool := rfl

@[simp]
lemma boolUnitUnderFactorization_p_right :
    boolUnitUnderFactorization.p.right = AccessibleWFSChecks.boolUnitArrow.hom := rfl

/-- The functorial and map-level under constructions agree on this concrete morphism. -/
lemma boolUnitUnderFactorization_eq_map_under :
    boolUnitUnderFactorization =
      ((isomorphismsTopFactorizationData (C := Type 0)).factorizationData
        boolUnitUnderMorph.right).under (f := boolUnitUnderMorph) := rfl

/-- The concrete under factorization composes to the original morphism. -/
lemma boolUnitUnderFactorization_fac :
    boolUnitUnderFactorization.i ≫ boolUnitUnderFactorization.p = boolUnitUnderMorph :=
  boolUnitUnderFactorization.fac

end AccessibleWFSSliceChecks

end CategoryTheory.MorphismProperty
