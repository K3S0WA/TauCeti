/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicUnderlying
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Backward coalgebra reconstruction for Bourke--Garner Proposition 4

This file develops the dual, coalgebra side of the backward reconstruction step. A comonad on
the first-factor endofunctor of a functorial factorization determines the pointed second factor.
An associative, unital vertical composition law on its exact-arrow coalgebras, compatible with
coalgebra cells, is used to construct the missing second-factor multiplication.

No algebraic weak factorization system is assumed. In particular, `multiplicationHom` is
constructed by the universal property of a cofree coalgebra, not from an assumed monad structure
on the second factor.
-/

public section

namespace CategoryTheory.MorphismProperty

open CategoryTheory
open FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C]

namespace FunctorialFactorizationData

variable {ℒ ℛ : MorphismProperty C}

/-- A comonad extending the canonical copointed first-factor endofunctor of a functorial
factorization. This is the raw-unchanged-field presentation of a comonad over the source
functor. -/
structure FactorizationComonad (F : FunctorialFactorizationData ℒ ℛ) where
  /-- The comultiplication of the first-factor comonad. -/
  δ : F.lFun ⟶ F.lFun ⋙ F.lFun
  /-- The left counit law. -/
  left_counit (f : Arrow C) : δ.app f ≫ F.copoint.app (F.lFun.obj f) = 𝟙 _
  /-- The right counit law. -/
  right_counit (f : Arrow C) : δ.app f ≫ F.lFun.map (F.copoint.app f) = 𝟙 _
  /-- Coassociativity of the first-factor comultiplication. -/
  coassoc (f : Arrow C) :
    δ.app f ≫ F.lFun.map (δ.app f) = δ.app f ≫ δ.app (F.lFun.obj f)

namespace FactorizationComonad

variable {F : FunctorialFactorizationData ℒ ℛ}

/-- Package the raw first-factor laws as an Eilenberg--Moore comonad. -/
@[expose] def toComonad (K : FactorizationComonad F) : Comonad (Arrow C) where
  toFunctor := F.lFun
  ε := F.copoint
  δ := K.δ
  coassoc := K.coassoc
  left_counit := K.left_counit
  right_counit := K.right_counit

@[simp] lemma toComonad_toFunctor (K : FactorizationComonad F) :
    K.toComonad.toFunctor = F.lFun := rfl

@[simp] lemma toComonad_ε (K : FactorizationComonad F) : K.toComonad.ε = F.copoint := rfl

@[simp] lemma toComonad_δ (K : FactorizationComonad F) : K.toComonad.δ = K.δ := rfl

/-- A full coalgebra on one precisely specified ordinary arrow. -/
structure CoalgebraOn (K : FactorizationComonad F) {X Y : C} (f : X ⟶ Y) where
  /-- The coalgebra structure square. -/
  str : Arrow.mk f ⟶ K.toComonad.obj (Arrow.mk f)
  /-- The counit equation. -/
  counit : str ≫ K.toComonad.ε.app (Arrow.mk f) = 𝟙 _
  /-- The coassociativity equation. -/
  coassoc : str ≫ K.toComonad.δ.app (Arrow.mk f) = str ≫ K.toComonad.map str

namespace CoalgebraOn

variable {K : FactorizationComonad F}

/-- Regard an exact-arrow coalgebra as an Eilenberg--Moore coalgebra. -/
@[expose] def toCoalgebra {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f) :
    K.toComonad.Coalgebra where
  A := Arrow.mk f
  a := a.str
  counit := a.counit
  coassoc := a.coassoc

@[simp] lemma toCoalgebra_A {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f) :
    a.toCoalgebra.A = Arrow.mk f := rfl

@[simp] lemma toCoalgebra_a {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f) :
    a.toCoalgebra.a = a.str := rfl

/-- The source component of an exact-arrow coalgebra structure is the identity. -/
lemma str_left {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f) : a.str.left = 𝟙 X := by
  have h := congrArg Arrow.Hom.left a.counit
  change a.str.left ≫ 𝟙 X = 𝟙 X at h
  exact (Category.comp_id a.str.left).symm.trans h

/-- Forget higher coassociativity, retaining the exact copointed coalgebra. -/
@[expose] def toCopointedCoalgebra {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f) :
    CopointedEndofunctor.Coalgebra F.lFun F.copoint where
  obj := Arrow.mk f
  str := a.str
  counit := a.counit

/-- The canonical cofree coalgebra on the first factor of an arrow. -/
@[expose] def cofree (K : FactorizationComonad F) (f : Arrow C) :
    CoalgebraOn K (F.i.app f) where
  str := (K.toComonad.cofree.obj f).a
  counit := (K.toComonad.cofree.obj f).counit
  coassoc := (K.toComonad.cofree.obj f).coassoc

@[simp] lemma toCoalgebra_cofree (K : FactorizationComonad F) (f : Arrow C) :
    (cofree K f).toCoalgebra = K.toComonad.cofree.obj f := rfl

end CoalgebraOn

/-- A compatible commutative square between exact-arrow coalgebras. -/
structure Cell {K : FactorizationComonad F}
    {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (a : CoalgebraOn K f) (b : CoalgebraOn K f') (φ : Arrow.mk f ⟶ Arrow.mk f') where
  /-- Compatibility with the coalgebra structures. -/
  h : a.str ≫ K.toComonad.map φ = φ ≫ b.str

namespace Cell

variable {K : FactorizationComonad F}

/-- Forget exact endpoint indexing, retaining the Eilenberg--Moore coalgebra morphism. -/
@[expose] def toHom {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {a : CoalgebraOn K f} {b : CoalgebraOn K f'}
    {φ : Arrow.mk f ⟶ Arrow.mk f'} (α : Cell a b φ) : a.toCoalgebra ⟶ b.toCoalgebra where
  f := φ
  h := α.h

/-- The horizontal boundary morphism is recovered by `toHom`. -/
@[simp] lemma toHom_f {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {a : CoalgebraOn K f} {b : CoalgebraOn K f'}
    {φ : Arrow.mk f ⟶ Arrow.mk f'} (α : Cell a b φ) : α.toHom.f = φ := rfl

/-- The image of an ordinary commutative square under the cofree functor, as a cell between the
two exact first-factor coalgebras. -/
theorem cofreeMap (K : FactorizationComonad F) {f g : Arrow C} (φ : f ⟶ g) :
    Cell (CoalgebraOn.cofree K f) (CoalgebraOn.cofree K g) (F.lFun.map φ) where
  h := (K.toComonad.cofree.map φ).h

/-- The horizontal identity cell on an exact-arrow coalgebra. -/
theorem identity {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f) :
    Cell a a (Arrow.homMk (𝟙 X) (𝟙 Y) (by simp)) where
  h := by
    have e : (Arrow.homMk (𝟙 X) (𝟙 Y) (by simp) : Arrow.mk f ⟶ Arrow.mk f) =
        𝟙 (Arrow.mk f) := by
      apply Arrow.hom_ext <;> simp
    rw [e, K.toComonad.map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The ordinary square underlying vertical pasting of two compatible coalgebra cells. -/
@[expose] def verticalCompositeSquare {X Y Z X' Y' Z' : C} {p : X ⟶ X'} {q : Y ⟶ Y'}
    {r : Z ⟶ Z'} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {wα : f ≫ q = p ≫ f'} {wβ : g ≫ r = q ≫ g'} :
    Arrow.mk (f ≫ g) ⟶ Arrow.mk (f' ≫ g') := by
  refine Arrow.homMk p r ?_
  symm
  dsimp
  rw [Category.assoc, wβ, ← Category.assoc, wα, Category.assoc]

/-- With all boundaries fixed, a coalgebra cell contains only propositions. -/
instance {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {a : CoalgebraOn K f} {b : CoalgebraOn K f'}
    {φ : Arrow.mk f ⟶ Arrow.mk f'} : Subsingleton (Cell a b φ) where
  allEq α β := by cases α; cases β; rfl

end Cell

/-- An exact-arrow coalgebra, bundled with its underlying ordinary arrow. -/
structure VerticalArrow (K : FactorizationComonad F) (X Y : C) where
  /-- The underlying ordinary arrow. -/
  hom : X ⟶ Y
  /-- A full coalgebra on exactly this arrow. -/
  coalgebra : CoalgebraOn K hom

namespace VerticalArrow

variable {K : FactorizationComonad F}

/-- The exact-arrow Eilenberg--Moore object represented by a bundled vertical arrow. -/
abbrev toCoalgebra {X Y : C} (a : VerticalArrow K X Y) := a.coalgebra.toCoalgebra

/-- Move a coalgebra morphism across an equality of bundled source vertical arrows. -/
@[expose] def transportHomSource {X Y : C} {a b : VerticalArrow K X Y} (e : a = b)
    {c : K.toComonad.Coalgebra} (H : b.toCoalgebra ⟶ c) : a.toCoalgebra ⟶ c :=
  eqToHom (congrArg toCoalgebra e) ≫ H

@[simp] lemma transportHomSource_left {X Y : C} {a b : VerticalArrow K X Y} (e : a = b)
    {c : K.toComonad.Coalgebra} (H : b.toCoalgebra ⟶ c) :
    (transportHomSource e H).f.left = H.f.left := by
  cases e
  simp [transportHomSource]

@[simp] lemma transportHomSource_right {X Y : C} {a b : VerticalArrow K X Y} (e : a = b)
    {c : K.toComonad.Coalgebra} (H : b.toCoalgebra ⟶ c) :
    (transportHomSource e H).f.right = H.f.right := by
  cases e
  simp [transportHomSource]

end VerticalArrow

/-- The actual vertical composition law on exact-arrow coalgebras. Its pasting field is the
compatibility of binary composition with coalgebra maps; `source` and `identityMap` record the
source-connected distinguished cells and the cells between vertical identities. -/
structure VerticalComposition (K : FactorizationComonad F) where
  /-- The coalgebra on each identity arrow. -/
  id (X : C) : CoalgebraOn K (𝟙 X)
  /-- Binary vertical composition. -/
  comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    CoalgebraOn K f → CoalgebraOn K g → CoalgebraOn K (f ≫ g)
  /-- Left unitality of vertical composition. -/
  id_comp {X Y : C} (a : VerticalArrow K X Y) :
    (⟨𝟙 X ≫ a.hom, comp (id X) a.coalgebra⟩ : VerticalArrow K X Y) = a
  /-- Right unitality of vertical composition. -/
  comp_id {X Y : C} (a : VerticalArrow K X Y) :
    (⟨a.hom ≫ 𝟙 Y, comp a.coalgebra (id Y)⟩ : VerticalArrow K X Y) = a
  /-- Associativity of vertical composition. -/
  assoc {X Y Z W : C} (a : VerticalArrow K X Y) (b : VerticalArrow K Y Z)
    (c : VerticalArrow K Z W) :
    (⟨(a.hom ≫ b.hom) ≫ c.hom, comp (comp a.coalgebra b.coalgebra) c.coalgebra⟩ :
      VerticalArrow K X W) =
    ⟨a.hom ≫ b.hom ≫ c.hom, comp a.coalgebra (comp b.coalgebra c.coalgebra)⟩
  /-- Vertical pasting of compatible coalgebra cells. -/
  vComp {X Y Z X' Y' Z' : C} {p : X ⟶ X'} {q : Y ⟶ Y'} {r : Z ⟶ Z'}
      {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
      {a : CoalgebraOn K f} {b : CoalgebraOn K g}
      {a' : CoalgebraOn K f'} {b' : CoalgebraOn K g'}
      {wα : f ≫ q = p ≫ f'} {wβ : g ≫ r = q ≫ g'}
      (_ : Cell a a' (Arrow.homMk p q wα.symm))
      (_ : Cell b b' (Arrow.homMk q r wβ.symm)) :
      Cell (comp a b) (comp a' b')
        (Cell.verticalCompositeSquare (wα := wα) (wβ := wβ))
  /-- Every coalgebra has its distinguished source cell. -/
  source {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f) :
    Cell (id X) a (Arrow.homMk (𝟙 X) f (by simp))
  /-- Every ordinary arrow gives a cell between the identity coalgebras. -/
  identityMap {X Y : C} (f : X ⟶ Y) :
    Cell (id X) (id Y) (Arrow.homMk f f (by simp))

namespace VerticalComposition

variable {F : FunctorialFactorizationData ℒ ℛ} {K : FactorizationComonad F}
  (V : VerticalComposition K)

/-- The vertical identity, bundled with its ordinary identity arrow. -/
abbrev idArrow (X : C) : VerticalArrow K X X := ⟨𝟙 X, V.id X⟩

/-- Binary vertical composition, bundled with the composite ordinary arrow. -/
abbrev compArrow {X Y Z : C} (a : VerticalArrow K X Y) (b : VerticalArrow K Y Z) :
    VerticalArrow K X Z := ⟨a.hom ≫ b.hom, V.comp a.coalgebra b.coalgebra⟩

/-- The cofree coalgebra on the second factor of `f`. -/
abbrev secondCofree (f : Arrow C) := CoalgebraOn.cofree K (F.rFun.obj f)

/-- The two-step cofree composite underlying the Proposition 4 construction. -/
@[expose] def composite (f : Arrow C) :
    CoalgebraOn K (F.i.app f ≫ F.i.app (F.rFun.obj f)) :=
  V.comp (CoalgebraOn.cofree K f) (secondCofree f)

/-- The square from the two-step cofree composite to the original arrow. Its components are
`1` and the second factor of `R f`. -/
@[expose] def compositeToOriginal (f : Arrow C) :
    Arrow.mk (F.i.app f ≫ F.i.app (F.rFun.obj f)) ⟶ f := by
  refine Arrow.homMk (𝟙 f.left) (F.p.app (F.rFun.obj f)) ?_
  dsimp
  have hf : F.i.app f ≫ F.p.app f = f.hom := by
    simpa only [NatTrans.comp_app, Arrow.leftToRight_app] using NatTrans.congr_app F.fac f
  have hRf : F.i.app (F.rFun.obj f) ≫ F.p.app (F.rFun.obj f) = F.p.app f := by
    simpa only [NatTrans.comp_app, Arrow.leftToRight_app, rFun_obj_hom] using
      NatTrans.congr_app F.fac (F.rFun.obj f)
  simp only [Category.id_comp]
  symm
  let iRf : F.Z.obj f ⟶ F.Z.obj (F.rFun.obj f) := F.i.app (F.rFun.obj f)
  let pRf : F.Z.obj (F.rFun.obj f) ⟶ f.right := F.p.app (F.rFun.obj f)
  have hRf' : iRf ≫ pRf = F.p.app f := hRf
  change (F.i.app f ≫ iRf) ≫ pRf = f.hom
  calc
    (F.i.app f ≫ iRf) ≫ pRf = F.i.app f ≫ iRf ≫ pRf := Category.assoc _ _ _
    _ = F.i.app f ≫ F.p.app f := by rw [hRf']
    _ = f.hom := hf

@[simp] lemma compositeToOriginal_left (f : Arrow C) :
    (compositeToOriginal (F := F) f).left = 𝟙 f.left := rfl

@[simp] lemma compositeToOriginal_right (f : Arrow C) :
    (compositeToOriginal (F := F) f).right = F.p.app (F.rFun.obj f) := rfl

/-- The ordinary square induced on two-step cofree composites by a morphism of arrows. -/
@[expose] def compositeMapSquare {f g : Arrow C} (φ : f ⟶ g) :
    Arrow.mk (F.i.app f ≫ F.i.app (F.rFun.obj f)) ⟶
      Arrow.mk (F.i.app g ≫ F.i.app (F.rFun.obj g)) := by
  refine Arrow.homMk φ.left (F.Z.map (F.rFun.map φ)) ?_
  have hφ : φ.left ≫ F.i.app g = F.i.app f ≫ F.Z.map φ := F.i.naturality φ
  have hRφ : F.Z.map φ ≫ F.i.app (F.rFun.obj g) =
      F.i.app (F.rFun.obj f) ≫ F.Z.map (F.rFun.map φ) := F.i.naturality (F.rFun.map φ)
  calc
    φ.left ≫ F.i.app g ≫ F.i.app (F.rFun.obj g) =
        (φ.left ≫ F.i.app g) ≫ F.i.app (F.rFun.obj g) := (Category.assoc _ _ _).symm
    _ = (F.i.app f ≫ F.Z.map φ) ≫ F.i.app (F.rFun.obj g) := by rw [hφ]
    _ = F.i.app f ≫ F.Z.map φ ≫ F.i.app (F.rFun.obj g) := Category.assoc _ _ _
    _ = F.i.app f ≫ F.i.app (F.rFun.obj f) ≫ F.Z.map (F.rFun.map φ) :=
      congrArg (fun k ↦ F.i.app f ≫ k) hRφ
    _ = (F.i.app f ≫ F.i.app (F.rFun.obj f)) ≫ F.Z.map (F.rFun.map φ) :=
      (Category.assoc _ _ _).symm

@[simp] lemma compositeMapSquare_left {f g : Arrow C} (φ : f ⟶ g) :
    (compositeMapSquare (F := F) φ).left = φ.left := rfl

@[simp] lemma compositeMapSquare_right {f g : Arrow C} (φ : f ⟶ g) :
    (compositeMapSquare (F := F) φ).right = F.Z.map (F.rFun.map φ) := rfl

/-- Vertical pasting supplies the induced coalgebra map between two-step cofree composites. -/
theorem compositeMapCell {f g : Arrow C} (φ : f ⟶ g) :
    Cell (composite V f) (composite V g) (compositeMapSquare φ) :=
  V.vComp (wα := (F.i.naturality φ).symm)
    (wβ := (F.i.naturality (F.rFun.map φ)).symm)
    (Cell.cofreeMap K φ) (Cell.cofreeMap K (F.rFun.map φ))

/-- The square from a composite to its original arrow is natural in that arrow. -/
lemma compositeMap_toOriginal {f g : Arrow C} (φ : f ⟶ g) :
    compositeMapSquare (F := F) φ ≫ compositeToOriginal (F := F) g =
      compositeToOriginal (F := F) f ≫ φ := by
  apply Arrow.hom_ext
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact F.p.naturality (F.rFun.map φ)

/-- The cofree-coalgebra transpose defining second-factor multiplication. -/
@[expose] def multiplicationHom (f : Arrow C) :
    (composite V f).toCoalgebra ⟶ K.toComonad.cofree.obj f :=
  K.toComonad.adj.homEquiv (composite V f).toCoalgebra f (compositeToOriginal f)

/-- The defining cofreeness equation of `multiplicationHom`. -/
lemma multiplicationHom_counit (f : Arrow C) :
    (multiplicationHom V f).f ≫ K.toComonad.ε.app f = compositeToOriginal f := by
  have h := (K.toComonad.adj.homEquiv (composite V f).toCoalgebra f).symm_apply_apply
    (compositeToOriginal f)
  rw [Adjunction.homEquiv_counit] at h
  simpa only [multiplicationHom, Comonad.forget_map, Comonad.adj_counit] using h

/-- The source component of the reconstructed multiplication transpose is the identity. -/
@[simp] lemma multiplicationHom_left (f : Arrow C) :
    (multiplicationHom V f).f.left = 𝟙 f.left := by
  have h := congrArg Arrow.Hom.left (multiplicationHom_counit V f)
  change (multiplicationHom V f).f.left ≫ 𝟙 f.left = 𝟙 f.left at h
  exact (Category.comp_id _).symm.trans h

/-- The transpose of the counit is the identity coalgebra morphism. -/
lemma transpose_counit (f : Arrow C) :
    K.toComonad.adj.homEquiv (K.toComonad.cofree.obj f) f (K.toComonad.ε.app f) =
      𝟙 (K.toComonad.cofree.obj f) := by
  have h := (K.toComonad.adj.homEquiv (K.toComonad.cofree.obj f) f).apply_symm_apply
    (𝟙 (K.toComonad.cofree.obj f))
  rw [K.toComonad.adj.homEquiv_symm_id] at h
  simpa only [Comonad.adj_counit] using h

/-- A map from the first cofree coalgebra to the two-step composite becomes the identity after
composing with reconstructed multiplication whenever it preserves the two source squares. -/
lemma comp_multiplicationHom_eq_id (f : Arrow C)
    (j : K.toComonad.cofree.obj f ⟶ (composite V f).toCoalgebra)
    (hj : j.f ≫ compositeToOriginal f = K.toComonad.ε.app f) :
    j ≫ multiplicationHom V f = 𝟙 (K.toComonad.cofree.obj f) := by
  calc
    j ≫ multiplicationHom V f =
        K.toComonad.adj.homEquiv (K.toComonad.cofree.obj f) f
          (K.toComonad.forget.map j ≫ compositeToOriginal f) :=
      (K.toComonad.adj.homEquiv_naturality_left j (compositeToOriginal f)).symm
    _ = K.toComonad.adj.homEquiv (K.toComonad.cofree.obj f) f
        (K.toComonad.ε.app f) :=
      congrArg (K.toComonad.adj.homEquiv (K.toComonad.cofree.obj f) f) hj
    _ = 𝟙 (K.toComonad.cofree.obj f) := transpose_counit f

/-- Maps into a cofree coalgebra are determined by their underlying square followed by the
counit. -/
lemma cofree_hom_ext {a : K.toComonad.Coalgebra} (f : Arrow C)
    {j₁ j₂ : a ⟶ K.toComonad.cofree.obj f}
    (h : j₁.f ≫ K.toComonad.ε.app f = j₂.f ≫ K.toComonad.ε.app f) : j₁ = j₂ := by
  apply (K.toComonad.adj.homEquiv a f).symm.injective
  simpa only [Adjunction.homEquiv_counit, Comonad.forget_map, Comonad.adj_counit] using h

/-- Cofreeness computes the counit square after precomposing with a coalgebra morphism. -/
lemma comp_multiplicationHom_counit {a : K.toComonad.Coalgebra} (f : Arrow C)
    (j : a ⟶ (composite V f).toCoalgebra) :
    (j ≫ multiplicationHom V f).f ≫ K.toComonad.ε.app f = j.f ≫ compositeToOriginal f := by
  simp only [Comonad.Coalgebra.comp_f, Category.assoc, multiplicationHom_counit]

/-- Naturality of the reconstructed multiplication transpose. -/
lemma multiplicationHom_naturality {f g : Arrow C} (φ : f ⟶ g) :
    (compositeMapCell V φ).toHom ≫ multiplicationHom V g =
      multiplicationHom V f ≫ K.toComonad.cofree.map φ := by
  have hq : K.toComonad.forget.map (compositeMapCell V φ).toHom ≫ compositeToOriginal g =
      compositeToOriginal f ≫ φ := compositeMap_toOriginal (F := F) φ
  calc
    (compositeMapCell V φ).toHom ≫ multiplicationHom V g =
        K.toComonad.adj.homEquiv (composite V f).toCoalgebra g
          (K.toComonad.forget.map (compositeMapCell V φ).toHom ≫ compositeToOriginal g) :=
      (K.toComonad.adj.homEquiv_naturality_left (compositeMapCell V φ).toHom
        (compositeToOriginal g)).symm
    _ = K.toComonad.adj.homEquiv (composite V f).toCoalgebra g
        (compositeToOriginal f ≫ φ) :=
      congrArg (K.toComonad.adj.homEquiv (composite V f).toCoalgebra g) hq
    _ = multiplicationHom V f ≫ K.toComonad.cofree.map φ :=
      K.toComonad.adj.homEquiv_naturality_right
        (X := (composite V f).toCoalgebra) (compositeToOriginal f) φ

/-- The middle map of the reconstructed second-factor multiplication. -/
@[expose] def multiplicationRight (f : Arrow C) :
    F.Z.obj (F.rFun.obj f) ⟶ F.Z.obj f :=
  (multiplicationHom V f).f.right

/-- The candidate multiplication square `RR f ⟶ R f`, constructed solely from the first-factor
comonad and its actual vertical coalgebra composition. -/
@[expose] def multiplicationSquare (f : Arrow C) :
    F.rFun.obj (F.rFun.obj f) ⟶ F.rFun.obj f := by
  refine Arrow.homMk (multiplicationRight V f) (𝟙 f.right) ?_
  have h := congrArg Arrow.Hom.right (multiplicationHom_counit V f)
  change multiplicationRight V f ≫ F.p.app f = F.p.app (F.rFun.obj f) at h
  exact h.trans (Category.comp_id _).symm

@[simp] lemma multiplicationSquare_left (f : Arrow C) :
    (multiplicationSquare V f).left = multiplicationRight V f := rfl

@[simp] lemma multiplicationSquare_right (f : Arrow C) :
    (multiplicationSquare V f).right = 𝟙 f.right := rfl

/-- The multiplication square splits the iterated second factor. -/
lemma multiplicationSquare_fac (f : Arrow C) :
    multiplicationRight V f ≫ F.p.app f = F.p.app (F.rFun.obj f) := by
  have h := congrArg Arrow.Hom.right (multiplicationHom_counit V f)
  change multiplicationRight V f ≫ F.p.app f = F.p.app (F.rFun.obj f) at h
  exact h

/-- The natural second-factor multiplication reconstructed from vertical coalgebra composition. -/
@[expose] def multiplication : F.rFun ⋙ F.rFun ⟶ F.rFun where
  app f := multiplicationSquare V f
  naturality {f g} φ := by
    apply Arrow.hom_ext
    · change F.Z.map (F.rFun.map φ) ≫ multiplicationRight V g =
        multiplicationRight V f ≫ F.Z.map φ
      exact congrArg Arrow.Hom.right
        (congrArg Comonad.Coalgebra.Hom.f (multiplicationHom_naturality V φ))
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

@[simp] lemma multiplication_app (f : Arrow C) :
    V.multiplication.app f = multiplicationSquare V f := rfl

/-- The canonical cofree coalgebra as a bundled vertical arrow. -/
abbrev firstCofreeVertical (K : FactorizationComonad F) (f : Arrow C) :
    VerticalArrow K f.left (F.Z.obj f) :=
  ⟨F.i.app f, CoalgebraOn.cofree K f⟩

/-- The bundled composite of a first cofree coalgebra with the vertical identity. -/
abbrev rightIdentityVertical (f : Arrow C) : VerticalArrow K f.left (F.Z.obj f) :=
  V.compArrow (firstCofreeVertical K f) (V.idArrow (F.Z.obj f))

/-- The composite of a first cofree coalgebra with the vertical identity. -/
abbrev rightIdentityComposite (f : Arrow C) :
    CoalgebraOn K (F.i.app f ≫ 𝟙 (F.Z.obj f)) :=
  (rightIdentityVertical V f).coalgebra

/-- The cell from the right-identity composite to the two-step cofree composite. -/
theorem rightIdentityCompositeCell (f : Arrow C) :
    Cell (rightIdentityComposite V f) (composite V f)
      (Arrow.homMk (𝟙 f.left) (F.i.app (F.rFun.obj f)) (by simp)) :=
  V.vComp (wα := by simp) (wβ := by simp)
    (Cell.identity (CoalgebraOn.cofree K f)) (V.source (secondCofree f))

/-- Transport the right-identity cell along the actual right unit law of vertical composition. -/
@[expose] def firstInclusionHom (f : Arrow C) :
    K.toComonad.cofree.obj f ⟶ (composite V f).toCoalgebra :=
  VerticalArrow.transportHomSource (V.comp_id (firstCofreeVertical K f)).symm
    (rightIdentityCompositeCell V f).toHom

@[simp] lemma firstInclusionHom_left (f : Arrow C) :
    (firstInclusionHom V f).f.left = 𝟙 f.left := by
  simp [firstInclusionHom]; rfl

@[simp] lemma firstInclusionHom_right (f : Arrow C) :
    (firstInclusionHom V f).f.right = F.i.app (F.rFun.obj f) := by
  simp [firstInclusionHom]; rfl

/-- The first inclusion commutes with the source squares. -/
lemma firstInclusionHom_counit (f : Arrow C) :
    (firstInclusionHom V f).f ≫ compositeToOriginal f = K.toComonad.ε.app f := by
  apply Arrow.hom_ext
  · change (firstInclusionHom V f).f.left ≫ (compositeToOriginal f).left =
      (K.toComonad.ε.app f).left
    rw [firstInclusionHom_left, compositeToOriginal_left]
    exact Category.id_comp _
  · change (firstInclusionHom V f).f.right ≫ (compositeToOriginal f).right =
      (K.toComonad.ε.app f).right
    rw [firstInclusionHom_right, compositeToOriginal_right, toComonad_ε, copoint_app_right]
    have h : (F.i.app (F.rFun.obj f) ≫ F.p.app (F.rFun.obj f) : F.Z.obj f ⟶ f.right) =
        F.p.app f := by
      have h' := NatTrans.congr_app F.fac (F.rFun.obj f)
      simp only [NatTrans.comp_app, Arrow.leftToRight_app] at h'
      simp only [Arrow.leftFunc, Arrow.rightFunc, rFun_obj_left, rFun_obj_right,
        rFun_obj_hom] at h'
      exact h'
    exact h

/-- The first inclusion is a section of reconstructed multiplication. -/
lemma firstInclusionHom_multiplication (f : Arrow C) :
    firstInclusionHom V f ≫ multiplicationHom V f = 𝟙 _ :=
  comp_multiplicationHom_eq_id V f (firstInclusionHom V f) (firstInclusionHom_counit V f)

/-- The left unit law of the reconstructed second-factor multiplication. -/
lemma left_unit (f : Arrow C) :
    F.point.app (F.rFun.obj f) ≫ multiplicationSquare V f = 𝟙 _ := by
  have h := congrArg Comonad.Coalgebra.Hom.f (firstInclusionHom_multiplication V f)
  have hr := congrArg Arrow.Hom.right h
  simp only [Comonad.Coalgebra.comp_f, Comonad.Coalgebra.id_f, Arrow.comp_right,
    Arrow.id_right, firstInclusionHom_right] at hr
  apply Arrow.hom_ext
  · exact hr
  · change (𝟙 f.right) ≫ (𝟙 f.right) = 𝟙 f.right
    exact Category.id_comp _

/-- The bundled composite of the vertical identity with a first cofree coalgebra. -/
abbrev leftIdentityVertical (f : Arrow C) : VerticalArrow K f.left (F.Z.obj f) :=
  V.compArrow (V.idArrow f.left) (firstCofreeVertical K f)

/-- The composite of the vertical identity with a first cofree coalgebra. -/
abbrev leftIdentityComposite (f : Arrow C) :
    CoalgebraOn K (𝟙 f.left ≫ F.i.app f) :=
  (leftIdentityVertical V f).coalgebra

/-- The cell from the left-identity composite to the two-step cofree composite. -/
theorem leftIdentityCompositeCell (f : Arrow C) :
    Cell (leftIdentityComposite V f) (composite V f)
      (Arrow.homMk (𝟙 f.left) (F.Z.map (F.point.app f)) (by
        have h := F.i.naturality (F.point.app f)
        change F.i.app f ≫ F.i.app (F.rFun.obj f) =
          F.i.app f ≫ F.Z.map (F.point.app f) at h
        simp only [Arrow.mk_hom]
        exact (Category.id_comp _).trans (h.trans
          (congrArg (fun k ↦ k ≫ F.Z.map (F.point.app f)) (Category.id_comp _).symm)))) :=
  V.vComp (wα := by simp) (wβ := (F.i.naturality (F.point.app f)).symm)
    (V.source (CoalgebraOn.cofree K f)) (Cell.cofreeMap K (F.point.app f))

/-- Transport the left-identity cell along the actual left unit law of vertical composition. -/
@[expose] def secondInclusionHom (f : Arrow C) :
    K.toComonad.cofree.obj f ⟶ (composite V f).toCoalgebra :=
  VerticalArrow.transportHomSource (V.id_comp (firstCofreeVertical K f)).symm
    (leftIdentityCompositeCell V f).toHom

@[simp] lemma secondInclusionHom_left (f : Arrow C) :
    (secondInclusionHom V f).f.left = 𝟙 f.left := by
  simp [secondInclusionHom]

@[simp] lemma secondInclusionHom_right (f : Arrow C) :
    (secondInclusionHom V f).f.right = F.Z.map (F.point.app f) := by
  simp [secondInclusionHom]

/-- The second inclusion commutes with the source squares. -/
lemma secondInclusionHom_counit (f : Arrow C) :
    (secondInclusionHom V f).f ≫ compositeToOriginal f = K.toComonad.ε.app f := by
  apply Arrow.hom_ext
  · change (secondInclusionHom V f).f.left ≫ (compositeToOriginal f).left =
      (K.toComonad.ε.app f).left
    rw [secondInclusionHom_left, compositeToOriginal_left]
    exact Category.id_comp _
  · change (secondInclusionHom V f).f.right ≫ (compositeToOriginal f).right =
      (K.toComonad.ε.app f).right
    rw [secondInclusionHom_right, compositeToOriginal_right, toComonad_ε, copoint_app_right]
    have h := F.p.naturality (F.point.app f)
    change F.Z.map (F.point.app f) ≫ F.p.app (F.rFun.obj f) = F.p.app f ≫ 𝟙 f.right at h
    exact h.trans (Category.comp_id _)

/-- The second inclusion is a section of reconstructed multiplication. -/
lemma secondInclusionHom_multiplication (f : Arrow C) :
    secondInclusionHom V f ≫ multiplicationHom V f = 𝟙 _ :=
  comp_multiplicationHom_eq_id V f (secondInclusionHom V f) (secondInclusionHom_counit V f)

/-- The right unit law of the reconstructed second-factor multiplication. -/
lemma right_unit (f : Arrow C) :
    F.rFun.map (F.point.app f) ≫ multiplicationSquare V f = 𝟙 _ := by
  have h := congrArg Comonad.Coalgebra.Hom.f (secondInclusionHom_multiplication V f)
  have hr := congrArg Arrow.Hom.right h
  simp only [Comonad.Coalgebra.comp_f, Comonad.Coalgebra.id_f, Arrow.comp_right,
    Arrow.id_right, secondInclusionHom_right] at hr
  apply Arrow.hom_ext
  · exact hr
  · change (𝟙 f.right) ≫ (𝟙 f.right) = 𝟙 f.right
    exact Category.id_comp _

end VerticalComposition
end FactorizationComonad
end FunctorialFactorizationData
end CategoryTheory.MorphismProperty



namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad
namespace VerticalComposition

open CategoryTheory
open FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {ℒ ℛ : MorphismProperty C}
  {F : FunctorialFactorizationData ℒ ℛ} {K : FactorizationComonad F}
  (V : VerticalComposition K)

/-- The underlying square of reconstructed multiplication, with its identity source component
made explicit. -/
@[expose] def multiplicationSquareHom (f : Arrow C) :
    Arrow.mk (F.i.app f ≫ F.i.app (F.rFun.obj f)) ⟶ Arrow.mk (F.i.app f) := by
  refine Arrow.homMk (𝟙 f.left) (multiplicationRight V f) ?_
  have h := (multiplicationHom V f).f.w
  rw [multiplicationHom_left] at h
  exact h

@[simp] lemma multiplicationSquareHom_left (f : Arrow C) :
    (multiplicationSquareHom V f).left = 𝟙 f.left := rfl

@[simp] lemma multiplicationSquareHom_right (f : Arrow C) :
    (multiplicationSquareHom V f).right = multiplicationRight V f := rfl

lemma multiplicationHom_eq_squareHom (f : Arrow C) :
    (multiplicationHom V f).f = multiplicationSquareHom V f := by
  apply Arrow.hom_ext
  · exact multiplicationHom_left V f
  · rfl

/-- The reconstructed multiplication square regarded as a coalgebra cell. -/
theorem multiplicationCell (f : Arrow C) :
    Cell (composite V f) (CoalgebraOn.cofree K f) (multiplicationSquareHom V f) where
  h := by
    rw [← multiplicationHom_eq_squareHom]
    exact (multiplicationHom V f).h

/-- The left-associated three-step vertical composite. -/
abbrev tripleLeftVertical (f : Arrow C) :
    VerticalArrow K f.left (F.Z.obj (F.rFun.obj (F.rFun.obj f))) :=
  V.compArrow (V.compArrow (firstCofreeVertical K f) (firstCofreeVertical K (F.rFun.obj f)))
    (firstCofreeVertical K (F.rFun.obj (F.rFun.obj f)))

/-- The right-associated three-step vertical composite. -/
abbrev tripleRightVertical (f : Arrow C) :
    VerticalArrow K f.left (F.Z.obj (F.rFun.obj (F.rFun.obj f))) :=
  V.compArrow (firstCofreeVertical K f)
    (V.compArrow (firstCofreeVertical K (F.rFun.obj f))
      (firstCofreeVertical K (F.rFun.obj (F.rFun.obj f))))

/-- The ordinary square underlying the left associativity path. -/
@[expose] def leftStepSquare (f : Arrow C) :
    Arrow.mk ((F.i.app f ≫ F.i.app (F.rFun.obj f)) ≫
        F.i.app (F.rFun.obj (F.rFun.obj f))) ⟶
      Arrow.mk (F.i.app f ≫ F.i.app (F.rFun.obj f)) :=
  Cell.verticalCompositeSquare (p := 𝟙 f.left) (q := multiplicationRight V f)
    (r := F.Z.map (multiplicationSquare V f))
    (wα := (multiplicationSquareHom V f).w.symm)
    (wβ := (F.lFun.map (multiplicationSquare V f)).w.symm)

@[simp] lemma leftStepSquare_left (f : Arrow C) : (leftStepSquare V f).left = 𝟙 f.left := rfl

@[simp] lemma leftStepSquare_right (f : Arrow C) :
    (leftStepSquare V f).right = F.Z.map (multiplicationSquare V f) := rfl

/-- The first pasting step on the left-associated composite. -/
theorem leftStepCell (f : Arrow C) :
    Cell (tripleLeftVertical V f).coalgebra (composite V f) (leftStepSquare V f) :=
  V.vComp (wα := (multiplicationSquareHom V f).w.symm)
    (wβ := (F.lFun.map (multiplicationSquare V f)).w.symm)
    (multiplicationCell V f) (Cell.cofreeMap K (multiplicationSquare V f))

/-- The ordinary square underlying the right associativity path. -/
@[expose] def rightStepSquare (f : Arrow C) :
    Arrow.mk (F.i.app f ≫ F.i.app (F.rFun.obj f) ≫
        F.i.app (F.rFun.obj (F.rFun.obj f))) ⟶
      Arrow.mk (F.i.app f ≫ F.i.app (F.rFun.obj f)) :=
  Cell.verticalCompositeSquare (p := 𝟙 f.left) (q := 𝟙 (F.Z.obj f))
    (r := multiplicationRight V (F.rFun.obj f)) (wα := by simp)
    (wβ := (multiplicationSquareHom V (F.rFun.obj f)).w.symm)

@[simp] lemma rightStepSquare_left (f : Arrow C) : (rightStepSquare V f).left = 𝟙 f.left := rfl

@[simp] lemma rightStepSquare_right (f : Arrow C) :
    (rightStepSquare V f).right = multiplicationRight V (F.rFun.obj f) := rfl

/-- The first pasting step on the right-associated composite. -/
theorem rightStepCell (f : Arrow C) :
    Cell (tripleRightVertical V f).coalgebra (composite V f) (rightStepSquare V f) :=
  V.vComp (wα := by simp) (wβ := (multiplicationSquareHom V (F.rFun.obj f)).w.symm)
    (Cell.identity (CoalgebraOn.cofree K f)) (multiplicationCell V (F.rFun.obj f))

/-- Transport the right pasting step along the actual associativity law of vertical composition. -/
@[expose] def transportedRightStep (f : Arrow C) :
    (tripleLeftVertical V f).toCoalgebra ⟶ (composite V f).toCoalgebra :=
  VerticalArrow.transportHomSource
    (V.assoc (firstCofreeVertical K f) (firstCofreeVertical K (F.rFun.obj f))
      (firstCofreeVertical K (F.rFun.obj (F.rFun.obj f))))
    (rightStepCell V f).toHom

@[simp] lemma transportedRightStep_left (f : Arrow C) :
    (transportedRightStep V f).f.left = 𝟙 f.left := by
  simp [transportedRightStep]

@[simp] lemma transportedRightStep_right (f : Arrow C) :
    (transportedRightStep V f).f.right = multiplicationRight V (F.rFun.obj f) := by
  simp [transportedRightStep]

/-- The left path through the three-step composite. -/
@[expose] def leftPath (f : Arrow C) :
    (tripleLeftVertical V f).toCoalgebra ⟶ K.toComonad.cofree.obj f :=
  (leftStepCell V f).toHom ≫ multiplicationHom V f

/-- The right path, transported to the same left-associated source. -/
@[expose] def rightPath (f : Arrow C) :
    (tripleLeftVertical V f).toCoalgebra ⟶ K.toComonad.cofree.obj f :=
  transportedRightStep V f ≫ multiplicationHom V f

/-- Cofreeness identifies the two paths around the three-step cofree composite. -/
lemma leftPath_eq_rightPath (f : Arrow C) : leftPath V f = rightPath V f := by
  apply cofree_hom_ext f
  simp only [leftPath, rightPath, comp_multiplicationHom_counit]
  apply Arrow.hom_ext
  · change (leftStepSquare V f).left ≫ (compositeToOriginal f).left =
      (transportedRightStep V f).f.left ≫ (compositeToOriginal f).left
    rw [leftStepSquare_left, transportedRightStep_left, compositeToOriginal_left]
    rfl
  · change (leftStepSquare V f).right ≫ (compositeToOriginal f).right =
      (transportedRightStep V f).f.right ≫ (compositeToOriginal f).right
    rw [leftStepSquare_right, transportedRightStep_right, compositeToOriginal_right]
    have hp := F.p.naturality (multiplicationSquare V f)
    simp only [Arrow.rightFunc, multiplicationSquare_right] at hp
    have hp' : F.Z.map (multiplicationSquare V f) ≫ F.p.app (F.rFun.obj f) =
        F.p.app (F.rFun.obj (F.rFun.obj f)) := hp.trans (Category.comp_id _)
    exact hp'.trans (multiplicationSquare_fac V (F.rFun.obj f)).symm

/-- Associativity of the reconstructed second-factor monad multiplication. -/
lemma assocMultiplication (f : Arrow C) :
    F.rFun.map (multiplicationSquare V f) ≫ multiplicationSquare V f =
      multiplicationSquare V (F.rFun.obj f) ≫ multiplicationSquare V f := by
  have h := congrArg Comonad.Coalgebra.Hom.f (leftPath_eq_rightPath V f)
  have hr := congrArg Arrow.Hom.right h
  simp only [leftPath, rightPath, Comonad.Coalgebra.comp_f, Arrow.comp_right,
    transportedRightStep_right, multiplicationRight] at hr
  apply Arrow.hom_ext
  · exact hr
  · change (𝟙 f.right) ≫ (𝟙 f.right) = (𝟙 f.right) ≫ (𝟙 f.right)
    rfl

/-- The second-factor monad reconstructed from the actual vertical coalgebra composition. -/
@[expose] def toMonad : Monad (Arrow C) where
  toFunctor := F.rFun
  η := F.point
  μ := V.multiplication
  assoc := V.assocMultiplication
  left_unit := V.left_unit
  right_unit := V.right_unit

@[simp] lemma toMonad_toFunctor : V.toMonad.toFunctor = F.rFun := rfl
@[simp] lemma toMonad_η : V.toMonad.η = F.point := rfl
@[simp] lemma toMonad_μ : V.toMonad.μ = V.multiplication := rfl

end VerticalComposition
end CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad
