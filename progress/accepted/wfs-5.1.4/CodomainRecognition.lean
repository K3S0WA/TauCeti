/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Monads on arrow categories with identity and connected algebras

This file isolates the algebraic step in Bourke--Garner's recognition theorem for algebraic
weak factorization systems. We specify algebras on identity arrows, algebra maps between them,
and the right-connected algebra maps. The main result shows that the right component of every
monad-unit square is an isomorphism. The inverse is explicitly the right component of the
free-algebra extension of the distinguished square.

The construction does not assert that an arbitrary monadic functor yields these data, and does
not construct the distributive law of an algebraic weak factorization system.
-/

public section

namespace CategoryTheory.Monad

open CategoryTheory Category

universe v u

variable {C : Type u} [Category.{v} C]
variable (T : Monad (Arrow C))

/-- An algebra structure on the identity arrow at `X`, with its carrier fixed by construction. -/
structure IdentityAlgebraOn (X : C) where
  /-- The structure square. -/
  str : T.obj (Arrow.mk (𝟙 X)) ⟶ Arrow.mk (𝟙 X)
  /-- The algebra unit law. -/
  unit : T.η.app (Arrow.mk (𝟙 X)) ≫ str = 𝟙 _
  /-- The algebra associativity law. -/
  assoc : T.μ.app (Arrow.mk (𝟙 X)) ≫ str = T.map str ≫ str

namespace IdentityAlgebraOn

variable {T}

/-- Forget the fixed identity carrier of an identity-algebra structure. -/
@[expose] def toAlgebra {X : C} (a : IdentityAlgebraOn T X) : T.Algebra where
  A := Arrow.mk (𝟙 X)
  a := a.str
  unit := a.unit
  assoc := a.assoc

@[simp] lemma toAlgebra_A {X : C} (a : IdentityAlgebraOn T X) :
    a.toAlgebra.A = Arrow.mk (𝟙 X) := rfl

@[simp] lemma toAlgebra_a {X : C} (a : IdentityAlgebraOn T X) :
    a.toAlgebra.a = a.str := rfl

end IdentityAlgebraOn

/-- The three algebra conditions used to normalize a monad on an arrow category to one over the
codomain functor. Fields `identityMap` and `connected` are Bourke--Garner Proposition 5(b,c);
`identityAlgebra` supplies Proposition 5(a). -/
structure IdentityConnectedData (T : Monad (Arrow C)) where
  /-- A chosen algebra structure on each identity arrow. -/
  identityAlgebra (X : C) : IdentityAlgebraOn T X
  /-- The square `(f,f)` between identity algebras. -/
  identityMap {X Y : C} (f : X ⟶ Y) :
    (identityAlgebra X).toAlgebra ⟶ (identityAlgebra Y).toAlgebra
  /-- The underlying square of `identityMap f` is `(f,f)`. -/
  identityMap_f {X Y : C} (f : X ⟶ Y) :
    (identityMap f).f = Arrow.homMk f f (by simp)
  /-- Every algebra has its right-connected square to the identity algebra on its target. -/
  connected (a : T.Algebra) : a ⟶ (identityAlgebra a.A.right).toAlgebra
  /-- The underlying right-connected square is `(a,1)`. -/
  connected_f (a : T.Algebra) :
    (connected a).f = (Arrow.homMk a.A.hom (𝟙 a.A.right) (by simp) :
      a.A ⟶ Arrow.mk (𝟙 a.A.right))

namespace IdentityConnectedData

variable {T}
variable (D : IdentityConnectedData T)

/-- The identity algebra selected by the recognition data. -/
abbrev algebra (X : C) : T.Algebra := (D.identityAlgebra X).toAlgebra

@[simp] lemma identityMap_left {X Y : C} (f : X ⟶ Y) :
    (D.identityMap f).f.left = f := by
  rw [D.identityMap_f]
  rfl

@[simp] lemma identityMap_right {X Y : C} (f : X ⟶ Y) :
    (D.identityMap f).f.right = f := by
  rw [D.identityMap_f]
  rfl

@[simp] lemma connected_left (a : T.Algebra) :
    (D.connected a).f.left = a.A.hom := by
  rw [D.connected_f]
  rfl

@[simp] lemma connected_right (a : T.Algebra) :
    (D.connected a).f.right = 𝟙 a.A.right := by
  rw [D.connected_f]
  rfl

/-- The distinguished square from an arrow to the identity arrow on its target. -/
@[expose] def distinguishedSquare (f : Arrow C) : f ⟶ Arrow.mk (𝟙 f.right) :=
  Arrow.homMk f.hom (𝟙 f.right) (by simp)

@[simp] lemma distinguishedSquare_left (f : Arrow C) :
    (distinguishedSquare f).left = f.hom := rfl

@[simp] lemma distinguishedSquare_right (f : Arrow C) :
    (distinguishedSquare f).right = 𝟙 f.right := rfl

/-- Extend the distinguished square along the unit to a map out of the free algebra. -/
@[expose] def freeExtension (f : Arrow C) : (T.free).obj f ⟶ D.algebra f.right :=
  (T.adj.homEquiv f (D.algebra f.right)).symm (distinguishedSquare f)

/-- Precomposing the free extension with the monad unit returns the distinguished square. -/
@[simp] lemma unit_comp_freeExtension (f : Arrow C) :
    T.η.app f ≫ (D.freeExtension f).f = distinguishedSquare f := by
  -- Expose the free extension solely to match the adjunction's inverse hom-equivalence.
  unfold freeExtension
  have h := (T.adj.homEquiv f (D.algebra f.right)).apply_symm_apply (distinguishedSquare f)
  rw [Adjunction.homEquiv_unit, Monad.adj_unit] at h
  simpa only [Monad.forget_map, Monad.forget_obj, Functor.id_obj] using h

/-- The right component of the free extension; this is the candidate inverse to the right
component of the monad unit. -/
abbrev freeExtensionRight (f : Arrow C) : (T.obj f).right ⟶ f.right :=
  (D.freeExtension f).f.right

/-- The candidate inverse is a one-sided inverse on the nose. -/
@[simp] lemma unitRight_comp_freeExtensionRight (f : Arrow C) :
    (T.η.app f).right ≫ D.freeExtensionRight f = 𝟙 f.right := by
  have h := congrArg Arrow.Hom.right (D.unit_comp_freeExtension f)
  rw [Arrow.comp_right, distinguishedSquare_right] at h
  exact h

/-- The free-algebra map obtained by following the free extension with the identity-arrow map
along the unit's right component. -/
abbrev extensionAlongUnit (f : Arrow C) :
    (T.free).obj f ⟶ D.algebra (T.obj f).right :=
  D.freeExtension f ≫ D.identityMap (T.η.app f).right

/-- The free-algebra map supplied directly by right-connectedness. -/
abbrev freeConnected (f : Arrow C) : (T.free).obj f ⟶ D.algebra (T.obj f).right :=
  D.connected ((T.free).obj f)

/-- The two free-algebra maps agree: their adjuncts are the same commutative square. -/
lemma extensionAlongUnit_eq_freeConnected (f : Arrow C) :
    D.extensionAlongUnit f = D.freeConnected f := by
  apply (T.adj.homEquiv f (D.algebra (T.obj f).right)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simp only [Monad.adj_unit, Monad.forget_map]
  -- Expose the two composite algebra morphisms after applying the forgetful functor.
  change T.η.app f ≫ ((D.freeExtension f).f ≫ (D.identityMap (T.η.app f).right).f) =
    T.η.app f ≫ (D.freeConnected f).f
  rw [← Category.assoc, D.unit_comp_freeExtension]
  apply Arrow.hom_ext
  -- These two changes select the left and right components of the adjunct equality.
  · change (distinguishedSquare f).left ≫ (D.identityMap (T.η.app f).right).f.left =
      (T.η.app f).left ≫ (D.freeConnected f).f.left
    rw [distinguishedSquare_left, D.identityMap_left, D.connected_left]
    simpa only [Functor.id_obj, Monad.free_obj_A, IdentityAlgebraOn.toAlgebra_A] using
      (Arrow.w (T.η.app f)).symm
  · change (distinguishedSquare f).right ≫ (D.identityMap (T.η.app f).right).f.right =
      (T.η.app f).right ≫ (D.freeConnected f).f.right
    simp

/-- The other inverse identity, also proved by freeness rather than assumed separately. -/
@[simp] lemma freeExtensionRight_comp_unitRight (f : Arrow C) :
    D.freeExtensionRight f ≫ (T.η.app f).right = 𝟙 (T.obj f).right := by
  have h := congrArg (fun k => k.f.right) (D.extensionAlongUnit_eq_freeConnected f)
  -- Unfold only the two named free-algebra maps, exposing their underlying squares.
  change ((D.freeExtension f).f ≫ (D.identityMap (T.η.app f).right).f).right =
    (D.connected ((T.free).obj f)).f.right at h
  rw [Arrow.comp_right, D.identityMap_right, D.connected_right] at h
  simpa only [Monad.free_obj_A, IdentityAlgebraOn.toAlgebra_A] using h

/-- The right component of the unit is an isomorphism, with inverse given by `freeExtension`. -/
@[expose] def unitRightIso (f : Arrow C) : f.right ≅ (T.obj f).right where
  hom := (T.η.app f).right
  inv := D.freeExtensionRight f
  hom_inv_id := D.unitRight_comp_freeExtensionRight f
  inv_hom_id := D.freeExtensionRight_comp_unitRight f

@[simp] lemma unitRightIso_hom (f : Arrow C) : (D.unitRightIso f).hom = (T.η.app f).right := rfl

@[simp] lemma unitRightIso_inv (f : Arrow C) :
    (D.unitRightIso f).inv = D.freeExtensionRight f := rfl

/-- The unit's right components are isomorphisms under exactly the stated recognition data. -/
lemma isIso_unitRight (D : IdentityConnectedData T) (f : Arrow C) :
    IsIso (T.η.app f).right := by
  let e := D.unitRightIso f
  exact e.isIso_hom

/-- Naturality of the codomain-changing isomorphisms, obtained by cancelling the unit
isomorphism rather than assumed as an extra condition. -/
lemma unitRightIso_inv_naturality {f g : Arrow C} (φ : f ⟶ g) :
    (T.map φ).right ≫ (D.unitRightIso g).inv = (D.unitRightIso f).inv ≫ φ.right := by
  rw [← cancel_mono (D.unitRightIso g).hom]
  have h : φ.right ≫ (D.unitRightIso g).hom =
      (D.unitRightIso f).hom ≫ (T.map φ).right := by
    have h' := congrArg Arrow.Hom.right (T.η.naturality φ)
    rw [Arrow.comp_right, Arrow.comp_right] at h'
    simpa only [Functor.id_map, Functor.id_obj, unitRightIso_hom] using h'
  calc
    ((T.map φ).right ≫ (D.unitRightIso g).inv) ≫ (D.unitRightIso g).hom =
        (T.map φ).right := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = (D.unitRightIso f).inv ≫ (D.unitRightIso f).hom ≫ (T.map φ).right :=
      (Iso.inv_hom_id_assoc _ _).symm
    _ = (D.unitRightIso f).inv ≫ φ.right ≫ (D.unitRightIso g).hom := by rw [← h]
    _ = ((D.unitRightIso f).inv ≫ φ.right) ≫ (D.unitRightIso g).hom :=
      (Category.assoc _ _ _).symm

/-- The normalized arrow, with target exactly `f.right`. -/
@[expose] def normalizedObj (f : Arrow C) : Arrow C :=
  Arrow.mk ((T.obj f).hom ≫ (D.unitRightIso f).inv)

@[simp] lemma normalizedObj_left (f : Arrow C) : (D.normalizedObj f).left = (T.obj f).left := rfl

@[simp] lemma normalizedObj_right (f : Arrow C) : (D.normalizedObj f).right = f.right := rfl

@[simp] lemma normalizedObj_hom (f : Arrow C) :
    (D.normalizedObj f).hom = (T.obj f).hom ≫ (D.unitRightIso f).inv := rfl

/-- The action of the normalized endofunctor on a commutative square. -/
@[expose] def normalizedMap {f g : Arrow C} (φ : f ⟶ g) :
    D.normalizedObj f ⟶ D.normalizedObj g :=
  Arrow.homMk (T.map φ).left φ.right (by
    -- Expose the normalized arrows before applying naturality of their right isomorphisms.
    change (T.map φ).left ≫ ((T.obj g).hom ≫ (D.unitRightIso g).inv) =
      ((T.obj f).hom ≫ (D.unitRightIso f).inv) ≫ φ.right
    calc
      _ = ((T.map φ).left ≫ (T.obj g).hom) ≫ (D.unitRightIso g).inv :=
        (Category.assoc _ _ _).symm
      _ = ((T.obj f).hom ≫ (T.map φ).right) ≫ (D.unitRightIso g).inv := by rw [Arrow.w]
      _ = (T.obj f).hom ≫ ((T.map φ).right ≫ (D.unitRightIso g).inv) :=
        Category.assoc _ _ _
      _ = (T.obj f).hom ≫ ((D.unitRightIso f).inv ≫ φ.right) := by
        rw [D.unitRightIso_inv_naturality]
      _ = _ := (Category.assoc _ _ _).symm)

@[simp] lemma normalizedMap_left {f g : Arrow C} (φ : f ⟶ g) :
    (D.normalizedMap φ).left = (T.map φ).left := rfl

@[simp] lemma normalizedMap_right {f g : Arrow C} (φ : f ⟶ g) :
    (D.normalizedMap φ).right = φ.right := rfl

/-- The strict codomain-preserving endofunctor obtained by normalizing `T`. -/
@[expose] def normalizedFunctor : Arrow C ⥤ Arrow C where
  obj := D.normalizedObj
  map := D.normalizedMap
  map_id f := by
    apply Arrow.hom_ext
    · simp only [normalizedMap_left, Arrow.id_left, T.map_id, normalizedObj_left]
    · rfl
  map_comp φ ψ := by
    apply Arrow.hom_ext
    · simp only [normalizedMap_left, Arrow.comp_left, T.map_comp, normalizedObj_left]
    · rfl

@[simp] lemma normalizedFunctor_obj (f : Arrow C) :
    D.normalizedFunctor.obj f = D.normalizedObj f := rfl

@[simp] lemma normalizedFunctor_obj_right (f : Arrow C) :
    (D.normalizedFunctor.obj f).right = f.right := rfl

@[simp] lemma normalizedFunctor_map_left {f g : Arrow C} (φ : f ⟶ g) :
    (D.normalizedFunctor.map φ).left = (T.map φ).left := rfl

@[simp] lemma normalizedFunctor_map_right {f g : Arrow C} (φ : f ⟶ g) :
    (D.normalizedFunctor.map φ).right = φ.right := rfl

/-- The objectwise isomorphism from `T f` to its normalization. -/
@[expose] def normalizingObjIso (f : Arrow C) : T.obj f ≅ D.normalizedObj f :=
  Arrow.isoMk (Iso.refl _) (D.unitRightIso f).symm (by simp)

@[simp] lemma normalizingObjIso_hom_left (f : Arrow C) :
    (D.normalizingObjIso f).hom.left = 𝟙 (T.obj f).left := rfl

@[simp] lemma normalizingObjIso_hom_right (f : Arrow C) :
    (D.normalizingObjIso f).hom.right = (D.unitRightIso f).inv := rfl

/-- The natural isomorphism from the original underlying endofunctor to its normalization. -/
@[expose] def normalizationIso : (T : Arrow C ⥤ Arrow C) ≅ D.normalizedFunctor :=
  NatIso.ofComponents D.normalizingObjIso (fun φ => by
    apply Arrow.hom_ext
    · simp only [Arrow.comp_left, normalizingObjIso_hom_left, normalizedFunctor_map_left]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact D.unitRightIso_inv_naturality φ)

@[simp] lemma normalizationIso_hom_app_right (f : Arrow C) :
    (D.normalizationIso.hom.app f).right = (D.unitRightIso f).inv := rfl

/-- Transport the monad laws along the natural normalization isomorphism. -/
@[expose] def normalizedMonad : Monad (Arrow C) := T.transport D.normalizationIso

@[simp] lemma normalizedMonad_toFunctor :
    (D.normalizedMonad : Arrow C ⥤ Arrow C) = D.normalizedFunctor := rfl

@[simp] lemma normalizedMonad_toFunctor_obj_right (f : Arrow C) :
    ((D.normalizedMonad : Arrow C ⥤ Arrow C).obj f).right = f.right := rfl

/-- The transported unit component is the original unit followed by normalization. -/
@[simp] lemma normalizedMonad_η_app (f : Arrow C) :
    D.normalizedMonad.η.app f = T.η.app f ≫ (D.normalizingObjIso f).hom := rfl

/-- The normalized monad is strictly over the codomain: its unit has identity right component. -/
@[simp] lemma normalizedMonad_η_app_right (f : Arrow C) :
    (D.normalizedMonad.η.app f).right = 𝟙 f.right := by
  rw [normalizedMonad_η_app, Arrow.comp_right, normalizingObjIso_hom_right]
  exact (D.unitRightIso f).hom_inv_id

/-- The original monad is isomorphic, as a monad, to its strict codomain normalization. -/
@[expose] def isoNormalizedMonad : T ≅ D.normalizedMonad :=
  MonadIso.mk D.normalizationIso (fun _ => rfl) (fun X => by
    simp only [normalizedMonad, Monad.transport, NatTrans.comp_app,
      Functor.comp_obj, NatTrans.hcomp_app, Category.assoc, NatTrans.naturality_assoc]
    rw [Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, Functor.map_id,
      Category.id_comp])

/-- Right-connectedness forces an algebra structure on an identity arrow to agree with the chosen
one. Neither the unit nor associativity law of the competing structure is needed for this proof. -/
lemma str_unique {X : C} (a : IdentityAlgebraOn T X) : a.str = (D.identityAlgebra X).str := by
  have h := (D.connected a.toAlgebra).h
  have hf : (D.connected a.toAlgebra).f = 𝟙 a.toAlgebra.A := by
    apply Arrow.hom_ext <;> simp
  rw [hf] at h
  simpa using h.symm

end IdentityConnectedData

end CategoryTheory.Monad
