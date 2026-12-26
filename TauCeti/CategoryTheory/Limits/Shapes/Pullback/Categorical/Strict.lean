/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Isofibration
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# The strict pullback of categories

For functors `F : A ⥤ B` and `G : C ⥤ B`, the strict pullback `StrictCategoricalPullback F G` is
the category whose objects are pairs of an object `a` of `A` and an object `c` of `C` with
`F.obj a = G.obj c`. A morphism is a pair of a morphism of `A` and a morphism of `C` whose images
in `B` agree up to the `eqToHom`s of these equalities. The categories `A`, `B` and `C` may live in
unrelated universes.

The categorical pullback `CategoricalPullback F G` replaces the equality `F.obj a = G.obj c` by a
chosen isomorphism `F.obj a ≅ G.obj c`.

The category of composable pairs of loose arrows of an internal pseudo double category
(`TauCeti.InternalPseudoDoubleCategory`) is the strict pullback of its target and source functors.

## Main declarations

* `TauCeti.StrictCategoricalPullback`: the strict pullback of `F` and `G`, with morphisms
  `TauCeti.StrictCategoricalPullback.Hom`.
* `TauCeti.StrictCategoricalPullback.π₁` and `TauCeti.StrictCategoricalPullback.π₂`: the
  projections to `A` and `C`.
* `TauCeti.StrictCategoricalPullback.π₁_comp_eq_π₂_comp`: the strict pullback square commutes on
  the nose.
* `TauCeti.StrictCategoricalPullback.isIsofibration_π₁`: the first projection is an
  isofibration when the second functor is an isofibration.
* `TauCeti.StrictCategoricalPullback.toCategoricalPullback`: the fully faithful comparison
  to the categorical pullback, using the equality of a strict object as an isomorphism.
* `TauCeti.StrictCategoricalPullback.essSurj_toCategoricalPullback`: the comparison is
  essentially surjective along an isofibration.
* `TauCeti.StrictCategoricalPullback.categoricalPullbackEquivalence`: the equivalence between
  strict and categorical pullbacks along an isofibration.
* `TauCeti.StrictCategoricalPullback.lift`: the functor to the strict pullback induced by functors
  `H : X ⥤ A` and `K : X ⥤ C` with `H ⋙ F = K ⋙ G`. It is the unique functor with projections `H`
  and `K` (`StrictCategoricalPullback.lift_comp_π₁`, `StrictCategoricalPullback.lift_comp_π₂`,
  `StrictCategoricalPullback.functor_ext`).

## References

* A. Joyal and R. Street, *Pullbacks equivalent to pseudopullbacks*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **34** (1993), no. 2, 153–156, Theorem 1.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  {F : A ⥤ B} {G : C ⥤ B}

/-- The strict pullback of `F : A ⥤ B` and `G : C ⥤ B`: pairs of an object of `A` and an object
of `C` with equal images in `B`. -/
@[ext]
structure StrictCategoricalPullback (F : A ⥤ B) (G : C ⥤ B) where
  /-- The object of `A`. -/
  fst : A
  /-- The object of `C`. -/
  snd : C
  /-- The two objects have the same image in `B`. -/
  eq : F.obj fst = G.obj snd

/-- A morphism of the strict pullback: a morphism of `A` and a morphism of `C` whose images in `B`
agree up to the identifications of their endpoints. -/
@[ext]
structure StrictCategoricalPullback.Hom (X Y : StrictCategoricalPullback F G) where
  /-- The morphism of `A`. -/
  fst : X.fst ⟶ Y.fst
  /-- The morphism of `C`. -/
  snd : X.snd ⟶ Y.snd
  /-- The images of the two morphisms in `B` agree up to `eqToHom`. -/
  eq : F.map fst ≫ eqToHom Y.eq = eqToHom X.eq ≫ G.map snd := by cat_disch

attribute [reassoc (attr := simp)] StrictCategoricalPullback.Hom.eq

namespace StrictCategoricalPullback

/-- The category structure on the strict pullback, with componentwise identities and
composition. -/
instance category : Category.{max v₁ v₃} (StrictCategoricalPullback F G) where
  Hom X Y := StrictCategoricalPullback.Hom X Y
  id X := ⟨𝟙 X.fst, 𝟙 X.snd, by simp⟩
  comp φ ψ := ⟨φ.fst ≫ ψ.fst, φ.snd ≫ ψ.snd, by simp⟩

/-- Two morphisms in `StrictCategoricalPullback F G` are equal when their components agree. -/
@[ext]
theorem hom_ext {X Y : StrictCategoricalPullback F G} {φ ψ : X ⟶ Y}
    (hf : φ.fst = ψ.fst) (hs : φ.snd = ψ.snd) : φ = ψ :=
  StrictCategoricalPullback.Hom.ext hf hs

/-- The first component of an identity morphism is an identity. -/
@[simp]
theorem id_fst (X : StrictCategoricalPullback F G) :
    (𝟙 X : X ⟶ X).fst = 𝟙 X.fst := (rfl)

/-- The second component of an identity morphism is an identity. -/
@[simp]
theorem id_snd (X : StrictCategoricalPullback F G) :
    (𝟙 X : X ⟶ X).snd = 𝟙 X.snd := (rfl)

/-- The first component of a composite is the composite of the first components. -/
@[simp]
theorem comp_fst {X Y Z : StrictCategoricalPullback F G} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).fst = φ.fst ≫ ψ.fst := (rfl)

/-- The second component of a composite is the composite of the second components. -/
@[simp]
theorem comp_snd {X Y Z : StrictCategoricalPullback F G} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).snd = φ.snd ≫ ψ.snd := (rfl)

/-- The first component of an equality morphism is the equality morphism of first components. -/
@[simp]
theorem eqToHom_fst {P Q : StrictCategoricalPullback F G} (h : P = Q) :
    (eqToHom h).fst = eqToHom (congrArg StrictCategoricalPullback.fst h) := by
  subst h; rfl

/-- The second component of an equality morphism is the equality morphism of second components. -/
@[simp]
theorem eqToHom_snd {P Q : StrictCategoricalPullback F G} (h : P = Q) :
    (eqToHom h).snd = eqToHom (congrArg StrictCategoricalPullback.snd h) := by
  subst h; rfl

variable (F G) in
/-- The first projection from the strict pullback `StrictCategoricalPullback F G` to `A`. -/
-- The body is exposed: the types in `π₁_map` depend on its action on objects.
@[expose]
def π₁ : StrictCategoricalPullback F G ⥤ A where
  obj X := X.fst
  map φ := φ.fst

variable (F G) in
/-- The second projection from the strict pullback `StrictCategoricalPullback F G` to `C`. -/
-- The body is exposed: the types in `π₂_map` depend on its action on objects.
@[expose]
def π₂ : StrictCategoricalPullback F G ⥤ C where
  obj X := X.snd
  map φ := φ.snd

/-- The first projection sends an object to its first component. -/
@[simp]
theorem π₁_obj (X : StrictCategoricalPullback F G) :
    (π₁ F G).obj X = X.fst := (rfl)

/-- The first projection sends a morphism to its first component. -/
@[simp]
theorem π₁_map {X Y : StrictCategoricalPullback F G} (φ : X ⟶ Y) :
    (π₁ F G).map φ = φ.fst := (rfl)

/-- The second projection sends an object to its second component. -/
@[simp]
theorem π₂_obj (X : StrictCategoricalPullback F G) :
    (π₂ F G).obj X = X.snd := (rfl)

/-- The second projection sends a morphism to its second component. -/
@[simp]
theorem π₂_map {X Y : StrictCategoricalPullback F G} (φ : X ⟶ Y) :
    (π₂ F G).map φ = φ.snd := (rfl)

/-- The strict pullback square commutes. -/
theorem π₁_comp_eq_π₂_comp :
    π₁ F G ⋙ F = π₂ F G ⋙ G :=
  CategoryTheory.Functor.ext (fun X => X.eq) fun _ Y φ =>
    ((comp_eqToHom_iff Y.eq _ _).mp φ.eq).trans (Category.assoc _ _ _)

/-- The canonical functor from the strict pullback to the categorical pullback, sending an
object to its two components and the isomorphism determined by its equality. -/
-- The body is exposed: the component equations depend on the actions on objects and morphisms.
@[expose]
def toCategoricalPullback (F : A ⥤ B) (P : C ⥤ B) :
    StrictCategoricalPullback F P ⥤ CategoricalPullback F P where
  obj X := ⟨X.fst, X.snd, eqToIso X.eq⟩
  map φ := ⟨φ.fst, φ.snd, φ.eq⟩

/-- The first component of an object in the image of the canonical comparison. -/
@[simp]
theorem toCategoricalPullback_obj_fst (F : A ⥤ B) (P : C ⥤ B)
    (X : StrictCategoricalPullback F P) :
    ((toCategoricalPullback F P).obj X).fst = X.fst := (rfl)

/-- The second component of an object in the image of the canonical comparison. -/
@[simp]
theorem toCategoricalPullback_obj_snd (F : A ⥤ B) (P : C ⥤ B)
    (X : StrictCategoricalPullback F P) :
    ((toCategoricalPullback F P).obj X).snd = X.snd := (rfl)

/-- The structure isomorphism in the image of a strict object is determined by its equality. -/
@[simp]
theorem toCategoricalPullback_obj_iso (F : A ⥤ B) (P : C ⥤ B)
    (X : StrictCategoricalPullback F P) :
    ((toCategoricalPullback F P).obj X).iso = eqToIso X.eq := (rfl)

/-- The first component of a morphism in the image of the canonical comparison. -/
@[simp]
theorem toCategoricalPullback_map_fst (F : A ⥤ B) (P : C ⥤ B)
    {X Y : StrictCategoricalPullback F P} (φ : X ⟶ Y) :
    ((toCategoricalPullback F P).map φ).fst = φ.fst := (rfl)

/-- The second component of a morphism in the image of the canonical comparison. -/
@[simp]
theorem toCategoricalPullback_map_snd (F : A ⥤ B) (P : C ⥤ B)
    {X Y : StrictCategoricalPullback F P} (φ : X ⟶ Y) :
    ((toCategoricalPullback F P).map φ).snd = φ.snd := (rfl)

/-- The canonical comparison commutes with the first projections. -/
@[simp]
theorem toCategoricalPullback_comp_π₁ (F : A ⥤ B) (P : C ⥤ B) :
    toCategoricalPullback F P ⋙ CategoricalPullback.π₁ F P = π₁ F P := (rfl)

/-- The canonical comparison commutes with the second projections. -/
@[simp]
theorem toCategoricalPullback_comp_π₂ (F : A ⥤ B) (P : C ⥤ B) :
    toCategoricalPullback F P ⋙ CategoricalPullback.π₂ F P = π₂ F P := (rfl)

/-- The canonical comparison from a strict pullback to a categorical pullback is full. -/
instance full_toCategoricalPullback (F : A ⥤ B) (P : C ⥤ B) :
    (toCategoricalPullback F P).Full where
  map_surjective f := ⟨⟨f.fst, f.snd, f.w⟩, rfl⟩

/-- The canonical comparison from a strict pullback to a categorical pullback is faithful. -/
instance faithful_toCategoricalPullback (F : A ⥤ B) (P : C ⥤ B) :
    (toCategoricalPullback F P).Faithful where
  map_injective h := hom_ext
    (congrArg CategoricalPullback.Hom.fst h)
    (congrArg CategoricalPullback.Hom.snd h)

/-- The comparison to the categorical pullback along an isofibration is essentially surjective. -/
instance essSurj_toCategoricalPullback (F : A ⥤ B) (P : C ⥤ B) [P.IsIsofibration] :
    (toCategoricalPullback F P).EssSurj where
  mem_essImage Y := by
    obtain ⟨c, φ, hφ⟩ := Functor.IsIsofibration.exists_iso_lift P
      (R := F.obj Y.fst) rfl Y.iso
    let _ := hφ
    have hc : P.obj c = F.obj Y.fst := IsHomLift.domain_eq P Y.iso.hom φ.hom
    have hmap : P.map φ.hom = eqToHom hc ≫ Y.iso.hom := by
      simpa using IsHomLift.fac' P Y.iso.hom φ.hom
    let X : StrictCategoricalPullback F P := ⟨Y.fst, c, hc.symm⟩
    refine ⟨X, ⟨CategoricalPullback.mkIso (Iso.refl Y.fst) φ ?_⟩⟩
    dsimp [X, toCategoricalPullback]
    rw [hmap]
    simp

/-- The comparison to the categorical pullback along an isofibration is an equivalence. -/
instance isEquivalence_toCategoricalPullback (F : A ⥤ B) (P : C ⥤ B) [P.IsIsofibration] :
    (toCategoricalPullback F P).IsEquivalence where

/-- The strict and categorical pullbacks along an isofibration are equivalent. -/
-- The body is exposed: the forward-functor equation depends on it.
@[expose]
noncomputable def categoricalPullbackEquivalence (F : A ⥤ B) (P : C ⥤ B) [P.IsIsofibration] :
    StrictCategoricalPullback F P ≌ CategoricalPullback F P :=
  (toCategoricalPullback F P).asEquivalence

/-- The forward functor of `categoricalPullbackEquivalence` is the canonical comparison. -/
@[simp]
theorem categoricalPullbackEquivalence_functor (F : A ⥤ B) (P : C ⥤ B) [P.IsIsofibration] :
    (categoricalPullbackEquivalence F P).functor = toCategoricalPullback F P := rfl

/-! ### The universal property -/

section lift

variable {X : Type u₄} [Category.{v₄} X]

/-- The functor to the strict pullback induced by functors `H : X ⥤ A` and `K : X ⥤ C` with
`H ⋙ F = K ⋙ G`, sending `x` to the pair `(H x, K x)`. -/
-- The body is exposed and reducible for instances: the types in `lift_map_fst` and `lift_map_snd`
-- depend on the action on objects, which `simp` has to unfold to compose their right-hand sides.
@[expose, implicit_reducible, simps obj_fst obj_snd map_fst map_snd]
def lift (H : X ⥤ A) (K : X ⥤ C) (w : H ⋙ F = K ⋙ G) : X ⥤ StrictCategoricalPullback F G where
  obj x := ⟨H.obj x, K.obj x, Functor.congr_obj w x⟩
  map f := ⟨H.map f, K.map f, by simpa [eqToHom_app] using (eqToHom w).naturality f⟩

/-- The composite of `lift H K w` with the first projection is `H`. -/
@[simp]
theorem lift_comp_π₁ (H : X ⥤ A) (K : X ⥤ C) (w : H ⋙ F = K ⋙ G) :
    lift H K w ⋙ π₁ F G = H := (rfl)

/-- The composite of `lift H K w` with the second projection is `K`. -/
@[simp]
theorem lift_comp_π₂ (H : X ⥤ A) (K : X ⥤ C) (w : H ⋙ F = K ⋙ G) :
    lift H K w ⋙ π₂ F G = K := (rfl)

/-- Two functors to the strict pullback are equal if their composites with both projections are. -/
theorem functor_ext {S T : X ⥤ StrictCategoricalPullback F G}
    (h₁ : S ⋙ π₁ F G = T ⋙ π₁ F G)
    (h₂ : S ⋙ π₂ F G = T ⋙ π₂ F G) : S = T :=
  CategoryTheory.Functor.ext
    (fun x ↦ StrictCategoricalPullback.ext (Functor.congr_obj h₁ x) (Functor.congr_obj h₂ x))
    fun _ _ f ↦ hom_ext
      (by simpa [π₁] using Functor.congr_hom h₁ f)
      (by simpa [π₂] using Functor.congr_hom h₂ f)

end lift

/-- The first projection from a strict pullback is an isofibration when the second functor is. -/
instance isIsofibration_π₁ (F : A ⥤ B) (G : C ⥤ B) [G.IsIsofibration] :
    (π₁ F G).IsIsofibration where
  exists_iso_lift' {a R} e := by
    let e' : F.obj R ≅ G.obj a.snd := F.mapIso e ≪≫ eqToIso a.eq
    obtain ⟨c, ψ, hψ⟩ := Functor.IsIsofibration.exists_iso_lift G (R := F.obj R) rfl e'
    let _ := hψ
    have hb : G.obj c = F.obj R := IsHomLift.domain_eq G e'.hom ψ.hom
    have hmap : G.map ψ.hom = eqToHom hb ≫ e'.hom := by
      simpa using IsHomLift.fac' G e'.hom ψ.hom
    let _ : G.IsHomLift e'.inv ψ.inv := IsHomLift.inv_lift_inv G e' ψ
    have hmapInv : G.map ψ.inv = e'.inv ≫ eqToHom hb.symm := by
      simpa using IsHomLift.fac' G e'.inv ψ.inv
    let b : StrictCategoricalPullback F G := ⟨R, c, hb.symm⟩
    let φ : b ⟶ a := ⟨e.hom, ψ.hom, by
      dsimp [b]
      rw [hmap]
      simp [e']
      rfl⟩
    let χ : a ⟶ b := ⟨e.inv, ψ.inv, by
      dsimp [b]
      rw [hmapInv, show e'.inv = eqToHom a.eq.symm ≫ F.map e.inv from rfl]
      simp⟩
    let Φ : b ≅ a :=
      { hom := φ
        inv := χ
        hom_inv_id := hom_ext (by dsimp [φ, χ, b]; exact e.hom_inv_id)
          (by dsimp [φ, χ]; exact ψ.hom_inv_id)
        inv_hom_id := hom_ext (by dsimp [φ, χ]; exact e.inv_hom_id)
          (by dsimp [φ, χ, b]; exact ψ.inv_hom_id) }
    exact ⟨b, Φ, Functor.isHomLift_iff_map_eq.mpr rfl⟩

end StrictCategoricalPullback

end TauCeti
