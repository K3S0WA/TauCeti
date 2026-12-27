/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.InducedCategory
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration

/-!
# The canonical model structure on categories

This file constructs Rezk's canonical model structure on the category of small categories.
Weak equivalences are equivalences of categories, cofibrations are functors injective on
objects, and fibrations are isofibrations. The two factorizations are explicit induced-category
versions of Rezk's cylinder and path constructions.

## References

* Charles Rezk, *A model category for categories*, Proposition 2.1, Theorem 3.1 and Remark 3.2.
-/

public section

universe v

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra

namespace CategoryTheory.Cat.CanonicalModel

/-- Equivalences of categories, regarded as a morphism property on `Cat`. -/
def equivalences : MorphismProperty Cat.{v, v} :=
  fun _ _ f ↦ f.toFunctor.IsEquivalence

/-- Functors injective on objects, regarded as a morphism property on `Cat`. -/
def injectiveOnObjects : MorphismProperty Cat.{v, v} :=
  fun _ _ f ↦ Function.Injective f.toFunctor.obj

/-- Isofibrations, regarded as a morphism property on `Cat`. -/
def isofibrations : MorphismProperty Cat.{v, v} :=
  fun _ _ f ↦ f.toFunctor.IsIsofibration

/-- Membership in `equivalences` is precisely `Functor.IsEquivalence`. -/
theorem mem_equivalences_iff {C D : Cat.{v, v}} (f : C ⟶ D) :
    equivalences f ↔ f.toFunctor.IsEquivalence := Iff.rfl

/-- Membership in `injectiveOnObjects` is precisely injectivity of the object map. -/
theorem mem_injectiveOnObjects_iff {C D : Cat.{v, v}} (f : C ⟶ D) :
    injectiveOnObjects f ↔ Function.Injective f.toFunctor.obj := Iff.rfl

/-- Membership in `isofibrations` is precisely `Functor.IsIsofibration`. -/
theorem mem_isofibrations_iff {C D : Cat.{v, v}} (f : C ⟶ D) :
    isofibrations f ↔ f.toFunctor.IsIsofibration := Iff.rfl

/-- Equivalences of categories have the two-out-of-three property. -/
instance : equivalences.{v}.HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    rw [mem_equivalences_iff, Cat.Hom.comp_toFunctor]
    rw [mem_equivalences_iff] at hf hg
    let _ : f.toFunctor.IsEquivalence := hf
    let _ : g.toFunctor.IsEquivalence := hg
    infer_instance
  of_postcomp f g hg hfg := by
    rw [mem_equivalences_iff] at hg ⊢
    rw [mem_equivalences_iff, Cat.Hom.comp_toFunctor] at hfg
    let _ : g.toFunctor.IsEquivalence := hg
    let _ : (f.toFunctor ⋙ g.toFunctor).IsEquivalence := hfg
    exact Functor.isEquivalence_of_comp_right f.toFunctor g.toFunctor
  of_precomp f g hf hfg := by
    rw [mem_equivalences_iff] at hf ⊢
    rw [mem_equivalences_iff, Cat.Hom.comp_toFunctor] at hfg
    let _ : f.toFunctor.IsEquivalence := hf
    let _ : (f.toFunctor ⋙ g.toFunctor).IsEquivalence := hfg
    exact Functor.isEquivalence_of_comp_left f.toFunctor g.toFunctor

/-- The object type of Rezk's cylinder category. -/
abbrev cylinderObjects {C D : Cat.{v, v}} (_F : C ⥤ D) := C ⊕ D

/-- The object map from the cylinder to its target. -/
def cylinderObjectMap {C D : Cat.{v, v}} (F : C ⥤ D) : cylinderObjects F → D
  | .inl c => F.obj c
  | .inr d => d

/-- Rezk's cylinder category, with homs induced from the target category. -/
abbrev cylinder {C D : Cat.{v, v}} (F : C ⥤ D) :=
  InducedCategory D (cylinderObjectMap F)

/-- The fully faithful projection from the cylinder to the target. -/
def cylinderProjection {C D : Cat.{v, v}} (F : C ⥤ D) : cylinder F ⥤ D :=
  inducedFunctor (cylinderObjectMap F)

/-- The inclusion of the source into Rezk's cylinder. -/
def cylinderInclusion {C D : Cat.{v, v}} (F : C ⥤ D) : C ⥤ cylinder F where
  obj c := .inl c
  map f := InducedCategory.homMk (by simpa only [cylinderObjectMap] using F.map f)
  map_id X := by
    apply InducedCategory.hom_ext
    -- Expose the underlying hom of the induced category.
    change F.map (𝟙 X) = 𝟙 (F.obj X)
    exact F.map_id X
  map_comp f g := by
    apply InducedCategory.hom_ext
    -- Expose the underlying homs of the induced category.
    change F.map (f ≫ g) = F.map f ≫ F.map g
    exact F.map_comp f g

/-- The cylinder inclusion followed by projection is the original functor. -/
theorem cylinderInclusion_comp_projection {C D : Cat.{v, v}} (F : C ⥤ D) :
    cylinderInclusion F ⋙ cylinderProjection F = F := by
  unfold cylinderInclusion cylinderProjection inducedFunctor cylinderObjectMap
  rfl

/-- The cylinder inclusion is injective on objects. -/
theorem cylinderInclusion_obj_injective {C D : Cat.{v, v}} (F : C ⥤ D) :
    Function.Injective (cylinderInclusion F).obj :=
  fun _ _ h ↦ Sum.inl.inj h

/-- The cylinder projection is surjective on objects. -/
theorem cylinderProjection_obj_surjective {C D : Cat.{v, v}} (F : C ⥤ D) :
    Function.Surjective (cylinderProjection F).obj :=
  fun d ↦ ⟨.inr d, by simp [cylinderProjection, cylinderObjectMap, inducedFunctor]⟩

/-- The cylinder projection is essentially surjective. -/
instance cylinderProjection_essSurj {C D : Cat.{v, v}} (F : C ⥤ D) :
    (cylinderProjection F).EssSurj where
  mem_essImage d := ⟨.inr d, ⟨by
    simpa [cylinderProjection, cylinderObjectMap, inducedFunctor] using Iso.refl d⟩⟩

/-- The cylinder projection is full. -/
instance cylinderProjection_full {C D : Cat.{v, v}} (F : C ⥤ D) :
    (cylinderProjection F).Full := by
  unfold cylinderProjection
  infer_instance

/-- The cylinder projection is faithful. -/
instance cylinderProjection_faithful {C D : Cat.{v, v}} (F : C ⥤ D) :
    (cylinderProjection F).Faithful := by
  unfold cylinderProjection
  infer_instance

/-- The cylinder projection is an equivalence of categories. -/
instance cylinderProjection_isEquivalence {C D : Cat.{v, v}} (F : C ⥤ D) :
    (cylinderProjection F).IsEquivalence where

/-- The cylinder projection is an isofibration. -/
instance cylinderProjection_isIsofibration {C D : Cat.{v, v}} (F : C ⥤ D) :
    (cylinderProjection F).IsIsofibration :=
  Functor.IsIsofibration.of_obj_surjective _ (cylinderProjection_obj_surjective F)

/-- Rezk's factorization into an injective-on-objects functor and a surjective fully faithful
functor. -/
def cylinderFactorization {C D : Cat.{v, v}} (f : C ⟶ D) :
    MapFactorizationData injectiveOnObjects (isofibrations ⊓ equivalences) f where
  Z := Cat.of (cylinder f.toFunctor)
  i := (cylinderInclusion f.toFunctor).toCatHom
  p := (cylinderProjection f.toFunctor).toCatHom
  fac := Cat.Hom.ext (by
    simpa only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor] using
      cylinderInclusion_comp_projection f.toFunctor)
  hi := (mem_injectiveOnObjects_iff _).2 (cylinderInclusion_obj_injective f.toFunctor)
  hp := ⟨(mem_isofibrations_iff _).2 (by
      simpa only [Functor.toCatHom_toFunctor] using
        (cylinderProjection_isIsofibration f.toFunctor)),
    (mem_equivalences_iff _).2 (by
      simpa only [Functor.toCatHom_toFunctor] using
        (cylinderProjection_isEquivalence f.toFunctor))⟩

/-- An object of Rezk's path category: an object of the source, an object of the target,
and an isomorphism between their images. -/
structure pathObject {C D : Cat.{v, v}} (F : C ⥤ D) where
  source : C
  target : D
  iso : F.obj source ≅ target

/-- Rezk's path category, with homs induced from the source category. -/
abbrev path {C D : Cat.{v, v}} (F : C ⥤ D) :=
  InducedCategory C (fun X : pathObject F ↦ X.source)

/-- The projection from Rezk's path category to the target. -/
def pathProjection {C D : Cat.{v, v}} (F : C ⥤ D) : path F ⥤ D where
  obj X := X.target
  map {X Y} f := X.iso.inv ≫ F.map f.hom ≫ Y.iso.hom
  map_id X := by
    -- Expose the underlying identity hom in the induced category.
    change X.iso.inv ≫ F.map (𝟙 X.source) ≫ X.iso.hom = 𝟙 X.target
    simp
  map_comp {X Y Z} f g := by
    -- Expose the underlying composite hom in the induced category.
    change X.iso.inv ≫ F.map (f.hom ≫ g.hom) ≫ Z.iso.hom =
      (X.iso.inv ≫ F.map f.hom ≫ Y.iso.hom) ≫
        (Y.iso.inv ≫ F.map g.hom ≫ Z.iso.hom)
    rw [F.map_comp]
    simp [Category.assoc]

/-- The inclusion of the source into Rezk's path category. -/
def pathInclusion {C D : Cat.{v, v}} (F : C ⥤ D) : C ⥤ path F where
  obj c := ⟨c, F.obj c, Iso.refl _⟩
  map f := InducedCategory.homMk f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The path inclusion followed by projection is the original functor. -/
theorem pathInclusion_comp_projection {C D : Cat.{v, v}} (F : C ⥤ D) :
    pathInclusion F ⋙ pathProjection F = F := by
  refine Functor.hext (F := pathInclusion F ⋙ pathProjection F) (G := F)
    (fun X ↦ rfl) ?_
  intro X Y f
  apply heq_of_eq
  -- Expose the underlying hom mapped by the path inclusion.
  change (Iso.refl (F.obj X)).inv ≫ F.map f ≫ (Iso.refl (F.obj Y)).hom = F.map f
  simp

/-- The path inclusion is injective on objects. -/
theorem pathInclusion_obj_injective {C D : Cat.{v, v}} (F : C ⥤ D) :
    Function.Injective (pathInclusion F).obj :=
  fun _ _ h ↦ congrArg pathObject.source h

/-- The path inclusion is full. -/
instance pathInclusion_full {C D : Cat.{v, v}} (F : C ⥤ D) :
    (pathInclusion F).Full where
  map_surjective f := ⟨f.hom, by apply InducedCategory.hom_ext; rfl⟩

/-- The path inclusion is faithful. -/
instance pathInclusion_faithful {C D : Cat.{v, v}} (F : C ⥤ D) :
    (pathInclusion F).Faithful where
  map_injective h := congrArg InducedCategory.Hom.hom h

/-- The path inclusion is essentially surjective. -/
instance pathInclusion_essSurj {C D : Cat.{v, v}} (F : C ⥤ D) :
    (pathInclusion F).EssSurj where
  mem_essImage X := ⟨X.source, ⟨InducedCategory.isoMk (Iso.refl X.source)⟩⟩

/-- The path inclusion is an equivalence of categories. -/
instance pathInclusion_isEquivalence {C D : Cat.{v, v}} (F : C ⥤ D) :
    (pathInclusion F).IsEquivalence where

/-- The path projection is an isofibration. -/
instance pathProjection_isIsofibration {C D : Cat.{v, v}} (F : C ⥤ D) :
    (pathProjection F).IsIsofibration := by
  apply Functor.IsIsofibration.of_exists_iso_lift_dom
  intro X S e
  -- Expose the target object before composing the isomorphisms.
  change X.target ≅ S at e
  let Y : pathObject F := ⟨X.source, S, X.iso ≪≫ e⟩
  let φ : X ≅ Y := InducedCategory.isoMk (Iso.refl X.source)
  refine ⟨Y, φ, Functor.isHomLift_iff_map_eq.mpr ?_⟩
  -- Expose the underlying identity hom in the induced category.
  change X.iso.inv ≫ F.map (𝟙 X.source) ≫ (X.iso ≪≫ e).hom = e.hom
  rw [F.map_id, Iso.trans_hom]
  simp

/-- Rezk's factorization into a trivial cofibration and an isofibration. -/
def pathFactorization {C D : Cat.{v, v}} (f : C ⟶ D) :
    MapFactorizationData (injectiveOnObjects ⊓ equivalences) isofibrations f where
  Z := Cat.of (path f.toFunctor)
  i := (pathInclusion f.toFunctor).toCatHom
  p := (pathProjection f.toFunctor).toCatHom
  fac := Cat.Hom.ext (by
    simpa only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor] using
      pathInclusion_comp_projection f.toFunctor)
  hi := ⟨(mem_injectiveOnObjects_iff _).2 (pathInclusion_obj_injective f.toFunctor),
    (mem_equivalences_iff _).2 (by
      simpa only [Functor.toCatHom_toFunctor] using
        (pathInclusion_isEquivalence f.toFunctor))⟩
  hp := (mem_isofibrations_iff _).2 (by
    simpa only [Functor.toCatHom_toFunctor] using
      (pathProjection_isIsofibration f.toFunctor))

end CategoryTheory.Cat.CanonicalModel
