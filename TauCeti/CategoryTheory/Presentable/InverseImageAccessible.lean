/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.AccessibleLimits
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Strict

/-!
# Accessible inverse images of full subcategories

The inverse image of an accessible and accessibly embedded replete full subcategory under an
accessible functor is accessible and accessibly embedded. The inverse-image full subcategory is
canonically equivalent to the strict pullback of the functor and the subcategory inclusion. When
the subcategory is replete, its inclusion is an isofibration, so the strict pullback is equivalent
to the categorical pullback. Accessibility therefore follows from accessibility of categorical
pullbacks and invariance under equivalences.

For the accessibly-embedded conclusion, a finite maximum of regular cardinals supplies a common
cardinal at which the given closure hypothesis and functor accessibility apply. The conclusion
then uses the existing inverse-image instance for filtered-colimit closure.

## References

* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, Remark 2.50.
* J. Lurie, *Higher Topos Theory*, Proposition A.2.6.5 and Corollary A.2.6.7,
  for the presentable case.
-/

@[expose] public section

namespace CategoryTheory.ObjectProperty

open CategoryTheory Limits
open TauCeti

universe w v₁ v₂ u₁ u₂

variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]

/-- The canonical functor from an inverse-image full subcategory to the corresponding strict
pullback. An object is sent to its underlying object and its image, with reflexivity as the strict
commutativity witness. -/
def toStrictCategoricalPullback (F : K ⥤ M) (P : ObjectProperty M) :
    (P.inverseImage F).FullSubcategory ⥤ StrictCategoricalPullback F P.ι where
  obj X := ⟨X.obj, ⟨F.obj X.obj, X.property⟩, rfl⟩
  map f := ⟨f.hom, P.homMk (F.map f.hom), by simp⟩
  map_id X := StrictCategoricalPullback.hom_ext rfl (P.hom_ext (by simp))
  map_comp f g := StrictCategoricalPullback.hom_ext rfl (P.hom_ext (by simp))

/-- The canonical functor from an inverse-image full subcategory to a strict pullback is full. -/
instance full_toStrictCategoricalPullback (F : K ⥤ M) (P : ObjectProperty M) :
    (toStrictCategoricalPullback F P).Full where
  map_surjective {X Y} f := by
    refine ⟨ObjectProperty.homMk f.fst, StrictCategoricalPullback.hom_ext rfl ?_⟩
    apply P.hom_ext
    -- Expose the canonical functor's action on the second component.
    change F.map f.fst = f.snd.hom
    have h := f.eq
    -- Both strict pullback equalities in the image are reflexivity.
    change F.map f.fst ≫ eqToHom (rfl : F.obj Y.obj = F.obj Y.obj) =
      eqToHom (rfl : F.obj X.obj = F.obj X.obj) ≫ f.snd.hom at h
    dsimp only [toStrictCategoricalPullback] at h ⊢
    simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h

/-- The canonical functor from an inverse-image full subcategory to a strict pullback is
faithful. -/
instance faithful_toStrictCategoricalPullback (F : K ⥤ M) (P : ObjectProperty M) :
    (toStrictCategoricalPullback F P).Faithful where
  map_injective h := (P.inverseImage F).hom_ext
    (congrArg StrictCategoricalPullback.Hom.fst h)

/-- The canonical functor from an inverse-image full subcategory to a strict pullback is
essentially surjective. The strict equality supplies the required isomorphism. -/
instance essSurj_toStrictCategoricalPullback (F : K ⥤ M) (P : ObjectProperty M) :
    (toStrictCategoricalPullback F P).EssSurj where
  mem_essImage X := by
    let Y : (P.inverseImage F).FullSubcategory :=
      ⟨X.fst, (P.prop_inverseImage_iff F X.fst).2 (by rw [X.eq]; exact X.snd.property)⟩
    refine ⟨Y, ⟨?_⟩⟩
    exact
      { hom := ⟨𝟙 X.fst, P.homMk (eqToHom X.eq), by
          -- The source strict equality is reflexivity.
          change F.map (𝟙 X.fst) ≫ eqToHom X.eq =
            eqToHom (rfl : F.obj X.fst = F.obj X.fst) ≫ eqToHom X.eq
          simp⟩
        inv := ⟨𝟙 X.fst, P.homMk (eqToHom X.eq.symm), by
          -- The target strict equality is reflexivity.
          change F.map (𝟙 X.fst) ≫ eqToHom (rfl : F.obj X.fst = F.obj X.fst) =
            eqToHom X.eq ≫ eqToHom X.eq.symm
          simp⟩
        hom_inv_id := StrictCategoricalPullback.hom_ext (by
            -- The first component is a composite of identities.
            change 𝟙 X.fst ≫ 𝟙 X.fst = 𝟙 X.fst
            simp)
          (P.hom_ext (by
            -- The second component is the equality isomorphism and its inverse.
            change eqToHom X.eq ≫ eqToHom X.eq.symm = 𝟙 (F.obj X.fst)
            simp))
        inv_hom_id := StrictCategoricalPullback.hom_ext (by
            -- The first component is a composite of identities.
            change 𝟙 X.fst ≫ 𝟙 X.fst = 𝟙 X.fst
            simp)
          (P.hom_ext (by
            -- The second component is the inverse equality isomorphism and its inverse.
            change eqToHom X.eq.symm ≫ eqToHom X.eq = 𝟙 X.snd.obj
            simp)) }

/-- The canonical functor from an inverse-image full subcategory to a strict pullback is an
equivalence. -/
instance isEquivalence_toStrictCategoricalPullback (F : K ⥤ M) (P : ObjectProperty M) :
    (toStrictCategoricalPullback F P).IsEquivalence where

/-- An inverse-image full subcategory is canonically equivalent to the strict pullback of the
functor and the subcategory inclusion. -/
noncomputable def strictCategoricalPullbackEquivalence (F : K ⥤ M) (P : ObjectProperty M) :
    (P.inverseImage F).FullSubcategory ≌ StrictCategoricalPullback F P.ι :=
  (toStrictCategoricalPullback F P).asEquivalence

/-- The inverse-image full subcategory of a replete full subcategory is equivalent to the
categorical pullback. This is the composite of the canonical strict equivalence and the
strict-to-categorical pullback equivalence for the isofibration `P.ι`. -/
noncomputable def inverseImageCategoricalPullbackEquivalence (F : K ⥤ M)
    (P : ObjectProperty M) [P.IsClosedUnderIsomorphisms] :
    (P.inverseImage F).FullSubcategory ≌ CategoricalPullback F P.ι :=
  (strictCategoricalPullbackEquivalence F P).trans
    (StrictCategoricalPullback.categoricalPullbackEquivalence F P.ι)

/-- If `F` is an accessible functor between accessible categories and `P` is replete, accessible,
and accessibly embedded as witnessed by `hP`, then `(P.inverseImage F).FullSubcategory` is
accessible. -/
theorem isAccessibleCategory_inverseImage (F : K ⥤ M) (P : ObjectProperty M)
    [P.IsClosedUnderIsomorphisms] [IsAccessibleCategory.{w} K]
    [IsAccessibleCategory.{w} M] [IsAccessibleCategory.{w} P.FullSubcategory]
    [F.IsAccessible.{w}]
    (hP : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      P.IsClosedUnderCardinalFilteredColimits κ) :
    IsAccessibleCategory.{w} (P.inverseImage F).FullSubcategory := by
  obtain ⟨κP, hκP, hPκ⟩ := hP
  obtain ⟨κM, hκM, hM⟩ := IsAccessibleCategory.exists_cardinal.{w} M
  let _ : Fact κP.IsRegular := hκP
  let _ : Fact κM.IsRegular := hκM
  let _ : P.IsClosedUnderCardinalFilteredColimits κP := hPκ
  let _ : IsCardinalAccessibleCategory M κM := hM
  let κι := κP ⊔ κM
  let _ : Fact κι.IsRegular := ⟨iteInduction (fun _ ↦ Fact.out) (fun _ ↦ Fact.out)⟩
  let _ : P.IsClosedUnderCardinalFilteredColimits κι := {
    isCardinalClosedUnderColimitsOfShape' J _ _ := by
      have := IsCardinalFiltered.of_le J (show κP ≤ κι from le_max_left _ _)
      exact IsClosedUnderCardinalFilteredColimits.isCardinalClosedUnderColimitsOfShape'
        P κP J }
  let _ : HasCardinalFilteredColimits M κι :=
    HasCardinalFilteredColimits.of_le (show κM ≤ κι from le_max_right _ _)
  let _ : P.ι.IsAccessible.{w} := P.ι.isAccessible_of_isCardinalAccessible κι
  let _ : IsAccessibleCategory.{w} (CategoricalPullback F P.ι) :=
    CategoricalPullbackAccessible.isAccessibleCategory_categoricalPullback F P.ι
  exact (inverseImageCategoricalPullbackEquivalence F P).symm.isAccessibleCategory

/-- If `F` is an accessible functor between accessible categories and `P` is replete, accessible,
and accessibly embedded as witnessed by `hP`, then its inverse image is accessible and accessibly
embedded. The second component is the usual existential regular-cardinal formulation of accessible
embedding. -/
theorem isAccessible_inverseImage (F : K ⥤ M) (P : ObjectProperty M)
    [P.IsClosedUnderIsomorphisms] [IsAccessibleCategory.{w} K]
    [IsAccessibleCategory.{w} M] [IsAccessibleCategory.{w} P.FullSubcategory]
    [F.IsAccessible.{w}]
    (hP : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      P.IsClosedUnderCardinalFilteredColimits κ) :
    IsAccessibleCategory.{w} (P.inverseImage F).FullSubcategory ∧
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
        (P.inverseImage F).IsClosedUnderCardinalFilteredColimits κ := by
  refine ⟨isAccessibleCategory_inverseImage F P hP, ?_⟩
  obtain ⟨κP, hκP, hPκ⟩ := hP
  obtain ⟨κF, hκF, hFκ⟩ := Functor.IsAccessible.exists_cardinal F
  let _ : Fact κP.IsRegular := hκP
  let _ : Fact κF.IsRegular := hκF
  let _ : P.IsClosedUnderCardinalFilteredColimits κP := hPκ
  let _ : F.IsCardinalAccessible κF := hFκ
  let κ := κP ⊔ κF
  let _ : Fact κ.IsRegular := ⟨iteInduction (fun _ ↦ Fact.out) (fun _ ↦ Fact.out)⟩
  let _ : P.IsClosedUnderCardinalFilteredColimits κ := {
    isCardinalClosedUnderColimitsOfShape' J _ _ := by
      have := IsCardinalFiltered.of_le J (show κP ≤ κ from le_max_left _ _)
      exact IsClosedUnderCardinalFilteredColimits.isCardinalClosedUnderColimitsOfShape'
        P κP J }
  let _ : F.IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_of_le F (show κF ≤ κ from le_max_right _ _)
  exact ⟨κ, inferInstance, inferInstance⟩

end CategoryTheory.ObjectProperty
