/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.AccessibleLimits
public import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits

import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
/-!
# Accessible inverse images of full subcategories

For an accessible functor `F : K ⥤ M` and a full subcategory `P` of `M`, the inverse image
`P.inverseImage F` is equivalent to the categorical pullback of `F` and `P.ι`. The forward
functor uses the identity isomorphism. The inverse functor uses closure of `P` under
isomorphisms to transport membership along the categorical-pullback isomorphism.

If `P` is closed under isomorphisms, accessible, and closed under filtered colimits for some
regular cardinal, then its inverse image by an accessible functor is accessible and has the
same filtered-colimit closure property. The proof chooses a common regular cardinal for the
functor, the subcategory, and the ambient category, then transports accessibility through the
equivalence. Filtered-colimit closure is supplied by the existing inverse-image instance.

## Main declarations

* `CategoryTheory.ObjectProperty.inverseImageCategoricalPullbackEquivalence`: the direct
  equivalence with the categorical pullback.
* `CategoryTheory.ObjectProperty.isAccessibleCategory_inverseImage`: accessibility of the
  inverse-image full subcategory, with no chosen cardinal in the statement.
* `CategoryTheory.ObjectProperty.exists_isClosedUnderCardinalFilteredColimits_inverseImage`:
  the existential accessible-embedding conclusion, also with no chosen cardinal.
* `isAccessibleCategory_inverseImage_and_isClosedUnderCardinalFilteredColimits`: accessibility
  together with the existential accessible-embedding conclusion.

## References

* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, Remark 2.50.
* J. Lurie, *Higher Topos Theory*, Proposition A.2.6.5 and Corollary A.2.6.7.
-/

@[expose] public section

namespace CategoryTheory.ObjectProperty

open CategoryTheory Limits

universe w v₁ v₂ u₁ u₂

variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]

/-- The canonical functor from an inverse-image full subcategory to a categorical pullback. -/
@[implicit_reducible]
def toCategoricalPullback (P : ObjectProperty M) (F : K ⥤ M) :
    (P.inverseImage F).FullSubcategory ⥤ CategoricalPullback F P.ι where
  obj X :=
    { fst := X.obj
      snd := ⟨F.obj X.obj, X.property⟩
      iso := Iso.refl _ }
  map f :=
    { fst := f.hom
      snd := ObjectProperty.homMk (F.map f.hom) }
  map_id _ := CategoricalPullback.hom_ext rfl
    (ObjectProperty.hom_ext _ (F.map_id _))
  map_comp f g := CategoricalPullback.hom_ext rfl
    (ObjectProperty.hom_ext _ (F.map_comp f.hom g.hom))

/-- The inverse functor, using closure of `P` under isomorphisms. -/
@[implicit_reducible]
def ofCategoricalPullback (P : ObjectProperty M) [P.IsClosedUnderIsomorphisms]
    (F : K ⥤ M) : CategoricalPullback F P.ι ⥤ (P.inverseImage F).FullSubcategory where
  obj X := ⟨X.fst, P.prop_of_iso X.iso.symm X.snd.property⟩
  map f := ObjectProperty.homMk f.fst

/-- An inverse-image full subcategory is equivalent to the corresponding categorical pullback. -/
def inverseImageCategoricalPullbackEquivalence (P : ObjectProperty M)
    [P.IsClosedUnderIsomorphisms] (F : K ⥤ M) :
    (P.inverseImage F).FullSubcategory ≌ CategoricalPullback F P.ι where
  functor := P.toCategoricalPullback F
  inverse := P.ofCategoricalPullback F
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    simp [toCategoricalPullback, ofCategoricalPullback])
  counitIso := NatIso.ofComponents
    (fun X => CategoricalPullback.mkIso
      (x := (P.toCategoricalPullback F).obj ((P.ofCategoricalPullback F).obj X))
      (y := X) (Iso.refl X.fst) (P.isoMk X.iso) (by
        simp only [ι_obj, Iso.refl_hom, isoMk_hom, ι_map, homMk_hom,
          Iso.cancel_iso_hom_right]
        exact F.map_id X.fst)) (by
      intro X Y f
      apply CategoricalPullback.hom_ext
      · simp [toCategoricalPullback, ofCategoricalPullback]
      · apply ObjectProperty.hom_ext
        exact f.w)
  functor_unitIso_comp X := by
    apply CategoricalPullback.hom_ext
    · simp [toCategoricalPullback, ofCategoricalPullback]
    · apply ObjectProperty.hom_ext
      simp [toCategoricalPullback, ofCategoricalPullback]

private lemma isClosedUnderCardinalFilteredColimits_of_le (P : ObjectProperty M)
    {κ κ' : Cardinal.{w}} [Fact κ.IsRegular] [Fact κ'.IsRegular]
    [P.IsClosedUnderCardinalFilteredColimits κ] (h : κ ≤ κ') :
    P.IsClosedUnderCardinalFilteredColimits κ' where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    have := IsCardinalFiltered.of_le J h
    exact IsClosedUnderCardinalFilteredColimits.isCardinalClosedUnderColimitsOfShape' P κ J

private lemma exists_common_cardinal (P : ObjectProperty M) (F : K ⥤ M)
    [F.IsAccessible.{w}] (hP : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      P.IsClosedUnderCardinalFilteredColimits κ) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      F.IsCardinalAccessible κ ∧ P.IsClosedUnderCardinalFilteredColimits κ := by
  obtain ⟨κF, _, hF⟩ := Functor.IsAccessible.exists_cardinal (F := F)
  obtain ⟨κP, _, hP⟩ := hP
  obtain ⟨κ, _, hFκ, hPκ⟩ := Cardinal.SharplyLT.exists_of_pair κF κP
  let _ : F.IsCardinalAccessible κF := hF
  let _ : P.IsClosedUnderCardinalFilteredColimits κP := hP
  let _ : F.IsCardinalAccessible κ := F.isCardinalAccessible_of_le hFκ.le
  let _ : P.IsClosedUnderCardinalFilteredColimits κ :=
    isClosedUnderCardinalFilteredColimits_of_le P hPκ.le
  exact ⟨κ, inferInstance, inferInstance, inferInstance⟩

private lemma exists_common_cardinal_with_ι (P : ObjectProperty M) (F : K ⥤ M)
    [IsAccessibleCategory.{w} M] [F.IsAccessible.{w}]
    (hP : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      P.IsClosedUnderCardinalFilteredColimits κ) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      F.IsCardinalAccessible κ ∧ P.IsClosedUnderCardinalFilteredColimits κ ∧
        P.ι.IsCardinalAccessible κ := by
  obtain ⟨κF, _, hF⟩ := Functor.IsAccessible.exists_cardinal (F := F)
  obtain ⟨κP, _, hP⟩ := hP
  obtain ⟨κM, _, hM⟩ := IsAccessibleCategory.exists_cardinal.{w} M
  obtain ⟨κ, _, hFκ, hPκ, hMκ⟩ := Cardinal.SharplyLT.exists_of_triple κF κP κM
  let _ : F.IsCardinalAccessible κF := hF
  let _ : P.IsClosedUnderCardinalFilteredColimits κP := hP
  let _ : IsCardinalAccessibleCategory M κM := hM
  let _ : F.IsCardinalAccessible κ := F.isCardinalAccessible_of_le hFκ.le
  let _ : HasCardinalFilteredColimits M κ := HasCardinalFilteredColimits.of_le hMκ.le
  let _ : P.IsClosedUnderCardinalFilteredColimits κ :=
    isClosedUnderCardinalFilteredColimits_of_le P hPκ.le
  let _ : P.ι.IsCardinalAccessible κ := inferInstance
  exact ⟨κ, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Inverse images of accessible accessibly embedded full subcategories are accessible. -/
theorem isAccessibleCategory_inverseImage (P : ObjectProperty M) (F : K ⥤ M)
    [IsAccessibleCategory.{w} K] [IsAccessibleCategory.{w} M] [F.IsAccessible.{w}]
    [P.IsClosedUnderIsomorphisms] [IsAccessibleCategory.{w} P.FullSubcategory]
    (hP : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      P.IsClosedUnderCardinalFilteredColimits κ) :
    IsAccessibleCategory.{w} (P.inverseImage F).FullSubcategory := by
  obtain ⟨κ, _, hF, hP, hι⟩ := exists_common_cardinal_with_ι P F hP
  let _ : F.IsCardinalAccessible κ := hF
  let _ : P.IsClosedUnderCardinalFilteredColimits κ := hP
  let _ : P.ι.IsCardinalAccessible κ := hι
  let _ : P.ι.IsAccessible.{w} := P.ι.isAccessible_of_isCardinalAccessible κ
  have := CategoricalPullbackAccessible.isAccessibleCategory_categoricalPullback F P.ι
  exact (P.inverseImageCategoricalPullbackEquivalence F).symm.isAccessibleCategory

/-- Inverse images of accessible accessibly embedded full subcategories are accessibly embedded. -/
theorem exists_isClosedUnderCardinalFilteredColimits_inverseImage
    (P : ObjectProperty M) (F : K ⥤ M)
    [F.IsAccessible.{w}] (hP : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      P.IsClosedUnderCardinalFilteredColimits κ) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      (P.inverseImage F).IsClosedUnderCardinalFilteredColimits κ := by
  obtain ⟨κ, _, hF, hPκ⟩ := exists_common_cardinal P F hP
  let _ : F.IsCardinalAccessible κ := hF
  let _ : P.IsClosedUnderCardinalFilteredColimits κ := hPκ
  exact ⟨κ, inferInstance, inferInstance⟩

/-- Inverse images of accessible accessibly embedded full subcategories are accessible and
accessibly embedded. -/
theorem isAccessibleCategory_inverseImage_and_isClosedUnderCardinalFilteredColimits
    (P : ObjectProperty M) (F : K ⥤ M)
    [IsAccessibleCategory.{w} K] [IsAccessibleCategory.{w} M] [F.IsAccessible.{w}]
    [P.IsClosedUnderIsomorphisms] [IsAccessibleCategory.{w} P.FullSubcategory]
    (hP : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      P.IsClosedUnderCardinalFilteredColimits κ) :
    IsAccessibleCategory.{w} (P.inverseImage F).FullSubcategory ∧
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
        (P.inverseImage F).IsClosedUnderCardinalFilteredColimits κ :=
  ⟨isAccessibleCategory_inverseImage P F hP,
    exists_isClosedUnderCardinalFilteredColimits_inverseImage P F hP⟩

end CategoryTheory.ObjectProperty
