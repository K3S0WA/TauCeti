/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.AccessiblePreimage
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice

import TauCeti.CategoryTheory.Presentable.Pi
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas

/-!
# Accessible intersections of full subcategories

A family `P : ι → ObjectProperty C` determines a componentwise property `ObjectProperty.pi P` on
the product category `ι → C`. Its full subcategory is equivalent to the product of the full
subcategories of the components. The infimum of the family is its inverse image along the diagonal.

For a small family of accessible full subcategories which are accessibly embedded in an accessible
category, a common regular cardinal makes the product and diagonal accessible. The accessible
preimage theorem therefore shows that the infimum is accessible and accessibly embedded.

## Main declarations

* `CategoryTheory.ObjectProperty.piFullSubcategoryEquivalence`: the product model of the
  componentwise full subcategory.
* `CategoryTheory.ObjectProperty.iInf_eq_inverseImage_pi`: the infimum as a diagonal preimage.
* `CategoryTheory.ObjectProperty.isAccessibleCategory_iInf_and_isClosedUnderCardinalFilteredColimits`:
  accessibility and accessible embedding of a small intersection.
* `CategoryTheory.ObjectProperty.typeTopIntersection_accessible_and_closed`: a concrete
  two-component instantiation on types.

## References

* L. Positselski, *Notes on limits of accessible categories*, §6.2.
-/

@[expose] public section

namespace CategoryTheory.ObjectProperty

open CategoryTheory Limits

universe w v u t

variable {C : Type u} [Category.{v} C] {ι : Type t}

/-- The componentwise object property on the product of copies of a category. -/
def pi (P : ι → ObjectProperty C) : ObjectProperty (ι → C) :=
  fun X => ∀ i, P i (X i)

@[simp] lemma prop_pi_iff (P : ι → ObjectProperty C) (X : ι → C) :
    pi P X ↔ ∀ i, P i (X i) := Iff.rfl

/-- The canonical functor from the product of full subcategories. -/
def toPiFullSubcategory (P : ι → ObjectProperty C) :
    (∀ i, (P i).FullSubcategory) ⥤ (pi P).FullSubcategory where
  obj X := ⟨fun i => (X i).obj, fun i => (X i).property⟩
  map f := homMk (fun i => (f i).hom)

/-- The canonical functor to the product of full subcategories. -/
def ofPiFullSubcategory (P : ι → ObjectProperty C) :
    (pi P).FullSubcategory ⥤ ∀ i, (P i).FullSubcategory where
  obj X i := ⟨X.obj i, (prop_pi_iff P _).1 X.property i⟩
  map f i := homMk (f.hom i)

/-- The componentwise full subcategory is the product of the component full subcategories. -/
def piFullSubcategoryEquivalence (P : ι → ObjectProperty C) :
    (∀ i, (P i).FullSubcategory) ≌ (pi P).FullSubcategory where
  functor := toPiFullSubcategory P
  inverse := ofPiFullSubcategory P
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp := by
    intro X
    apply ObjectProperty.hom_ext
    simp [toPiFullSubcategory, ofPiFullSubcategory]

/-- The infimum of a family is the componentwise property pulled back along the diagonal. -/
lemma iInf_eq_inverseImage_pi (P : ι → ObjectProperty C) :
    (⨅ i, P i) = (pi P).inverseImage (Functor.pi' fun _ : ι => 𝟭 C) := by
  ext X
  simp only [iInf_apply, iInf_Prop_eq, prop_pi_iff, prop_inverseImage_iff,
    Functor.pi'_obj, Functor.id_obj]

private lemma isClosedUnderCardinalFilteredColimits_of_le (P : ObjectProperty C)
    {κ κ' : Cardinal.{w}} [Fact κ.IsRegular] [Fact κ'.IsRegular]
    [P.IsClosedUnderCardinalFilteredColimits κ] (h : κ ≤ κ') :
    P.IsClosedUnderCardinalFilteredColimits κ' where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    have := IsCardinalFiltered.of_le J h
    exact IsClosedUnderCardinalFilteredColimits.isCardinalClosedUnderColimitsOfShape' P κ J

private lemma isClosedUnderCardinalFilteredColimits_pi (P : ι → ObjectProperty C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasCardinalFilteredColimits C κ]
    [∀ i, (P i).IsClosedUnderCardinalFilteredColimits κ] :
    (pi P).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    let _ : ∀ _ : ι, HasColimitsOfShape J C := fun _ =>
      HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    let _ (i : ι) :=
      IsClosedUnderCardinalFilteredColimits.isCardinalClosedUnderColimitsOfShape (P i) κ J
    refine ⟨?_⟩
    rintro X ⟨p⟩
    exact (prop_pi_iff P X).2 (fun i => (P i).prop_of_isColimit
      (Pi.isColimitComponentCocone p.cocone p.isColimit i)
      (fun j => (prop_pi_iff P _).1 (p.prop_diag_obj j) i))

private lemma exists_common_cardinal (P : ι → ObjectProperty C) [Small.{w} ι]
    [IsAccessibleCategory.{w} C]
    [∀ i, IsAccessibleCategory.{w} (P i).FullSubcategory]
    (hP : ∀ i, ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      (P i).IsClosedUnderCardinalFilteredColimits κ) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), HasCardinalLT ι κ ∧
      IsCardinalAccessibleCategory C κ ∧
      (∀ i, IsCardinalAccessibleCategory (P i).FullSubcategory κ) ∧
      ∀ i, (P i).IsClosedUnderCardinalFilteredColimits κ := by
  obtain ⟨κC, _, hC⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  choose κA _ hA using fun i => IsAccessibleCategory.exists_cardinal.{w} (P i).FullSubcategory
  choose κE _ hE using hP
  choose μ _ hAμ hEμ using fun i => Cardinal.SharplyLT.exists_of_pair (κA i) (κE i)
  obtain ⟨κ₁, _, hμ⟩ := Cardinal.SharplyLT.exists_of_small μ
  obtain ⟨κI, hκI, hI⟩ := HasCardinalLT.exists_regular_cardinal.{w} ι
  let _ : Fact κI.IsRegular := ⟨hκI⟩
  obtain ⟨κ, _, hκ₁, hκC, hκI'⟩ := Cardinal.SharplyLT.exists_of_triple κ₁ κC κI
  refine ⟨κ, inferInstance, HasCardinalLT.of_le hI hκI'.le,
    hκC.isCardinalAccessibleCategory C, fun i => ?_, fun i => ?_⟩
  · let _ : IsCardinalAccessibleCategory (P i).FullSubcategory (κA i) := hA i
    exact ((hAμ i).trans (hμ i)).trans hκ₁ |>.isCardinalAccessibleCategory _
  · let _ : (P i).IsClosedUnderCardinalFilteredColimits (κE i) := hE i
    exact isClosedUnderCardinalFilteredColimits_of_le (P i)
      ((hEμ i).le.trans ((hμ i).le.trans hκ₁.le))

/-- A small intersection of accessible, accessibly embedded full subcategories of an accessible
category is accessible and accessibly embedded. -/
theorem isAccessibleCategory_iInf_and_isClosedUnderCardinalFilteredColimits
    (P : ι → ObjectProperty C) [Small.{w} ι] [IsAccessibleCategory.{w} C]
    [∀ i, IsAccessibleCategory.{w} (P i).FullSubcategory]
    (hP : ∀ i, ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      (P i).IsClosedUnderCardinalFilteredColimits κ) :
    IsAccessibleCategory.{w} (⨅ i, P i).FullSubcategory ∧
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
        (⨅ i, P i).IsClosedUnderCardinalFilteredColimits κ := by
  obtain ⟨κ, _, hI, hC, hA, hE⟩ := exists_common_cardinal P hP
  let _ : IsCardinalAccessibleCategory C κ := hC
  let _ (i : ι) : IsCardinalAccessibleCategory (P i).FullSubcategory κ := hA i
  let _ (i : ι) : (P i).IsClosedUnderCardinalFilteredColimits κ := hE i
  let _ : IsCardinalAccessibleCategory (∀ _ : ι, C) κ := isCardinalAccessibleCategory_pi hI
  let _ : IsCardinalAccessibleCategory (∀ i, (P i).FullSubcategory) κ :=
    isCardinalAccessibleCategory_pi hI
  let _ : IsCardinalAccessibleCategory (pi P).FullSubcategory κ :=
    (piFullSubcategoryEquivalence P).isCardinalAccessibleCategory κ
  let _ : IsAccessibleCategory.{w} (∀ _ : ι, C) := ⟨κ, inferInstance, inferInstance⟩
  let _ : IsAccessibleCategory.{w} (pi P).FullSubcategory := ⟨κ, inferInstance, inferInstance⟩
  let _ : (pi P).IsClosedUnderCardinalFilteredColimits κ :=
    isClosedUnderCardinalFilteredColimits_pi P κ
  let _ : (pi P).IsClosedUnderIsomorphisms :=
    IsClosedUnderCardinalFilteredColimits.isClosedUnderIsomorphisms (pi P) κ
  let Δ := Functor.pi' fun _ : ι => 𝟭 C
  let _ : Δ.IsCardinalAccessible κ := Functor.isCardinalAccessible_pi' _ κ
  let _ : Δ.IsAccessible.{w} := Δ.isAccessible_of_isCardinalAccessible κ
  have hκ : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      (pi P).IsClosedUnderCardinalFilteredColimits κ := ⟨κ, inferInstance, inferInstance⟩
  rw [iInf_eq_inverseImage_pi]
  exact ⟨isAccessibleCategory_inverseImage _ _ hκ,
    exists_isClosedUnderCardinalFilteredColimits_inverseImage _ _ hκ⟩

/-- The constant two-component family of all types. -/
def typeTopFamily : Fin 2 → ObjectProperty Type := fun _ => ⊤

/-- Membership in the concrete two-component intersection is the exact componentwise predicate. -/
lemma typeTopFamily_iInf_iff (X : Type) :
    (⨅ i, typeTopFamily i) X ↔ ∀ _ : Fin 2, True := by
  simp [typeTopFamily]

/-- The singleton type belongs to the concrete two-component intersection. -/
def typeTopIntersectionObject : (⨅ i, typeTopFamily i).FullSubcategory :=
  ⟨PUnit, by simp [typeTopFamily]⟩

/-- The concrete two-component intersection on types is accessible and accessibly embedded. -/
theorem typeTopIntersection_accessible_and_closed :
    IsAccessibleCategory.{0} (⨅ i, typeTopFamily i).FullSubcategory ∧
      ∃ (κ : Cardinal.{0}) (_ : Fact κ.IsRegular),
        (⨅ i, typeTopFamily i).IsClosedUnderCardinalFilteredColimits κ := by
  let topAcc : IsAccessibleCategory.{0} (⊤ : ObjectProperty Type).FullSubcategory :=
    (topEquivalence (C := Type)).symm.isAccessibleCategory
  let topClosed : (⊤ : ObjectProperty Type).IsClosedUnderCardinalFilteredColimits
      Cardinal.aleph0 :=
    { isCardinalClosedUnderColimitsOfShape' := fun _J _ _ => inferInstance }
  let _ (i : Fin 2) : IsAccessibleCategory.{0} (typeTopFamily i).FullSubcategory := by
    -- This change also unfolds the property parameter of the induced category instance.
    change IsAccessibleCategory.{0} (⊤ : ObjectProperty Type).FullSubcategory
    exact topAcc
  exact isAccessibleCategory_iInf_and_isClosedUnderCardinalFilteredColimits typeTopFamily
    (fun i => ⟨Cardinal.aleph0, inferInstance, by
      -- This change unfolds the family in the closure predicate itself.
      change (typeTopFamily i).IsClosedUnderCardinalFilteredColimits Cardinal.aleph0
      exact topClosed⟩)

end CategoryTheory.ObjectProperty
