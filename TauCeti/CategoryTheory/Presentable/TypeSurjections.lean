/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.FilteredGeneration
public import TauCeti.CategoryTheory.MorphismProperty.FilteredLifting
public import TauCeti.CategoryTheory.MorphismProperty.FilteredColimits
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.EpiMono

/-!
# Surjective arrows of types

Surjections form a replete full subcategory of the arrow category of types. Surjectivity is
exactly the right lifting property against the inclusion of the empty type into a singleton.
Consequently, filtered colimits of surjections are computed by the underlying filtered colimits
of types. The right-lifting presentation theorem refines a presentable-arrow presentation so
that every stage is again surjective. This supplies a small filtered generator and proves that
the full subcategory is accessible and accessibly embedded.

## References

* L. Positselski, *Notes on limits of accessible categories*, §6.2.
-/

public section

universe w

namespace CategoryTheory.Types

/-- The inclusion of the empty type into a singleton type. -/
def emptyToPUnit : PEmpty.{w + 1} ⟶ PUnit.{w + 1} :=
  ↾fun x ↦ PEmpty.elim x

end CategoryTheory.Types

namespace CategoryTheory.ObjectProperty

open CategoryTheory Limits


/-- The property of arrows of types whose underlying function is surjective. -/
def typeSurjections : ObjectProperty (Arrow (Type w)) :=
  fun f ↦ Function.Surjective f.hom

@[simp]
lemma typeSurjections_iff (f : Arrow (Type w)) :
    typeSurjections f ↔ Function.Surjective f.hom :=
  Iff.rfl

/-- Surjectivity of a function between types is equivalent to being a split epimorphism. -/
lemma typeSurjections_iff_isSplitEpi (f : Arrow (Type w)) :
    typeSurjections.{w} f ↔ IsSplitEpi f.hom :=
  (typeSurjections_iff f).trans (isSplitEpi_iff_surjective f.hom).symm

/-- The surjections are the arrow object property of the split epimorphisms. -/
lemma typeSurjections_eq_splitEpimorphisms_objectPropertyArrow :
    typeSurjections.{w} =
      (MorphismProperty.splitEpimorphisms (Type w)).objectPropertyArrow := by
  ext f
  exact (typeSurjections_iff_isSplitEpi f).trans
    (MorphismProperty.objectPropertyArrow_iff f).symm

/-- Right lifting against the empty-to-singleton map is equivalent to surjectivity. -/
lemma single_emptyToPUnit_rlp_iff_surjective {X Y : Type w} (f : X ⟶ Y) :
    (MorphismProperty.single Types.emptyToPUnit.{w}).rlp f ↔ Function.Surjective f := by
  rw [MorphismProperty.rlp_ofHoms_iff_hasLiftingProperty Unit]
  constructor
  · intro hf y
    let sq : Arrow.mk Types.emptyToPUnit.{w} ⟶ Arrow.mk f :=
      Arrow.homMk (↾fun x ↦ PEmpty.elim x) (↾fun _ ↦ y) (by
        ext x
        exact PEmpty.elim x)
    obtain ⟨d⟩ := (Arrow.hasLiftingProperty_iff _ _).1 hf sq
    exact ⟨d.l PUnit.unit, ConcreteCategory.congr_hom d.fac_right PUnit.unit⟩
  · intro hf
    obtain ⟨s, hs⟩ := hf.hasRightInverse
    let s' : Y ⟶ X := ↾s
    rw [Arrow.hasLiftingProperty_iff]
    intro sq
    exact ⟨{
      l := sq.right ≫ s'
      fac_left := by
        ext x
        exact PEmpty.elim x
      fac_right := by
        apply ConcreteCategory.hom_ext
        intro y
        exact hs (sq.right y) }⟩

/-- The surjections are the arrow object property of the empty-to-singleton right class. -/
lemma typeSurjections_eq_single_emptyToPUnit_rlp_objectPropertyArrow :
    typeSurjections.{w} =
      (MorphismProperty.single Types.emptyToPUnit.{w}).rlp.objectPropertyArrow := by
  ext f
  exact (typeSurjections_iff f).trans <|
    (single_emptyToPUnit_rlp_iff_surjective f.hom).symm.trans
      (MorphismProperty.objectPropertyArrow_iff f).symm

lemma typeSurjections_iff_single_emptyToPUnit_rlp (f : Arrow (Type w)) :
    typeSurjections.{w} f ↔
      (MorphismProperty.single Types.emptyToPUnit.{w}).rlp f.hom := by
  rw [typeSurjections_eq_single_emptyToPUnit_rlp_objectPropertyArrow]
  exact MorphismProperty.objectPropertyArrow_iff f

/-- The full subcategory of surjective arrows is replete. -/
instance isClosedUnderIsomorphisms_typeSurjections :
    typeSurjections.{w}.IsClosedUnderIsomorphisms := by
  rw [typeSurjections_eq_single_emptyToPUnit_rlp_objectPropertyArrow]
  infer_instance

private lemma isFinitelyPresentable_left_single_emptyToPUnit
    (f : (MorphismProperty.single Types.emptyToPUnit.{w}).toSet) :
    IsCardinalPresentable f.val.left Cardinal.aleph0.{w} := by
  rcases f with ⟨⟨X, Y, g⟩, ⟨_i⟩⟩
  exact (Types.isCardinalPresentable_iff Cardinal.aleph0.{w}).2
    (hasCardinalLT_of_finite _ _ le_rfl)

private lemma isFinitelyPresentable_right_single_emptyToPUnit
    (f : (MorphismProperty.single Types.emptyToPUnit.{w}).toSet) :
    IsCardinalPresentable f.val.right Cardinal.aleph0.{w} := by
  rcases f with ⟨⟨X, Y, g⟩, ⟨_i⟩⟩
  exact (Types.isCardinalPresentable_iff Cardinal.aleph0.{w}).2
    (hasCardinalLT_of_finite _ _ le_rfl)

private lemma isStableUnderFilteredColimits_single_emptyToPUnit_rlp :
    MorphismProperty.IsStableUnderFilteredColimits.{w, w}
      (MorphismProperty.single Types.emptyToPUnit.{w}).rlp := by
  let _ (i : (MorphismProperty.single Types.emptyToPUnit.{w}).toSet) :=
    isFinitelyPresentable_left_single_emptyToPUnit i
  let _ (i : (MorphismProperty.single Types.emptyToPUnit.{w}).toSet) :=
    isFinitelyPresentable_right_single_emptyToPUnit i
  refine ⟨fun J _ _ ↦ ?_⟩
  let _ : IsCardinalFiltered J (Cardinal.aleph0 : Cardinal.{w}) :=
    (isCardinalFiltered_aleph0_iff J).2 inferInstance
  rw [MorphismProperty.isStableUnderColimitsOfShape_iff_colimitsOfShape_le]
  rintro _ _ g ⟨X, Y, c₁, c₂, hc₁, hc₂, f, hf⟩
  intro A B i hi
  let _ : IsCardinalPresentable (Arrow.mk i).left (Cardinal.aleph0 : Cardinal.{w}) :=
    isFinitelyPresentable_left_single_emptyToPUnit ⟨Arrow.mk i, hi⟩
  let _ : IsCardinalPresentable (Arrow.mk i).right (Cardinal.aleph0 : Cardinal.{w}) :=
    isFinitelyPresentable_right_single_emptyToPUnit ⟨Arrow.mk i, hi⟩
  rw [Arrow.hasLiftingProperty_iff]
  intro sq
  obtain ⟨j, l, r, hl, hr, sq'⟩ := IsCardinalPresentable.exists_commSq_of_isColimit
    (Cardinal.aleph0 : Cardinal.{w}) f hc₁ hc₂ _ (by cat_disch) (CommSq.of_arrow sq)
  let sqj : Arrow.mk i ⟶ Arrow.mk (f.app j) := Arrow.homMk l r sq'.w.symm
  obtain ⟨d⟩ := (Arrow.hasLiftingProperty_iff _ _).1 (hf j i hi) sqj
  exact ⟨{
    l := d.l ≫ c₁.ι.app j
    fac_left := by rw [← Category.assoc, d.fac_left]; exact hl
    fac_right := by
      rw [Category.assoc, show c₁.ι.app j ≫ _ = f.app j ≫ c₂.ι.app j by cat_disch,
        ← Category.assoc, show d.l ≫ f.app j = r from d.fac_right]
      exact hr }⟩

/-- Surjective arrows are closed under ordinary filtered colimits. -/
instance isClosedUnderCardinalFilteredColimits_typeSurjections :
    typeSurjections.{w}.IsClosedUnderCardinalFilteredColimits
      (Cardinal.aleph0 : Cardinal.{w}) := by
  rw [typeSurjections_eq_single_emptyToPUnit_rlp_objectPropertyArrow]
  exact (MorphismProperty.isClosedUnderCardinalFilteredColimits_objectPropertyArrow_aleph0_iff
    _).2 isStableUnderFilteredColimits_single_emptyToPUnit_rlp

private lemma hasCardinalLT_single_emptyToPUnit_liftingSquare
    {κ : Cardinal.{w}} [Fact κ.IsRegular] {X : Arrow (Type w)}
    [IsCardinalPresentable X κ] :
    HasCardinalLT (MorphismProperty.LiftingSquare
      (MorphismProperty.single Types.emptyToPUnit.{w}) X) κ := by
  apply MorphismProperty.hasCardinalLT_liftingSquare
  · exact MorphismProperty.hasCardinalLT_ofHoms _
      (hasCardinalLT_of_finite Unit κ (Fact.out : κ.IsRegular).aleph0_le)
  · have hX : HasCardinalLT X.right κ :=
      (Types.isCardinalPresentable_iff κ).1 inferInstance
    rintro ⟨⟨A, B, i⟩, ⟨j⟩⟩
    constructor
    · exact (hasCardinalLT_iff_of_equiv
        (TypeCat.homEquiv.trans (Equiv.pemptyArrowEquivPUnit _)) κ).2
        (hasCardinalLT_of_finite PUnit.{w + 1} κ (Fact.out : κ.IsRegular).aleph0_le)
    · exact (hasCardinalLT_iff_of_equiv
        (TypeCat.homEquiv.trans (Equiv.funUnique _ _)) κ).2 hX

private lemma exists_typeSurjections_presentation
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (h : Cardinal.SharplyLT (Cardinal.aleph0 : Cardinal.{w}) κ)
    (X : Arrow (Type w)) (hX : typeSurjections X) :
    ∃ (J : Type w) (_ : PartialOrder J) (_ : IsCardinalFiltered J κ)
      (p : ColimitPresentation J X), ∀ j,
        typeSurjections (p.diag.obj j) ∧ IsCardinalPresentable (p.diag.obj j) κ := by
  let _ : IsCardinalAccessibleCategory (Type w) κ := h.isCardinalAccessibleCategory _
  let _ (i : (MorphismProperty.single Types.emptyToPUnit.{w}).toSet) :=
    isFinitelyPresentable_left_single_emptyToPUnit i
  let _ (i : (MorphismProperty.single Types.emptyToPUnit.{w}).toSet) :=
    isFinitelyPresentable_right_single_emptyToPUnit i
  obtain ⟨J₀, _, _, ⟨p₀⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable (Arrow (Type w)) κ).exists_colimitsOfShape X
  obtain ⟨J, _, hJ, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ κ
  let p : ColimitPresentation J X := p₀.toColimitPresentation.reindex F
  let _ (j : J) : IsCardinalPresentable (p.diag.obj j) κ := p₀.prop_diag_obj (F.obj j)
  have hSq : ∀ j, HasCardinalLT (MorphismProperty.LiftingSquare
      (MorphismProperty.single Types.emptyToPUnit.{w}) (p.diag.obj j)) κ :=
    fun _ ↦ hasCardinalLT_single_emptyToPUnit_liftingSquare
  have hf : (MorphismProperty.single Types.emptyToPUnit.{w}).rlp X.hom :=
    (typeSurjections_iff_single_emptyToPUnit_rlp X).1 hX
  let q := FilteredSubsetPresentation.closedPresentation p h
    (MorphismProperty.nextLift p h hf hSq)
  refine ⟨_, inferInstance, MorphismProperty.isCardinalFiltered_rlpIndex p h hf hSq,
    q, fun j ↦ ⟨?_, ?_⟩⟩
  · exact (typeSurjections_iff_single_emptyToPUnit_rlp _).2
      (MorphismProperty.rlp_closedPresentation p h hf hSq j)
  · exact MorphismProperty.isCardinalPresentable_rlp_closedPresentation p h hf hSq j

private lemma hasSmallFilteredGenerator_typeSurjections :
    typeSurjections.{w}.HasSmallFilteredGenerator.{w} := by
  let κ := Order.succ ((2 : Cardinal.{w}) ^ (Cardinal.aleph0 : Cardinal.{w}))
  let _ : Fact κ.IsRegular :=
    ⟨Cardinal.isRegular_succ (Cardinal.cantor _).le⟩
  have h : Cardinal.SharplyLT (Cardinal.aleph0 : Cardinal.{w}) κ :=
    Cardinal.SharplyLT.succ_two_pow_of_le le_rfl le_rfl
  let _ : IsCardinalAccessibleCategory (Type w) κ := h.isCardinalAccessibleCategory _
  have hsmall : ObjectProperty.EssentiallySmall.{w}
      (typeSurjections.{w} ⊓ isCardinalPresentable (Arrow (Type w)) κ) :=
    .of_le inf_le_right
  refine ⟨typeSurjections.{w} ⊓ isCardinalPresentable (Arrow (Type w)) κ,
    hsmall, inf_le_left, ?_⟩
  intro X hX
  obtain ⟨J, _, hJ, p, hp⟩ := exists_typeSurjections_presentation κ h X hX
  exact ⟨J, inferInstance, isFiltered_of_isCardinalFiltered J κ, p, hp⟩

/-- The full subcategory of surjective arrows of types is accessible. -/
instance isAccessibleCategory_typeSurjections :
    IsAccessibleCategory.{w} typeSurjections.{w}.FullSubcategory :=
  ObjectProperty.isAccessibleCategory_of_hasSmallFilteredGenerator _
    hasSmallFilteredGenerator_typeSurjections

/-- The inclusion of surjective arrows is accessible at some regular cardinal. -/
theorem exists_isClosedUnderCardinalFilteredColimits_typeSurjections :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      typeSurjections.{w}.IsClosedUnderCardinalFilteredColimits κ :=
  ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

/-- The unique function from `Bool` to `PUnit`. -/
def boolToPUnit : Arrow (Type 0) :=
  Arrow.mk (↾fun _ : Bool ↦ PUnit.unit)

/-- `Bool ⟶ PUnit` is a surjective arrow. -/
theorem boolToPUnit_mem_typeSurjections : typeSurjections.{0} boolToPUnit := by
  rw [typeSurjections_iff]
  rintro ⟨⟩
  exact ⟨false, rfl⟩

/-- The function from `PUnit` to `Bool` selecting `false`. -/
def pUnitToBool : Arrow (Type 0) :=
  Arrow.mk (↾fun _ : PUnit ↦ false)

/-- `PUnit ⟶ Bool` selecting `false` is not a surjective arrow. -/
theorem pUnitToBool_not_mem_typeSurjections : ¬ typeSurjections.{0} pUnitToBool := by
  rw [typeSurjections_iff]
  intro h
  obtain ⟨x, hx⟩ := h true
  cases x
  cases hx

end CategoryTheory.ObjectProperty
