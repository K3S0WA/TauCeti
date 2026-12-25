/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.PseudoGeneratingModel
public import TauCeti.CategoryTheory.MorphismProperty.CoproductSaturation
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Simpson's presentable weak-equivalence generator

This file constructs the small family `N1` and the class `J` from Simpson's Theorem 9.9.4. A small
family of representatives is chosen inside the essentially small property of presentable arrows.
Each representative is replaced cofibrantly on the left and then factored using the given class
`I`. The resulting maps in `J` are proved to be weak cofibrations with cofibrant sources.

The reverse equality `J.rlp.llp = I.rlp.llp ⊓ W` is not asserted here: it requires Simpson's
filtered cell-presentation and cellular induction arguments. Feeding that equality to
`DirectGeneratorData` is the remaining step before applying `directGeneratorModel`.
-/

public section

namespace CategoryTheory.MorphismProperty

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C]

/-- Presentable arrows whose underlying morphism belongs to `W`. -/
def presentableWeakEquivalenceObjects (W : MorphismProperty C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] : ObjectProperty (CategoryTheory.Arrow C) :=
  fun a ↦ W a.hom ∧ IsCardinalPresentable a κ

/-- Introduce a presentable weak-equivalence object from its two defining properties. -/
lemma presentableWeakEquivalenceObjects_mk (W : MorphismProperty C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] (a : CategoryTheory.Arrow C) (haW : W a.hom)
    (ha : IsCardinalPresentable a κ) : presentableWeakEquivalenceObjects W κ a :=
  ⟨haW, ha⟩

/-- The underlying morphism of a presentable weak-equivalence object belongs to `W`. -/
lemma presentableWeakEquivalenceObjects_weak (W : MorphismProperty C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] (a : CategoryTheory.Arrow C)
    (ha : presentableWeakEquivalenceObjects W κ a) : W a.hom :=
  ha.1

/-- A presentable weak-equivalence object is presentable in the arrow category. -/
lemma presentableWeakEquivalenceObjects_presentable (W : MorphismProperty C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (a : CategoryTheory.Arrow C)
    (ha : presentableWeakEquivalenceObjects W κ a) : IsCardinalPresentable a κ :=
  ha.2

section PresentableFamily

variable (W : MorphismProperty C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
variable [IsCardinalAccessibleCategory C κ]

/-- The property of presentable weak equivalences is essentially small. -/
instance presentableWeakEquivalenceObjects_essentiallySmall :
    ObjectProperty.EssentiallySmall.{w} (presentableWeakEquivalenceObjects W κ) :=
  ObjectProperty.EssentiallySmall.of_le (fun _ ha ↦ ha.2)

/-- A chosen small family contained in the presentable weak equivalences and covering all of them
up to isomorphism. This is Simpson's family `N1`, before conversion to a morphism property. -/
noncomputable def smallPresentableWeakEquivalenceObjects :
    ObjectProperty (CategoryTheory.Arrow C) :=
  (ObjectProperty.EssentiallySmall.exists_small_le.{w}
    (presentableWeakEquivalenceObjects W κ)).choose

/-- The chosen representative family is small. -/
instance smallPresentableWeakEquivalenceObjects_small :
    ObjectProperty.Small.{w} (smallPresentableWeakEquivalenceObjects W κ) :=
  (ObjectProperty.EssentiallySmall.exists_small_le.{w}
    (presentableWeakEquivalenceObjects W κ)).choose_spec.choose

/-- Every chosen representative is a presentable weak equivalence. -/
lemma smallPresentableWeakEquivalenceObjects_mem (a : CategoryTheory.Arrow C)
    (ha : smallPresentableWeakEquivalenceObjects W κ a) :
    W a.hom ∧ IsCardinalPresentable a κ :=
  (ObjectProperty.EssentiallySmall.exists_small_le.{w}
    (presentableWeakEquivalenceObjects W κ)).choose_spec.choose_spec.1 _ ha

/-- Every presentable weak equivalence is isomorphic to a chosen representative. -/
lemma exists_smallPresentableWeakEquivalenceObject_iso (a : CategoryTheory.Arrow C)
    (haW : W a.hom) (ha : IsCardinalPresentable a κ) :
    ∃ b : Subtype (smallPresentableWeakEquivalenceObjects W κ), Nonempty (a ≅ b.val) := by
  obtain ⟨b, hb, ⟨e⟩⟩ := (ObjectProperty.EssentiallySmall.exists_small_le.{w}
    (presentableWeakEquivalenceObjects W κ)).choose_spec.choose_spec.2 _ ⟨haW, ha⟩
  exact ⟨⟨b, hb⟩, ⟨e⟩⟩

/-- Simpson's small family `N1` as a morphism property. -/
noncomputable def presentableWeakEquivalenceFamily : MorphismProperty C :=
  ofHoms (fun a : Subtype (smallPresentableWeakEquivalenceObjects W κ) ↦ a.val.hom)

/-- The presentable weak-equivalence family is small. -/
instance presentableWeakEquivalenceFamily_isSmall :
    (presentableWeakEquivalenceFamily W κ).IsSmall.{w} := by
  unfold presentableWeakEquivalenceFamily
  infer_instance

/-- Every map in the presentable weak-equivalence family belongs to `W`. -/
lemma presentableWeakEquivalenceFamily_le : presentableWeakEquivalenceFamily W κ ≤ W := by
  rintro _ _ _ ⟨a⟩
  exact (smallPresentableWeakEquivalenceObjects_mem W κ a.val a.property).1

/-- Every map in the presentable weak-equivalence family is presentable as an arrow. -/
lemma presentableWeakEquivalenceFamily_mem_presentable {X Y : C} {f : X ⟶ Y}
    (hf : presentableWeakEquivalenceFamily W κ f) :
    IsCardinalPresentable (CategoryTheory.Arrow.mk f) κ := by
  rcases hf with ⟨a⟩
  exact (smallPresentableWeakEquivalenceObjects_mem W κ a.val a.property).2

end PresentableFamily

/-- The two factorizations used for Simpson's generator attached to an arrow `a`: a cofibrant
replacement of its source, followed by a factorization of the composite with `a`. -/
structure SimpsonGeneratorData (I : MorphismProperty C) [HasInitial C]
    (a : CategoryTheory.Arrow C) where
  /-- A factorization of the initial map to the source of `a`. -/
  replacement : MapFactorizationData I.rlp.llp I.rlp (initial.to a.left)
  /-- A factorization of the composite of the replacement counit with `a`. -/
  factorization : MapFactorizationData I.rlp.llp I.rlp (replacement.p ≫ a.hom)

/-- Construct Simpson's two factorizations by the ordinary small-object argument. -/
noncomputable def simpsonGeneratorData (I : MorphismProperty C) [IsLocallyPresentable.{w} C]
    [I.IsSmall.{w}] [HasInitial C] (a : CategoryTheory.Arrow C) : SimpsonGeneratorData I a := by
  let _ : HasSmallObjectArgument.{w} I := hasSmallObjectArgument_of_isLocallyPresentable I
  exact {
    replacement := factorizationData I.rlp.llp I.rlp (initial.to a.left)
    factorization := factorizationData I.rlp.llp I.rlp _ }

/-- The arrow put into Simpson's class `J`. -/
noncomputable def simpsonGeneratorArrow (I : MorphismProperty C) [IsLocallyPresentable.{w} C]
    [I.IsSmall.{w}] [HasInitial C] (a : CategoryTheory.Arrow C) :
    (simpsonGeneratorData I a).replacement.Z ⟶ (simpsonGeneratorData I a).factorization.Z :=
  (simpsonGeneratorData I a).factorization.i

/-- Simpson's small class `J`, indexed by the chosen presentable weak-equivalence
representatives. -/
noncomputable def simpsonTrivialCofibrationGenerators (W I : MorphismProperty C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsLocallyPresentable.{w} C]
    [IsCardinalAccessibleCategory C κ] [I.IsSmall.{w}] [HasInitial C] : MorphismProperty C :=
  ofHoms (fun a : Subtype (smallPresentableWeakEquivalenceObjects W κ) ↦
    simpsonGeneratorArrow I a.val)

/-- Introduce a member of Simpson's class `J` from its representative index. -/
lemma simpsonTrivialCofibrationGenerators_mem (W I : MorphismProperty C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsLocallyPresentable.{w} C]
    [IsCardinalAccessibleCategory C κ] [I.IsSmall.{w}] [HasInitial C]
    (a : Subtype (smallPresentableWeakEquivalenceObjects W κ)) :
    simpsonTrivialCofibrationGenerators W I κ (simpsonGeneratorArrow I a.val) :=
  ofHoms.mk a

/-- Simpson's class `J` is small. -/
instance simpsonTrivialCofibrationGenerators_isSmall (W I : MorphismProperty C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsLocallyPresentable.{w} C]
    [IsCardinalAccessibleCategory C κ] [I.IsSmall.{w}] [HasInitial C] :
    (simpsonTrivialCofibrationGenerators W I κ).IsSmall.{w} := by
  unfold simpsonTrivialCofibrationGenerators
  infer_instance

/-- Every Simpson generator is a cofibration for `I`. -/
lemma simpsonGeneratorArrow_cofibration (I : MorphismProperty C) [IsLocallyPresentable.{w} C]
    [I.IsSmall.{w}] [HasInitial C] (a : CategoryTheory.Arrow C) :
    I.rlp.llp (simpsonGeneratorArrow I a) :=
  (simpsonGeneratorData I a).factorization.hi

/-- Every Simpson generator has a cofibrant source. -/
lemma simpsonGeneratorArrow_source_cofibrant (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}] [HasInitial C] (a : CategoryTheory.Arrow C) :
    I.rlp.llp (initial.to (simpsonGeneratorData I a).replacement.Z) := by
  rw [show initial.to _ = (simpsonGeneratorData I a).replacement.i from
    initialIsInitial.hom_ext _ _]
  exact (simpsonGeneratorData I a).replacement.hi

/-- Every Simpson generator is a weak equivalence, by two-out-of-three. -/
lemma simpsonGeneratorArrow_mem (W I : MorphismProperty C) [IsLocallyPresentable.{w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    [I.IsSmall.{w}] [HasInitial C] [W.HasTwoOutOfThreeProperty] (hI : I.rlp ≤ W)
    (a : Subtype (smallPresentableWeakEquivalenceObjects W κ)) :
    W (simpsonGeneratorArrow I a.val) := by
  let d := simpsonGeneratorData I a.val
  apply W.of_postcomp d.factorization.i d.factorization.p (hI _ d.factorization.hp)
  rw [d.factorization.fac]
  exact W.comp_mem _ _ (hI _ d.replacement.hp)
    (smallPresentableWeakEquivalenceObjects_mem W κ a.val a.property).1

/-- Simpson's generators are contained in the weak cofibrations. -/
lemma simpsonTrivialCofibrationGenerators_le (W I : MorphismProperty C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsLocallyPresentable.{w} C] [IsCardinalAccessibleCategory C κ]
    [I.IsSmall.{w}] [HasInitial C] [W.HasTwoOutOfThreeProperty] (hI : I.rlp ≤ W) :
    simpsonTrivialCofibrationGenerators W I κ ≤ I.rlp.llp ⊓ W := by
  rintro _ _ _ ⟨a⟩
  exact ⟨simpsonGeneratorArrow_cofibration I a.val, simpsonGeneratorArrow_mem W I κ hI a⟩

/-- Simpson's Lemma 9.9.2: the lifting closure of `J` is contained in the weak cofibrations.
The proof uses PGM3, PGM5, and PGM6, with coproduct saturation derived from transfinite
composition; it does not use a solution-set or density argument. -/
lemma simpsonTrivialCofibrationGenerators_llp_rlp_le (W I : MorphismProperty C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsLocallyPresentable.{w} C]
    [IsCardinalAccessibleCategory C κ] [I.IsSmall.{w}] [HasInitial C]
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [(I.rlp.llp ⊓ W).IsStableUnderCobaseChange]
    [(I.rlp.llp ⊓ W).IsStableUnderTransfiniteComposition.{w}] (hI : I.rlp ≤ W) :
    (simpsonTrivialCofibrationGenerators W I κ).rlp.llp ≤ I.rlp.llp ⊓ W := by
  let _ : HasSmallObjectArgument.{w} (simpsonTrivialCofibrationGenerators W I κ) :=
    hasSmallObjectArgument_of_isLocallyPresentable _
  let _ : IsStableUnderCoproducts.{w} (I.rlp.llp ⊓ W) :=
    isStableUnderCoproducts_of_isStableUnderTransfiniteComposition _
  rw [(simpsonTrivialCofibrationGenerators W I κ).llp_rlp_of_hasSmallObjectArgument,
    retracts_le_iff, transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
  exact simpsonTrivialCofibrationGenerators_le W I κ hI

end CategoryTheory.MorphismProperty
