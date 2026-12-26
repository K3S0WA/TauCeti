/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Accessible
public import TauCeti.AlgebraicTopology.ModelCategory.Induced
public import TauCeti.CategoryTheory.Presentable.LocallyPresentable

/-!
# Generators for right-induced model structures

If `I` and `J` generate a model category `M` and `F ⊣ U`, then `I.map F` and `J.map F`
generate the right-induced structure on `C`. Adjunction transposition identifies their right
lifting classes with the inverse images of the trivial fibrations and fibrations. In the
combinatorial theorem, the actual mapped classes are small and admit the small object argument.

We also prove the exact acyclicity criterion with these generators. A right-induced structure
exists precisely when `U` sends every map in `(J.map F).rlp.llp` to a weak equivalence.

## References

* M. Hovey, *Model categories*, Theorem 2.1.19.
* S. E. Crans, *Quillen closed model structures for sheaves*, the transfer theorem.
-/

public section

namespace HomotopicalAlgebra

open CategoryTheory Limits MorphismProperty

universe w w' vM vC uM uC

variable {M : Type uM} [Category.{vM} M] [ModelCategory M]
variable {C : Type uC} [Category.{vC} C]
variable {I J : MorphismProperty M} [I.IsSmall.{w}] [J.IsSmall.{w}]

/-- Right lifting against mapped generators is inverse-image right lifting. -/
lemma rlp_map_eq_inverseImage_trivialFibrations
    (h : IsCofibrantlyGenerated.{w} M I J) {F : M ⥤ C} {U : C ⥤ M} (adj : F ⊣ U) :
    (I.map F).rlp = (trivialFibrations M).inverseImage U := by
  have hI : trivialFibrations M = I.rlp := by
    rw [← cofibrations_rlp M, h.cofibrations_eq, rlp_llp_rlp]
  rw [adj.rlp_map, ← hI]

/-- Right lifting against mapped acyclic generators is inverse-image right lifting. -/
lemma rlp_map_eq_inverseImage_fibrations
    (h : IsCofibrantlyGenerated.{w} M I J) {F : M ⥤ C} {U : C ⥤ M} (adj : F ⊣ U) :
    (J.map F).rlp = (fibrations M).inverseImage U := by
  have hJ : fibrations M = J.rlp := by
    rw [← trivialCofibrations_rlp M, h.trivialCofibrations_eq, rlp_llp_rlp]
  rw [adj.rlp_map, ← hJ]

/-- The exact right-induced acyclicity criterion for mapped generating classes. -/
theorem exists_rightInduced_of_isCofibrantlyGenerated_iff
    (hgen : IsCofibrantlyGenerated.{w} M I J) {F : M ⥤ C} {U : C ⥤ M} (adj : F ⊣ U)
    [HasFiniteLimits C] [HasFiniteColimits C]
    [HasSmallObjectArgument.{w'} (I.map F)] [HasSmallObjectArgument.{w'} (J.map F)] :
    (∃ MC : ModelCategory C,
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
          (weakEquivalences M).inverseImage U ∧
        @fibrations _ _ MC.categoryWithFibrations = (fibrations M).inverseImage U ∧
        @cofibrations _ _ MC.categoryWithCofibrations =
          ((trivialFibrations M).inverseImage U).llp ∧
        @trivialCofibrations _ _ MC.categoryWithCofibrations MC.categoryWithWeakEquivalences =
          ((fibrations M).inverseImage U).llp ∧
        @trivialFibrations _ _ MC.categoryWithFibrations MC.categoryWithWeakEquivalences =
          (trivialFibrations M).inverseImage U) ↔
      (J.map F).rlp.llp ≤ (weakEquivalences M).inverseImage U := by
  let _ := adj.isRightAdjoint
  have hI := rlp_map_eq_inverseImage_trivialFibrations hgen adj
  have hJ := rlp_map_eq_inverseImage_fibrations hgen adj
  let _ : HasFactorization ((trivialFibrations M).inverseImage U).llp
      ((trivialFibrations M).inverseImage U) := by
    rw [← hI]
    infer_instance
  let _ : HasFactorization ((fibrations M).inverseImage U).llp
      ((fibrations M).inverseImage U) := by
    rw [← hJ]
    infer_instance
  rw [hJ]
  exact exists_rightInduced_iff (M := M) (C := C) U

end HomotopicalAlgebra

namespace CategoryTheory.MorphismProperty

/-- A class admitting the small object argument is small. -/
lemma isSmall_of_hasSmallObjectArgument {C : Type uC} [Category.{vC} C]
    (T : MorphismProperty C) [HasSmallObjectArgument.{w} T] : T.IsSmall.{w} := by
  obtain ⟨κ, hκ, hbot, h⟩ := HasSmallObjectArgument.exists_cardinal (I := T)
  let _ := hκ
  let _ := hbot
  let _ := h
  exact SmallObject.isSmall T κ

/-- A morphism property on a category with a small arrow type is small. -/
lemma isSmall_of_small_arrow {C : Type uC} [Category.{vC} C]
    [Small.{w} (Arrow C)] (T : MorphismProperty C) : T.IsSmall.{w} where
  small_toSet := inferInstance

/-- At a universe above the object universe, every property on a locally presentable category
is small. -/
lemma isSmall_of_isLocallyPresentable_max {C : Type uC} [Category.{vC} C]
    [IsLocallyPresentable.{max w uC} C] (T : MorphismProperty C) :
    T.IsSmall.{max w uC} := by
  let _ : LocallySmall.{max w uC} C := by
    obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{max w uC} C
    infer_instance
  let _ : Small.{max w uC} C := small_max.{w} C
  exact isSmall_of_small_arrow T

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

open CategoryTheory Limits MorphismProperty

variable {M : Type uM} [Category.{vM} M] [ModelCategory M]
variable {C : Type uC} [Category.{vC} C]
variable {I J : MorphismProperty M} [I.IsSmall.{w}] [J.IsSmall.{w}]

/-- The acyclicity criterion, with the resulting right-induced structure explicitly cofibrantly
generated by the mapped classes. -/
theorem exists_cofibrantlyGenerated_rightInduced_iff
    (hgen : IsCofibrantlyGenerated.{w} M I J) {F : M ⥤ C} {U : C ⥤ M} (adj : F ⊣ U)
    [HasFiniteLimits C] [HasFiniteColimits C]
    [HasSmallObjectArgument.{w'} (I.map F)] [HasSmallObjectArgument.{w'} (J.map F)] :
    (∃ MC : ModelCategory C,
      @IsCofibrantlyGenerated.{w'} C _ MC (I.map F) (J.map F)
        (isSmall_of_hasSmallObjectArgument _) (isSmall_of_hasSmallObjectArgument _) ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
          (weakEquivalences M).inverseImage U ∧
        @fibrations _ _ MC.categoryWithFibrations = (fibrations M).inverseImage U ∧
        @cofibrations _ _ MC.categoryWithCofibrations =
          ((trivialFibrations M).inverseImage U).llp ∧
        @trivialCofibrations _ _ MC.categoryWithCofibrations MC.categoryWithWeakEquivalences =
          ((fibrations M).inverseImage U).llp ∧
        @trivialFibrations _ _ MC.categoryWithFibrations MC.categoryWithWeakEquivalences =
          (trivialFibrations M).inverseImage U) ↔
      (J.map F).rlp.llp ≤ (weakEquivalences M).inverseImage U := by
  constructor
  · rintro ⟨MC, _, hW, hF, hC, hTC, hTF⟩
    exact (exists_rightInduced_of_isCofibrantlyGenerated_iff hgen adj).1
      ⟨MC, hW, hF, hC, hTC, hTF⟩
  · intro h
    let _ : (I.map F).IsSmall.{w'} := isSmall_of_hasSmallObjectArgument _
    let _ : (J.map F).IsSmall.{w'} := isSmall_of_hasSmallObjectArgument _
    have hI := rlp_map_eq_inverseImage_trivialFibrations hgen adj
    have hJ := rlp_map_eq_inverseImage_fibrations hgen adj
    obtain ⟨MC, hW, hF, hC, hTC, hTF⟩ :=
      (exists_rightInduced_of_isCofibrantlyGenerated_iff hgen adj).2 h
    refine ⟨MC, ?_, hW, hF, hC, hTC, hTF⟩
    exact
      { hasSmallObjectArgument_I := inferInstance
        hasSmallObjectArgument_J := inferInstance
        cofibrations_eq := hC.trans (congrArg llp hI).symm
        trivialCofibrations_eq := hTC.trans (congrArg llp hJ).symm }

/-- A right-induced model structure on a locally presentable category is combinatorial with the
mapped generating classes. The universe of generation includes the object universe of `C`, so
smallness of its arrow type discharges smallness of the actual mapped classes, not merely of
their strict images. -/
theorem exists_combinatorialModel_rightInduced
    (hcomb : IsCombinatorialModel.{w} M I J) {F : M ⥤ C} {U : C ⥤ M} (adj : F ⊣ U)
    [IsLocallyPresentable.{max w uC} C]
    (h : (J.map F).rlp.llp ≤ (weakEquivalences M).inverseImage U) :
    ∃ MC : ModelCategory C,
      @IsCombinatorialModel.{max w uC} C _ MC (I.map F) (J.map F)
        (isSmall_of_isLocallyPresentable_max _)
        (isSmall_of_isLocallyPresentable_max _) ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
          (weakEquivalences M).inverseImage U ∧
        @fibrations _ _ MC.categoryWithFibrations = (fibrations M).inverseImage U ∧
        @cofibrations _ _ MC.categoryWithCofibrations =
          ((trivialFibrations M).inverseImage U).llp ∧
        @trivialCofibrations _ _ MC.categoryWithCofibrations MC.categoryWithWeakEquivalences =
          ((fibrations M).inverseImage U).llp ∧
        @trivialFibrations _ _ MC.categoryWithFibrations MC.categoryWithWeakEquivalences =
          (trivialFibrations M).inverseImage U := by
  let _ : (I.map F).IsSmall.{max w uC} := isSmall_of_isLocallyPresentable_max _
  let _ : (J.map F).IsSmall.{max w uC} := isSmall_of_isLocallyPresentable_max _
  let _ : LocallySmall.{max w uC} C := by
    obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{max w uC} C
    infer_instance
  let _ : HasColimitsOfSize.{max w uC, max w uC} C := by
    obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{max w uC} C
    infer_instance
  have hI := rlp_map_eq_inverseImage_trivialFibrations hcomb.isCofibrantlyGenerated adj
  have hJ := rlp_map_eq_inverseImage_fibrations hcomb.isCofibrantlyGenerated adj
  let _ : HasFiniteLimits C := inferInstance
  let _ : HasFiniteColimits C := hasFiniteColimits_of_hasColimitsOfSize C
  let _ : HasSmallObjectArgument.{max w uC} (I.map F) :=
    hasSmallObjectArgument_of_isLocallyPresentable _
  let _ : HasSmallObjectArgument.{max w uC} (J.map F) :=
    hasSmallObjectArgument_of_isLocallyPresentable _
  obtain ⟨MC, hW, hF, hC, hTC, hTF⟩ :=
    (exists_rightInduced_of_isCofibrantlyGenerated_iff
      hcomb.isCofibrantlyGenerated adj).2 h
  refine ⟨MC, ?_, hW, hF, hC, hTC, hTF⟩
  exact
    { isCofibrantlyGenerated :=
        { hasSmallObjectArgument_I := inferInstance
          hasSmallObjectArgument_J := inferInstance
          cofibrations_eq := hC.trans (congrArg llp hI).symm
          trivialCofibrations_eq := hTC.trans (congrArg llp hJ).symm }
      isLocallyPresentable := inferInstance }

end HomotopicalAlgebra
