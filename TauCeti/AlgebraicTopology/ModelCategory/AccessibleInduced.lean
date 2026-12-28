/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.LeftInduced
public import TauCeti.AlgebraicTopology.ModelCategory.PathObjectCriterion
public import TauCeti.AlgebraicTopology.ModelCategory.Accessible
public import TauCeti.CategoryTheory.MorphismProperty.RightLiftedWeakFactorization
public import TauCeti.CategoryTheory.MorphismProperty.LeftLiftedWeakFactorization

/-!
# Accessible induced model structures

A right adjoint from a locally presentable category to an accessible model category creates a
model structure precisely under the right acyclicity condition, and the resulting structure is
accessible. The dual result holds for a left adjoint and the left acyclicity condition.

The constructions are the induced model structures from `Induced` and `LeftInduced`. Their two
factorization systems are obtained by accessible lifting, and accessibility of the model
structure is packaged by `IsAccessibleModel.of_isAccessibleWFS`. The cylinder criterion
supplies left acyclicity from replacements and factorizations of fold maps.

## Main results

* `HomotopicalAlgebra.ModelCategory.isAccessibleModel_rightInduced`: accessibility of the
  named right-induced construction.
* `HomotopicalAlgebra.ModelCategory.isAccessibleModel_leftInduced`: accessibility of the named
  left-induced construction.
* `HomotopicalAlgebra.exists_accessible_rightInduced_iff`: the right acyclicity criterion.
* `HomotopicalAlgebra.exists_accessible_leftInduced_iff`: the left acyclicity criterion.
* `HomotopicalAlgebra.exists_accessible_leftInduced_of_cylinder`: the accessible structure
  obtained from the cylinder criterion.

## References

* R. Garner, M. Kędziorek and E. Riehl, *Lifting accessible model structures*, Corollary 2.7.
* K. Hess, M. Kędziorek, E. Riehl and B. Shipley, *A necessary and sufficient condition for
  induced model structures*, Theorem 2.2.1 and Corollary 3.3.4.
-/

public section

namespace HomotopicalAlgebra

open CategoryTheory Limits MorphismProperty

universe w v v' u u'

variable {M : Type u} [Category.{v} M] [ModelCategory M]

namespace ModelCategory

/-- If `M` is accessible, `C` is locally presentable, `U` is a right adjoint with both
right-lifted factorizations, and `h` is right acyclicity, then `rightInduced U h` is accessible. -/
theorem isAccessibleModel_rightInduced [IsAccessibleModel.{w} M]
    {C : Type u'} [Category.{v'} C] [IsLocallyPresentable.{w} C]
    (U : C ⥤ M) [U.IsRightAdjoint]
    [HasFactorization ((trivialFibrations M).inverseImage U).llp
      ((trivialFibrations M).inverseImage U)]
    [HasFactorization ((fibrations M).inverseImage U).llp
      ((fibrations M).inverseImage U)]
    (h : ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U) :
    @IsAccessibleModel.{w} C _ (rightInduced U h) := by
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : ModelCategory C := rightInduced U h
  have hTF : trivialFibrations C = (trivialFibrations M).inverseImage U :=
    (inverseImage_inf U (fibrations M) (weakEquivalences M)).symm
  have hTC : trivialCofibrations C = ((fibrations M).inverseImage U).llp :=
    rightInduced_trivialCofibrations_eq U h
  -- The exposed constructor defines cofibrations and fibrations as the displayed classes.
  apply IsAccessibleModel.of_isAccessibleWFS
  · rw [show cofibrations C = ((trivialFibrations M).inverseImage U).llp from rfl, hTF]
    exact MorphismProperty.isAccessibleWFS_rightLifted hI U
  · rw [hTC, show fibrations C = (fibrations M).inverseImage U from rfl]
    exact MorphismProperty.isAccessibleWFS_rightLifted hJ U

/-- If `M` is accessible, `K` is locally presentable, `V` is a left adjoint with both
left-lifted factorizations, and `h` is left acyclicity, then `leftInduced V h` is accessible. -/
theorem isAccessibleModel_leftInduced [IsAccessibleModel.{w} M]
    {K : Type u'} [Category.{v'} K] [IsLocallyPresentable.{w} K]
    (V : K ⥤ M) [V.IsLeftAdjoint]
    [HasFactorization ((cofibrations M).inverseImage V)
      ((cofibrations M).inverseImage V).rlp]
    [HasFactorization ((trivialCofibrations M).inverseImage V)
      ((trivialCofibrations M).inverseImage V).rlp]
    (h : ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V) :
    @IsAccessibleModel.{w} K _ (leftInduced V h) := by
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : ModelCategory K := leftInduced V h
  apply IsAccessibleModel.of_isAccessibleWFS
  · rw [cofibrations_leftInduced V h, trivialFibrations_leftInduced V h]
    exact MorphismProperty.isAccessibleWFS_leftLifted hI V
  · rw [trivialCofibrations_leftInduced V h, fibrations_leftInduced V h]
    exact MorphismProperty.isAccessibleWFS_leftLifted hJ V

end ModelCategory

/-- Along a right adjoint from a locally presentable category to an accessible model category,
the right-induced model structure exists exactly under right acyclicity, and is accessible. -/
theorem exists_accessible_rightInduced_iff [IsAccessibleModel.{w} M]
    {C : Type u'} [Category.{v'} C] [IsLocallyPresentable.{w} C]
    (U : C ⥤ M) [U.IsRightAdjoint] :
    (∃ MC : ModelCategory C, @IsAccessibleModel.{w} C _ MC ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
        (weakEquivalences M).inverseImage U ∧
      @fibrations _ _ MC.categoryWithFibrations = (fibrations M).inverseImage U) ↔
      ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U := by
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : HasFactorization ((trivialFibrations M).inverseImage U).llp
      ((trivialFibrations M).inverseImage U) :=
    (MorphismProperty.isAccessibleWFS_rightLifted hI U).isWeakFactorizationSystem.hasFactorization
  let _ : HasFactorization ((fibrations M).inverseImage U).llp
      ((fibrations M).inverseImage U) :=
    (MorphismProperty.isAccessibleWFS_rightLifted hJ U).isWeakFactorizationSystem.hasFactorization
  constructor
  · rintro ⟨MC, _hA, hW, hF⟩
    let _ : ModelCategory C := MC
    rw [← hW, ← hF, fibrations_llp]
    exact trivialCofibrations_sub_weakEquivalences C
  · intro h
    -- The exposed constructor defines weak equivalences and fibrations by inverse image.
    exact ⟨ModelCategory.rightInduced U h,
      ModelCategory.isAccessibleModel_rightInduced U h, rfl, rfl⟩

/-- Along a left adjoint from a locally presentable category to an accessible model category,
the left-induced model structure exists exactly under left acyclicity, and is accessible. -/
theorem exists_accessible_leftInduced_iff [IsAccessibleModel.{w} M]
    {K : Type u'} [Category.{v'} K] [IsLocallyPresentable.{w} K]
    (V : K ⥤ M) [V.IsLeftAdjoint] :
    (∃ MK : ModelCategory K, @IsAccessibleModel.{w} K _ MK ∧
      @weakEquivalences _ _ MK.categoryWithWeakEquivalences =
        (weakEquivalences M).inverseImage V ∧
      @cofibrations _ _ MK.categoryWithCofibrations = (cofibrations M).inverseImage V) ↔
      ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V := by
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : HasFactorization ((cofibrations M).inverseImage V)
      ((cofibrations M).inverseImage V).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hI V).isWeakFactorizationSystem.hasFactorization
  let _ : HasFactorization ((trivialCofibrations M).inverseImage V)
      ((trivialCofibrations M).inverseImage V).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hJ V).isWeakFactorizationSystem.hasFactorization
  constructor
  · rintro ⟨MK, _hA, hW, hC⟩
    let _ : ModelCategory K := MK
    rw [← hW, ← hC, cofibrations_rlp]
    exact trivialFibrations_sub_weakEquivalences K
  · intro h
    exact ⟨ModelCategory.leftInduced V h,
      ModelCategory.isAccessibleModel_leftInduced V h,
      ModelCategory.weakEquivalences_leftInduced V h,
      ModelCategory.cofibrations_leftInduced V h⟩

/-- Let `M` be accessible, `K` locally presentable, and `V` a left adjoint. If the images of
the replacement maps are weak equivalences, the images of the replacements are cofibrant, every
map has a compatible replacement, and each fold map factors through a cylinder by a map whose
image is a cofibration followed by one whose image is a weak equivalence, then the accessible
left-induced model structure exists and its weak equivalences and cofibrations are created by
`V`. -/
theorem exists_accessible_leftInduced_of_cylinder [IsAccessibleModel.{w} M]
    {K : Type u'} [Category.{v'} K] [IsLocallyPresentable.{w} K]
    (V : K ⥤ M) [V.IsLeftAdjoint] (Q : K → K) (ε : ∀ X, Q X ⟶ X)
    (Cyl : K → K) (j : ∀ X, Q X ⨿ Q X ⟶ Cyl X) (π : ∀ X, Cyl X ⟶ Q X)
    (hε : ∀ X, (weakEquivalences M).inverseImage V (ε X))
    (hcof : ∀ X, IsCofibrant (V.obj (Q X)))
    (hQ : ∀ {X Y : K} (f : X ⟶ Y), ∃ Qf : Q X ⟶ Q Y, Qf ≫ ε Y = ε X ≫ f)
    (hfac : ∀ X, j X ≫ π X = codiag (Q X))
    (hj : ∀ X, (cofibrations M).inverseImage V (j X))
    (hπ : ∀ X, (weakEquivalences M).inverseImage V (π X)) :
    ∃ MK : ModelCategory K, @IsAccessibleModel.{w} K _ MK ∧
      @weakEquivalences _ _ MK.categoryWithWeakEquivalences =
        (weakEquivalences M).inverseImage V ∧
      @cofibrations _ _ MK.categoryWithCofibrations = (cofibrations M).inverseImage V :=
  (exists_accessible_leftInduced_iff V).2
    (cylinder_acyclicity V Q ε Cyl j π hε hcof hQ hfac hj hπ)

/-- The identity right adjoint on `Type 0` gives an accessible right-induced structure for
any accessible model structure on `Type 0`. -/
theorem exists_accessible_rightInduced_type_zero (MC₀ : ModelCategory (Type 0))
    (hA : @IsAccessibleModel.{0} (Type 0) _ MC₀) :
    ∃ MC : ModelCategory (Type 0), @IsAccessibleModel.{0} (Type 0) _ MC ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
        (@weakEquivalences _ _ MC₀.categoryWithWeakEquivalences).inverseImage (𝟭 _) ∧
      @fibrations _ _ MC.categoryWithFibrations =
        (@fibrations _ _ MC₀.categoryWithFibrations).inverseImage (𝟭 _) := by
  let _ : ModelCategory (Type 0) := MC₀
  let _ : @IsAccessibleModel.{0} (Type 0) _ MC₀ := hA
  let _ : (𝟭 (Type 0)).IsRightAdjoint :=
    { exists_leftAdjoint := ⟨𝟭 _, ⟨Adjunction.id⟩⟩ }
  apply (exists_accessible_rightInduced_iff (𝟭 (Type 0))).2
  simpa only [inverseImage_id, fibrations_llp] using
    (trivialCofibrations_sub_weakEquivalences (Type 0))

/-- The identity left adjoint on `Type 0` gives an accessible left-induced structure for
any accessible model structure on `Type 0`. -/
theorem exists_accessible_leftInduced_type_zero (MK₀ : ModelCategory (Type 0))
    (hA : @IsAccessibleModel.{0} (Type 0) _ MK₀) :
    ∃ MK : ModelCategory (Type 0), @IsAccessibleModel.{0} (Type 0) _ MK ∧
      @weakEquivalences _ _ MK.categoryWithWeakEquivalences =
        (@weakEquivalences _ _ MK₀.categoryWithWeakEquivalences).inverseImage (𝟭 _) ∧
      @cofibrations _ _ MK.categoryWithCofibrations =
        (@cofibrations _ _ MK₀.categoryWithCofibrations).inverseImage (𝟭 _) := by
  let _ : ModelCategory (Type 0) := MK₀
  let _ : @IsAccessibleModel.{0} (Type 0) _ MK₀ := hA
  let _ : (𝟭 (Type 0)).IsLeftAdjoint :=
    { exists_rightAdjoint := ⟨𝟭 _, ⟨Adjunction.id⟩⟩ }
  apply (exists_accessible_leftInduced_iff (𝟭 (Type 0))).2
  simpa only [inverseImage_id, cofibrations_rlp] using
    (trivialFibrations_sub_weakEquivalences (Type 0))

end HomotopicalAlgebra
