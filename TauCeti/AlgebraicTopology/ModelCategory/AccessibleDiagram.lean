/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Diagram
public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleInduced
public import TauCeti.AlgebraicTopology.ModelCategory.Pi

/-!
# Accessible projective and injective diagram model structures

For an accessible model category `M` and a small category `D`, this file constructs the
projective and injective model structures on `D ⥤ M`. The projective weak equivalences and
fibrations are levelwise; the injective weak equivalences and cofibrations are levelwise. Both
structures are accessible, and all five morphism classes of each structure are computed.

Restriction to the objects of `D` is expressed through the product/discrete-functor equivalence.
Its left and right Kan extensions supply the two adjoints used by the induced-model-structure
constructions. Evaluation adjoints compute the acyclicity conditions componentwise: right
adjoints preserve fibrations through products, and left adjoints preserve cofibrations through
coproducts.

## Main results

* `HomotopicalAlgebra.accessibleProjectiveModelCategory` and
  `HomotopicalAlgebra.accessibleInjectiveModelCategory`: the two named model structures.
* `HomotopicalAlgebra.isAccessibleModel_accessibleProjectiveModelCategory` and
  `HomotopicalAlgebra.isAccessibleModel_accessibleInjectiveModelCategory`: their accessibility.
* The ten corresponding class equations identify the levelwise classes and the lifting classes.

## References

* K. Hess, M. Kędziorek, E. Riehl and B. Shipley, *A necessary and sufficient condition for
  induced model structures*, Theorem 3.4.1.
* J. Lurie, *Higher topos theory*, Proposition A.2.8.2.
* The componentwise Kan/lifting argument is modelled on
  `TauCeti/AlgebraicTopology/ModelCategory/Projective/Diagram.lean`.
-/

public section

namespace HomotopicalAlgebra

open CategoryTheory Limits MorphismProperty

universe w v u

variable (D : Type w) [SmallCategory D] (M : Type u) [Category.{v} M]
  [ModelCategory M] [IsAccessibleModel.{w} M]

/-- The base accessible model category is locally presentable. -/
local instance isLocallyPresentableBase : IsLocallyPresentable.{w} M :=
  IsAccessibleModel.isLocallyPresentable

/-- The componentwise model structure on objects indexed by `D`. -/
local instance modelCategoryObjectProduct : ModelCategory (∀ _ : D, M) := piModelCategory

/-- The componentwise model structure on objects indexed by `D` is accessible. -/
local instance isAccessibleModelObjectProduct : IsAccessibleModel.{w} (∀ _ : D, M) :=
  isAccessibleModel_pi

private noncomputable def objectRestriction : (D ⥤ M) ⥤ (∀ _ : D, M) :=
  (Functor.whiskeringLeft (Discrete D) D M).obj (Discrete.functor fun d => d) ⋙
    (piEquivalenceFunctorDiscrete D M).inverse

private noncomputable def objectRestrictionRightAdjunction :
    objectRestriction D M ⊣
      (piEquivalenceFunctorDiscrete D M).functor ⋙ (Discrete.functor fun d : D => d).ran :=
  ((Discrete.functor fun d : D => d).ranAdjunction M).comp
    (piEquivalenceFunctorDiscrete D M).symm.toAdjunction

private noncomputable def objectRestrictionLeftAdjunction :
    (piEquivalenceFunctorDiscrete D M).functor ⋙ (Discrete.functor fun d : D => d).lan ⊣
      objectRestriction D M :=
  (piEquivalenceFunctorDiscrete D M).toAdjunction.comp
    ((Discrete.functor fun d : D => d).lanAdjunction M)

/-- Diagrams in a locally presentable category form a locally presentable category. -/
local instance isLocallyPresentableDiagram : IsLocallyPresentable.{w} (D ⥤ M) := by
  let e := ((Functor.whiskeringLeft D (Dᵒᵖᵒᵖ) M).obj
    (opOpEquivalence D).inverse).asEquivalence
  exact e.isLocallyPresentable

omit [IsAccessibleModel M] in
private lemma inverseImage_fibrations_objectRestriction :
    (fibrations (∀ _ : D, M)).inverseImage (objectRestriction D M) =
      (fibrations M).functorCategory D := by
  ext X Y f
  -- Product classes and restriction to objects are both computed componentwise.
  rfl

omit [IsAccessibleModel M] in
private lemma inverseImage_weakEquivalences_objectRestriction :
    (weakEquivalences (∀ _ : D, M)).inverseImage (objectRestriction D M) =
      (weakEquivalences M).functorCategory D := by
  ext X Y f
  -- Product classes and restriction to objects are both computed componentwise.
  rfl

omit [IsAccessibleModel M] in
private lemma inverseImage_cofibrations_objectRestriction :
    (cofibrations (∀ _ : D, M)).inverseImage (objectRestriction D M) =
      (cofibrations M).functorCategory D := by
  ext X Y f
  -- Product classes and restriction to objects are both computed componentwise.
  rfl

omit [IsAccessibleModel M] in
private lemma inverseImage_trivialFibrations_objectRestriction :
    (trivialFibrations (∀ _ : D, M)).inverseImage (objectRestriction D M) =
      (trivialFibrations M).functorCategory D := by
  ext X Y f
  exact ⟨fun h d => ⟨h.1 d, h.2 d⟩, fun h => ⟨fun d => (h d).1, fun d => (h d).2⟩⟩

omit [IsAccessibleModel M] in
private lemma inverseImage_trivialCofibrations_objectRestriction :
    (trivialCofibrations (∀ _ : D, M)).inverseImage (objectRestriction D M) =
      (trivialCofibrations M).functorCategory D := by
  ext X Y f
  exact ⟨fun h d => ⟨h.1 d, h.2 d⟩, fun h => ⟨fun d => (h d).1, fun d => (h d).2⟩⟩


private lemma functorCategory_fibrations_evaluationRightAdjoint (d : D)
    {X Y : M} (p : X ⟶ Y) (hp : fibrations M p) :
    (fibrations M).functorCategory D ((evaluationRightAdjoint M d).map p) := by
  intro e
  rw [← trivialCofibrations_rlp M] at hp ⊢
  exact Projective.rlp_evaluationRightAdjoint D M (trivialCofibrations M) d p hp e

private lemma functorCategory_cofibrations_evaluationLeftAdjoint (d : D)
    {X Y : M} (p : X ⟶ Y) (hp : cofibrations M p) :
    (cofibrations M).functorCategory D ((evaluationLeftAdjoint M d).map p) := by
  intro e
  -- Mathlib computes this component of evaluation's left adjoint as a coproduct.
  change cofibrations M (Limits.Sigma.map (fun _ : d ⟶ e => p))
  let α : Discrete.functor (fun _ : d ⟶ e => X) ⟶
      Discrete.functor (fun _ : d ⟶ e => Y) := Discrete.natTrans (fun _ => p)
  have hα : (cofibrations M).functorCategory (Discrete (d ⟶ e)) α := fun _ => hp
  exact MorphismProperty.colimMap α hα

private lemma projective_acyclicity :
    ((fibrations (∀ _ : D, M)).inverseImage (objectRestriction D M)).llp ≤
      (weakEquivalences (∀ _ : D, M)).inverseImage (objectRestriction D M) := by
  rw [inverseImage_fibrations_objectRestriction, inverseImage_weakEquivalences_objectRestriction]
  intro X Y f hf d
  have htc : (fibrations M).llp (f.app d) := by
    intro A B p hp
    apply ((evaluationAdjunctionLeft M d).hasLiftingProperty_iff f p).2
    exact hf _ (functorCategory_fibrations_evaluationRightAdjoint D M d p hp)
  have htc' : trivialCofibrations M (f.app d) := by
    rwa [← fibrations_llp M]
  exact htc'.2

private lemma injective_acyclicity :
    ((cofibrations (∀ _ : D, M)).inverseImage (objectRestriction D M)).rlp ≤
      (weakEquivalences (∀ _ : D, M)).inverseImage (objectRestriction D M) := by
  rw [inverseImage_cofibrations_objectRestriction, inverseImage_weakEquivalences_objectRestriction]
  intro X Y f hf d
  have htf : (cofibrations M).rlp (f.app d) := by
    intro A B i hi
    apply ((evaluationAdjunctionRight M d).hasLiftingProperty_iff i f).1
    exact hf _ (functorCategory_cofibrations_evaluationLeftAdjoint D M d i hi)
  have htf' : trivialFibrations M (f.app d) := by
    rwa [← cofibrations_rlp M]
  exact htf'.2


private instance : (objectRestriction D M).IsRightAdjoint :=
  (objectRestrictionLeftAdjunction D M).isRightAdjoint

private instance : (objectRestriction D M).IsLeftAdjoint :=
  (objectRestrictionRightAdjunction D M).isLeftAdjoint

private instance : HasFactorization
    ((trivialFibrations (∀ _ : D, M)).inverseImage (objectRestriction D M)).llp
    ((trivialFibrations (∀ _ : D, M)).inverseImage (objectRestriction D M)) :=
  (MorphismProperty.isAccessibleWFS_rightLifted
    (IsAccessibleModel.isAccessibleWFS_cofibrations
      (inferInstance : IsAccessibleModel.{w} (∀ _ : D, M)))
    (objectRestriction D M)).isWeakFactorizationSystem.hasFactorization

private instance : HasFactorization
    ((fibrations (∀ _ : D, M)).inverseImage (objectRestriction D M)).llp
    ((fibrations (∀ _ : D, M)).inverseImage (objectRestriction D M)) :=
  (MorphismProperty.isAccessibleWFS_rightLifted
    (IsAccessibleModel.isAccessibleWFS_trivialCofibrations
      (inferInstance : IsAccessibleModel.{w} (∀ _ : D, M)))
    (objectRestriction D M)).isWeakFactorizationSystem.hasFactorization

private instance : HasFactorization
    ((cofibrations (∀ _ : D, M)).inverseImage (objectRestriction D M))
    ((cofibrations (∀ _ : D, M)).inverseImage (objectRestriction D M)).rlp :=
  (MorphismProperty.isAccessibleWFS_leftLifted
    (IsAccessibleModel.isAccessibleWFS_cofibrations
      (inferInstance : IsAccessibleModel.{w} (∀ _ : D, M)))
    (objectRestriction D M)).isWeakFactorizationSystem.hasFactorization

private instance : HasFactorization
    ((trivialCofibrations (∀ _ : D, M)).inverseImage (objectRestriction D M))
    ((trivialCofibrations (∀ _ : D, M)).inverseImage (objectRestriction D M)).rlp :=
  (MorphismProperty.isAccessibleWFS_leftLifted
    (IsAccessibleModel.isAccessibleWFS_trivialCofibrations
      (inferInstance : IsAccessibleModel.{w} (∀ _ : D, M)))
    (objectRestriction D M)).isWeakFactorizationSystem.hasFactorization

/-- For accessible `M` and small `D`, the projective model structure on `D ⥤ M`, with
levelwise weak equivalences and fibrations. -/
@[instance_reducible]
noncomputable def accessibleProjectiveModelCategory : ModelCategory (D ⥤ M) :=
  ModelCategory.rightInduced (objectRestriction D M) (projective_acyclicity D M)

private lemma accessibleProjectiveModelCategory_def :
    accessibleProjectiveModelCategory D M =
      ModelCategory.rightInduced (objectRestriction D M) (projective_acyclicity D M) := (rfl)

/-- For accessible `M` and small `D`, the injective model structure on `D ⥤ M`, with
levelwise weak equivalences and cofibrations. -/
@[instance_reducible]
noncomputable def accessibleInjectiveModelCategory : ModelCategory (D ⥤ M) :=
  ModelCategory.leftInduced (objectRestriction D M) (injective_acyclicity D M)

private lemma accessibleInjectiveModelCategory_def :
    accessibleInjectiveModelCategory D M =
      ModelCategory.leftInduced (objectRestriction D M) (injective_acyclicity D M) := (rfl)

/-- For accessible `M` and small `D`, `accessibleProjectiveModelCategory D M` is accessible. -/
theorem isAccessibleModel_accessibleProjectiveModelCategory :
    @IsAccessibleModel.{w} (D ⥤ M) _ (accessibleProjectiveModelCategory D M) := by
  rw [accessibleProjectiveModelCategory_def]
  exact ModelCategory.isAccessibleModel_rightInduced (objectRestriction D M)
    (projective_acyclicity D M)

/-- For accessible `M` and small `D`, `accessibleInjectiveModelCategory D M` is accessible. -/
theorem isAccessibleModel_accessibleInjectiveModelCategory :
    @IsAccessibleModel.{w} (D ⥤ M) _ (accessibleInjectiveModelCategory D M) := by
  rw [accessibleInjectiveModelCategory_def]
  exact ModelCategory.isAccessibleModel_leftInduced (objectRestriction D M)
    (injective_acyclicity D M)

/-- Projective weak equivalences are levelwise. -/
theorem weakEquivalences_accessibleProjectiveModelCategory :
    @weakEquivalences _ _ (accessibleProjectiveModelCategory D M).categoryWithWeakEquivalences =
      (weakEquivalences M).functorCategory D := by
  rw [accessibleProjectiveModelCategory_def]
  -- The right-induced constructor creates weak equivalences by inverse image.
  exact inverseImage_weakEquivalences_objectRestriction D M

/-- Projective fibrations are levelwise. -/
theorem fibrations_accessibleProjectiveModelCategory :
    @fibrations _ _ (accessibleProjectiveModelCategory D M).categoryWithFibrations =
      (fibrations M).functorCategory D := by
  rw [accessibleProjectiveModelCategory_def]
  -- The right-induced constructor creates fibrations by inverse image.
  exact inverseImage_fibrations_objectRestriction D M

/-- Projective cofibrations lift against levelwise trivial fibrations. -/
theorem cofibrations_accessibleProjectiveModelCategory :
    @cofibrations _ _ (accessibleProjectiveModelCategory D M).categoryWithCofibrations =
      ((trivialFibrations M).functorCategory D).llp := by
  rw [accessibleProjectiveModelCategory_def]
  -- The right-induced constructor defines cofibrations by this lifting class.
  change ((trivialFibrations (∀ _ : D, M)).inverseImage (objectRestriction D M)).llp = _
  rw [inverseImage_trivialFibrations_objectRestriction]

/-- Projective trivial cofibrations lift against levelwise fibrations. -/
theorem trivialCofibrations_accessibleProjectiveModelCategory :
    @trivialCofibrations _ _ (accessibleProjectiveModelCategory D M).categoryWithCofibrations
      (accessibleProjectiveModelCategory D M).categoryWithWeakEquivalences =
        ((fibrations M).functorCategory D).llp := by
  let _ : ModelCategory (D ⥤ M) := accessibleProjectiveModelCategory D M
  rw [← fibrations_llp (D ⥤ M), fibrations_accessibleProjectiveModelCategory]

/-- Projective trivial fibrations are levelwise. -/
theorem trivialFibrations_accessibleProjectiveModelCategory :
    @trivialFibrations _ _ (accessibleProjectiveModelCategory D M).categoryWithFibrations
      (accessibleProjectiveModelCategory D M).categoryWithWeakEquivalences =
        (trivialFibrations M).functorCategory D := by
  let _ : ModelCategory (D ⥤ M) := accessibleProjectiveModelCategory D M
  -- Trivial fibrations are the intersection of fibrations and weak equivalences.
  change fibrations (D ⥤ M) ⊓ weakEquivalences (D ⥤ M) = _
  rw [fibrations_accessibleProjectiveModelCategory,
    weakEquivalences_accessibleProjectiveModelCategory]
  ext X Y f
  exact ⟨fun h d => ⟨h.1 d, h.2 d⟩, fun h => ⟨fun d => (h d).1, fun d => (h d).2⟩⟩

/-- Injective weak equivalences are levelwise. -/
theorem weakEquivalences_accessibleInjectiveModelCategory :
    @weakEquivalences _ _ (accessibleInjectiveModelCategory D M).categoryWithWeakEquivalences =
      (weakEquivalences M).functorCategory D := by
  rw [accessibleInjectiveModelCategory_def]
  -- The left-induced constructor creates weak equivalences by inverse image.
  exact inverseImage_weakEquivalences_objectRestriction D M

/-- Injective cofibrations are levelwise. -/
theorem cofibrations_accessibleInjectiveModelCategory :
    @cofibrations _ _ (accessibleInjectiveModelCategory D M).categoryWithCofibrations =
      (cofibrations M).functorCategory D := by
  rw [accessibleInjectiveModelCategory_def]
  -- The left-induced constructor creates cofibrations by inverse image.
  exact inverseImage_cofibrations_objectRestriction D M

/-- Injective fibrations lift against levelwise trivial cofibrations. -/
theorem fibrations_accessibleInjectiveModelCategory :
    @fibrations _ _ (accessibleInjectiveModelCategory D M).categoryWithFibrations =
      ((trivialCofibrations M).functorCategory D).rlp := by
  rw [accessibleInjectiveModelCategory_def]
  -- The left-induced constructor defines fibrations by this lifting class.
  change ((trivialCofibrations (∀ _ : D, M)).inverseImage (objectRestriction D M)).rlp = _
  rw [inverseImage_trivialCofibrations_objectRestriction]

/-- Injective trivial cofibrations are levelwise. -/
theorem trivialCofibrations_accessibleInjectiveModelCategory :
    @trivialCofibrations _ _ (accessibleInjectiveModelCategory D M).categoryWithCofibrations
      (accessibleInjectiveModelCategory D M).categoryWithWeakEquivalences =
        (trivialCofibrations M).functorCategory D := by
  let _ : ModelCategory (D ⥤ M) := accessibleInjectiveModelCategory D M
  -- Trivial cofibrations are the intersection of cofibrations and weak equivalences.
  change cofibrations (D ⥤ M) ⊓ weakEquivalences (D ⥤ M) = _
  rw [cofibrations_accessibleInjectiveModelCategory,
    weakEquivalences_accessibleInjectiveModelCategory]
  ext X Y f
  exact ⟨fun h d => ⟨h.1 d, h.2 d⟩, fun h => ⟨fun d => (h d).1, fun d => (h d).2⟩⟩

/-- Injective trivial fibrations lift against levelwise cofibrations. -/
theorem trivialFibrations_accessibleInjectiveModelCategory :
    @trivialFibrations _ _ (accessibleInjectiveModelCategory D M).categoryWithFibrations
      (accessibleInjectiveModelCategory D M).categoryWithWeakEquivalences =
        ((cofibrations M).functorCategory D).rlp := by
  let _ : ModelCategory (D ⥤ M) := accessibleInjectiveModelCategory D M
  rw [← cofibrations_rlp (D ⥤ M), cofibrations_accessibleInjectiveModelCategory]

end HomotopicalAlgebra
