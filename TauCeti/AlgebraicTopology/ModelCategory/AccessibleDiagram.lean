/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Diagram
public import TauCeti.CategoryTheory.Comma.StructuredArrow.KanExtension
public import TauCeti.AlgebraicTopology.ModelCategory.DerivedColimits
public import TauCeti.AlgebraicTopology.ModelCategory.DerivedLimits
public import TauCeti.AlgebraicTopology.ModelCategory.DerivedKan
public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleInduced
public import TauCeti.AlgebraicTopology.ModelCategory.Pi
public import TauCeti.AlgebraicTopology.ModelCategory.Proper
public import TauCeti.AlgebraicTopology.ModelCategory.QuillenEquivalenceClosure
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Accessible projective and injective diagram model structures

For an accessible model category `M` and a small category `D`, this file constructs the
projective and injective model structures on `D ⥤ M`. The projective weak equivalences and
fibrations are levelwise; the injective weak equivalences and cofibrations are levelwise. Both
structures are accessible, and all five morphism classes of each structure are computed.
Projective cofibrations are levelwise cofibrations and injective fibrations are levelwise
fibrations. The identity adjunction from the projective to the injective structure is a Quillen
equivalence, and both structures inherit left and right properness from the base.

When the relevant Kan extensions exist, left and right Kan extension along an index functor give
Quillen adjunctions for the projective and injective structures respectively. A base Quillen
adjunction also gives Quillen adjunctions by postcomposition for both structures.

The colimit-constant adjunction is Quillen for the projective structure, and the
constant-limit adjunction is Quillen for the injective structure. Their derived adjunctions compute
homotopy colimits and limits. Ordinary (co)limit (co)cones of projectively cofibrant and injectively
fibrant diagrams exhibit these homotopy (co)limits, and the standard cofibrant and fibrant
resolutions are levelwise trivial in the required classes. The Kan adjunctions likewise detect
homotopy left and right Kan extensions by projectively cofibrant and injectively fibrant
replacement, in one-resolution, every-resolution, and some-resolution forms.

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
* `isQuillenEquivalence_id_accessibleProjectiveModelCategory_accessibleInjectiveModelCategory`:
  the identity Quillen equivalence between the two structures.
* `isQuillen_lanAdjunction_accessibleProjectiveModelCategory` and
  `isQuillen_ranAdjunction_accessibleInjectiveModelCategory`: Kan extension and restriction form
  Quillen adjunctions for the projective and injective structures.
* `isQuillen_whiskerRight_accessibleProjectiveModelCategory` and
  `isQuillen_whiskerRight_accessibleInjectiveModelCategory`: postcomposition with a base Quillen
  adjunction gives Quillen adjunctions for both structures.
* `isQuillen_colimConstAdj_accessibleProjectiveModelCategory` and
  `isQuillen_constLimAdj_accessibleInjectiveModelCategory`: the two derived-adjunction inputs.
* `isHomotopyLeftKanExtension_iff_isHomotopyColimitCocone` and
  `isHomotopyRightKanExtension_iff_isHomotopyLimitCone`: pointwise criteria on comma
  categories.
* `isHomotopyLeftKanExtension_iff_isHomotopyColimitCocone_of_localization` and
  `isHomotopyRightKanExtension_iff_isHomotopyLimitCone_of_localization`: the pointwise
  criteria for arbitrary localizations.
* The ordinary-colimit and ordinary-limit exhibited-(co)cone theorems, and the exact levelwise
  trivial-fibration and trivial-cofibration statements for the standard replacements.
* Final-restriction preservation and compatibility of homotopy colimits with homotopy left Kan
  extensions along product projections.
* `HomotopicalAlgebra.isLeftProper_accessibleProjectiveModelCategory`,
  `HomotopicalAlgebra.isLeftProper_accessibleInjectiveModelCategory`,
  `HomotopicalAlgebra.isRightProper_accessibleProjectiveModelCategory` and
  `HomotopicalAlgebra.isRightProper_accessibleInjectiveModelCategory`: properness inherited from
  the base model category.

## References

* K. Hess, M. Kędziorek, E. Riehl and B. Shipley, *A necessary and sufficient condition for
  induced model structures*, Theorem 3.4.1.
* J. Lurie, *Higher topos theory*, Propositions A.2.8.2 and A.2.8.7 and Remarks
  A.2.8.4–A.2.8.6.
* The componentwise Kan/lifting argument is modelled on
  `TauCeti/AlgebraicTopology/ModelCategory/Projective/Diagram.lean`.
-/

public section

namespace HomotopicalAlgebra

open CategoryTheory Limits MorphismProperty CategoryTheory.Localization

universe wK w w' v v' u u' vH uH vHJ uHJ vHD uHD vHD' uHD'

variable (D : Type w) [SmallCategory D] (J : Type uHJ) [Category.{vHJ} J]
  (M : Type u) [Category.{v} M]
  [ModelCategory M] [hM : IsAccessibleModel.{w} M]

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
  rw [← trivialFibrations_llp M] at hp ⊢
  exact fun e => Projective.llp_evaluationLeftAdjoint D M (trivialFibrations M) d p hp e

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
  let _ : ModelCategory (D ⥤ M) :=
    @accessibleProjectiveModelCategory D _ M _ _ hM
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
  let _ : ModelCategory (D ⥤ M) :=
    @accessibleInjectiveModelCategory D _ M _ _ hM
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

/-- Projective cofibrations are levelwise cofibrations. -/
theorem cofibrations_accessibleProjectiveModelCategory_le :
    @cofibrations _ _ (accessibleProjectiveModelCategory D M).categoryWithCofibrations ≤
      (cofibrations M).functorCategory D := by
  rw [cofibrations_accessibleProjectiveModelCategory]
  intro X Y f hf d
  rw [← trivialFibrations_llp M]
  intro A B p hp
  apply ((evaluationAdjunctionLeft M d).hasLiftingProperty_iff f p).2
  apply hf
  intro e
  rw [← cofibrations_rlp M] at hp ⊢
  exact Projective.rlp_evaluationRightAdjoint D M (cofibrations M) d p hp e

/-- Injective fibrations are levelwise fibrations. -/
theorem fibrations_accessibleInjectiveModelCategory_le :
    @fibrations _ _ (accessibleInjectiveModelCategory D M).categoryWithFibrations ≤
      (fibrations M).functorCategory D := by
  rw [fibrations_accessibleInjectiveModelCategory]
  intro X Y f hf d
  rw [← trivialCofibrations_rlp M]
  intro A B i hi
  apply ((evaluationAdjunctionRight M d).hasLiftingProperty_iff i f).1
  apply hf
  intro e
  rw [← fibrations_llp M] at hi ⊢
  exact Projective.llp_evaluationLeftAdjoint D M (fibrations M) d i hi e

section AccessibleDerivedColimits

/-- For an accessible model category `M` and small `D`, the colimit-constant adjunction is Quillen
for the accessible projective diagram model structure. -/
theorem isQuillen_colimConstAdj_accessibleProjectiveModelCategory :
    @Adjunction.IsQuillen (D ⥤ M) _
      (accessibleProjectiveModelCategory D M).categoryWithCofibrations
      (accessibleProjectiveModelCategory D M).categoryWithWeakEquivalences
      M _ _ _ (colim : (D ⥤ M) ⥤ M) (Functor.const D : M ⥤ (D ⥤ M))
      (colimConstAdj (J := D) (C := M)) := by
  let _ : ModelCategory (D ⥤ M) := accessibleProjectiveModelCategory D M
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  constructor
  · intro X Y p hp
    rw [MorphismProperty.inverseImage_iff]
    rw [fibrations_accessibleProjectiveModelCategory]
    intro d
    simpa using hp
  · intro X Y p hp
    rw [MorphismProperty.inverseImage_iff]
    rw [trivialFibrations_accessibleProjectiveModelCategory]
    intro d
    simpa using hp

/-- The standard cofibrant resolution of a diagram is a levelwise trivial fibration in the
accessible projective structure. -/
theorem pResolutionObj_trivialFibration_accessibleProjectiveModelCategory (F : D ⥤ M) :
    (trivialFibrations M).functorCategory D
      (@CofibrantObject.HoCat.pResolutionObj (D ⥤ M) _
        (accessibleProjectiveModelCategory D M) F) := by
  let _ : ModelCategory (D ⥤ M) := accessibleProjectiveModelCategory D M
  rw [← trivialFibrations_accessibleProjectiveModelCategory]
  exact ⟨(fibration_iff _).1 inferInstance, (weakEquivalence_iff _).1 inferInstance⟩

variable {H : Type uH} [Category.{vH} H] {HJ : Type uHJ} [Category.{vHJ} HJ]
  (L : M ⥤ H) [L.IsLocalization (weakEquivalences M)]
  (LJ : (D ⥤ M) ⥤ HJ) [LJ.IsLocalization ((weakEquivalences M).functorCategory D)]

/-- The ordinary colimit cocone of a projectively cofibrant diagram exhibits a homotopy colimit. -/
theorem isHomotopyColimitCocone_colimitCocone_of_isCofibrant_accessibleProjectiveModelCategory
    {F : D ⥤ M}
    (hF : @IsCofibrant (D ⥤ M) _
      (accessibleProjectiveModelCategory D M).categoryWithCofibrations _ F) :
    IsHomotopyColimitCocone (weakEquivalences M) L LJ (colimit.cocone F) := by
  let _ : ModelCategory (D ⥤ M) := accessibleProjectiveModelCategory D M
  let _ := isQuillen_colimConstAdj_accessibleProjectiveModelCategory D M
  apply (Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L LJ (weakEquivalences_accessibleProjectiveModelCategory D M)
    (𝟙 F) inferInstance hF (colimit.cocone F)).2
  have hq : colimit.desc F ((Cocone.precompose (𝟙 F)).obj (colimit.cocone F)) =
      𝟙 (colimit F) := by
    apply colimit.hom_ext
    intro j
    simp
  rw [hq]
  infer_instance

end AccessibleDerivedColimits

section AccessibleDerivedLimits

/-- For an accessible model category `M` and small `D`, the constant-limit adjunction is Quillen
for the accessible injective diagram model structure. -/
theorem isQuillen_constLimAdj_accessibleInjectiveModelCategory :
    @Adjunction.IsQuillen M _ _ _ (D ⥤ M) _
      (accessibleInjectiveModelCategory D M).categoryWithCofibrations
      (accessibleInjectiveModelCategory D M).categoryWithWeakEquivalences
      (Functor.const D : M ⥤ (D ⥤ M)) (lim : (D ⥤ M) ⥤ M)
      (constLimAdj (J := D) (C := M)) := by
  let _ : ModelCategory (D ⥤ M) := accessibleInjectiveModelCategory D M
  rw [Adjunction.isQuillen_iff_isLeftQuillen]
  constructor
  · intro X Y p hp
    rw [MorphismProperty.inverseImage_iff]
    rw [cofibrations_accessibleInjectiveModelCategory]
    intro d
    simpa using hp
  · intro X Y p hp
    rw [MorphismProperty.inverseImage_iff]
    rw [trivialCofibrations_accessibleInjectiveModelCategory]
    intro d
    simpa using hp

/-- The standard fibrant resolution of a diagram is a levelwise trivial cofibration in the
accessible injective structure. -/
theorem iResolutionObj_trivialCofibration_accessibleInjectiveModelCategory (F : D ⥤ M) :
    (trivialCofibrations M).functorCategory D
      (@FibrantObject.HoCat.iResolutionObj (D ⥤ M) _
        (accessibleInjectiveModelCategory D M) F) := by
  let _ : ModelCategory (D ⥤ M) := accessibleInjectiveModelCategory D M
  rw [← trivialCofibrations_accessibleInjectiveModelCategory]
  exact ⟨(cofibration_iff _).1 inferInstance, (weakEquivalence_iff _).1 inferInstance⟩

variable {H : Type uH} [Category.{vH} H] {HJ : Type uHJ} [Category.{vHJ} HJ]
  (L : M ⥤ H) [L.IsLocalization (weakEquivalences M)]
  (LJ : (D ⥤ M) ⥤ HJ) [LJ.IsLocalization ((weakEquivalences M).functorCategory D)]

/-- The ordinary limit cone of an injectively fibrant diagram exhibits a homotopy limit. -/
theorem isHomotopyLimitCone_limitCone_of_isFibrant_accessibleInjectiveModelCategory
    {F : D ⥤ M}
    (hF : @IsFibrant (D ⥤ M) _
      (accessibleInjectiveModelCategory D M).categoryWithFibrations _ F) :
    IsHomotopyLimitCone (weakEquivalences M) L LJ (limit.cone F) := by
  let _ : ModelCategory (D ⥤ M) := accessibleInjectiveModelCategory D M
  let _ := isQuillen_constLimAdj_accessibleInjectiveModelCategory D M
  apply (Quillen.isHomotopyLimitCone_iff_weakEquivalence_limit_lift_comp_limMap
    L LJ (weakEquivalences_accessibleInjectiveModelCategory D M)
    (𝟙 F) inferInstance hF (limit.cone F)).2
  have hq : limit.lift F (limit.cone F) ≫ limMap (𝟙 F) = 𝟙 (limit F) := by
    rw [limit.lift_cone]
    apply limit.hom_ext
    intro j
    simp
  rw [hq, weakEquivalence_iff]
  apply MorphismProperty.id_mem

end AccessibleDerivedLimits

section KanRestriction

variable (D' : Type w') [SmallCategory D'] [hM' : IsAccessibleModel.{w'} M] (f : D ⥤ D')

/-- If every diagram in an accessible model category `M` has a left Kan extension along a
functor `f` between small categories, then `f.lanAdjunction M` is a Quillen adjunction between
the accessible projective diagram model structures. -/
theorem isQuillen_lanAdjunction_accessibleProjectiveModelCategory
    [∀ X : D ⥤ M, f.HasLeftKanExtension X] :
    @Adjunction.IsQuillen (D ⥤ M) _
      (@accessibleProjectiveModelCategory D _ M _ _
        hM).categoryWithCofibrations
      (@accessibleProjectiveModelCategory D _ M _ _
        hM).categoryWithWeakEquivalences (D' ⥤ M) _
      (@accessibleProjectiveModelCategory D' _ M _ _ hM').categoryWithCofibrations
      (@accessibleProjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences
      f.lan ((Functor.whiskeringLeft D D' M).obj f) (f.lanAdjunction M) := by
  let _ : ModelCategory (D ⥤ M) :=
    @accessibleProjectiveModelCategory D _ M _ _ hM
  let _ : ModelCategory (D' ⥤ M) := @accessibleProjectiveModelCategory D' _ M _ _ hM'
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  constructor
  · intro X Y p hp
    rw [MorphismProperty.inverseImage_iff]
    rw [fibrations_accessibleProjectiveModelCategory] at hp ⊢
    intro d
    simpa only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app] using hp (f.obj d)
  · intro X Y p hp
    rw [MorphismProperty.inverseImage_iff]
    rw [trivialFibrations_accessibleProjectiveModelCategory] at hp ⊢
    intro d
    simpa only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app] using hp (f.obj d)

/-- If every diagram in an accessible model category `M` has a right Kan extension along a
functor `f` between small categories, then `f.ranAdjunction M` is a Quillen adjunction between
the accessible injective diagram model structures. -/
theorem isQuillen_ranAdjunction_accessibleInjectiveModelCategory
    [∀ X : D ⥤ M, f.HasRightKanExtension X] :
    @Adjunction.IsQuillen (D' ⥤ M) _
      (@accessibleInjectiveModelCategory D' _ M _ _ hM').categoryWithCofibrations
      (@accessibleInjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences (D ⥤ M) _
      (@accessibleInjectiveModelCategory D _ M _ _
        hM).categoryWithCofibrations
      (@accessibleInjectiveModelCategory D _ M _ _
        hM).categoryWithWeakEquivalences
      ((Functor.whiskeringLeft D D' M).obj f) f.ran (f.ranAdjunction M) := by
  let _ : ModelCategory (D ⥤ M) :=
    @accessibleInjectiveModelCategory D _ M _ _ hM
  let _ : ModelCategory (D' ⥤ M) := @accessibleInjectiveModelCategory D' _ M _ _ hM'
  rw [Adjunction.isQuillen_iff_isLeftQuillen]
  constructor
  · intro X Y p hp
    rw [MorphismProperty.inverseImage_iff]
    rw [cofibrations_accessibleInjectiveModelCategory] at hp ⊢
    intro d
    simpa only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app] using hp (f.obj d)
  · intro X Y p hp
    rw [MorphismProperty.inverseImage_iff]
    rw [trivialCofibrations_accessibleInjectiveModelCategory] at hp ⊢
    intro d
    simpa only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app] using hp (f.obj d)

end KanRestriction
section FinalRestriction

variable (D' : Type w') [SmallCategory D'] [hM' : IsAccessibleModel.{w'} M]
  {H : Type uH} [Category.{vH} H] {HD : Type uHD} [Category.{vHD} HD]
  {HD' : Type uHD'} [Category.{vHD'} HD']
  (L : M ⥤ H) [L.IsLocalization (weakEquivalences M)]
  (LD : (D ⥤ M) ⥤ HD) [LD.IsLocalization ((weakEquivalences M).functorCategory D)]
  (LD' : (D' ⥤ M) ⥤ HD') [LD'.IsLocalization ((weakEquivalences M).functorCategory D')]

include hM hM' in
/-- **ModelCategories §6.2.5.** Restriction along a right adjoint preserves homotopy-colimit
cocones in the accessible projective diagram model structures. -/
theorem isHomotopyColimitCocone_whisker_of_isRightAdjoint_accessibleProjectiveModelCategory
    (u : D' ⥤ D) [u.IsRightAdjoint] {F : D ⥤ M} (c : Cocone F)
    (h : IsHomotopyColimitCocone (weakEquivalences M) L LD c) :
    IsHomotopyColimitCocone (weakEquivalences M) L LD' (c.whisker u) := by
  let _ : IsLocallyPresentable.{w'} M := hM'.isLocallyPresentable
  let _ : ModelCategory (D ⥤ M) := @accessibleProjectiveModelCategory D _ M _ _ hM
  let _ : ModelCategory (D' ⥤ M) := @accessibleProjectiveModelCategory D' _ M _ _ hM'
  let _ := @isQuillen_colimConstAdj_accessibleProjectiveModelCategory D _ M _ _ hM
  let _ := @isQuillen_colimConstAdj_accessibleProjectiveModelCategory D' _ M _ _ hM'
  let adj := Adjunction.ofIsRightAdjoint u
  let _ : (adj.whiskerLeft M).IsQuillen := by
    rw [Adjunction.isQuillen_iff_isRightQuillen]
    constructor
    · intro X Y p hp
      rw [MorphismProperty.inverseImage_iff]
      rw [fibrations_accessibleProjectiveModelCategory] at hp ⊢
      intro j; simpa only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app] using
        hp (u.leftAdjoint.obj j)
    · intro X Y p hp
      rw [MorphismProperty.inverseImage_iff]
      rw [trivialFibrations_accessibleProjectiveModelCategory] at hp ⊢
      intro j; simpa only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app] using
        hp (u.leftAdjoint.obj j)
  let _ : Functor.IsLeftQuillen ((Functor.whiskeringLeft D' D M).obj u) :=
    Adjunction.IsQuillen.isLeftQuillen (adj.whiskerLeft M)
  exact Quillen.isHomotopyColimitCocone_whisker_of_isRightAdjoint L LD LD'
    (@weakEquivalences_accessibleProjectiveModelCategory D _ M _ _ hM)
    (@weakEquivalences_accessibleProjectiveModelCategory D' _ M _ _ hM') u c h

end FinalRestriction
noncomputable section

section CommaRestriction

variable (D' : Type w') [SmallCategory D'] [hMmax : IsAccessibleModel.{max w w'} M]
  (f : D ⥤ D') (d' : D')

/-- Restriction along the `ULiftHom` costructured-arrow projection preserves projectively
cofibrant diagrams. -/
theorem isCofibrant_restrict_costructuredArrowProj_accessibleProjectiveModelCategory
    {F : D ⥤ M}
    (hF : @IsCofibrant (D ⥤ M) _
      (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithCofibrations _ F) :
    @IsCofibrant (ULiftHom.{w'} (CostructuredArrow f d') ⥤ M) _
      (@accessibleProjectiveModelCategory _ _ M _ _ hMmax).categoryWithCofibrations _
      ((Functor.whiskeringLeft _ D M).obj
        (ULiftHom.down ⋙ CostructuredArrow.proj f d') |>.obj F) := by
  let e : ULiftHom.{w'} (CostructuredArrow f d') ⥤ CostructuredArrow f d' := ULiftHom.down
  let _ : e.IsEquivalence := ULiftHom.equiv.isEquivalence_inverse
  let _ : IsLocallyPresentable.{max w w'} M := hMmax.isLocallyPresentable
  let _ : ModelCategory (D ⥤ M) :=
    @accessibleProjectiveModelCategory D _ M _ _ hM
  let _ (d : D) : HasLimitsOfShape
      (StructuredArrow d (e ⋙ CostructuredArrow.proj f d')) M :=
    HasLimitsOfShape.of_small M _
  let _ : ModelCategory (ULiftHom.{w'} (CostructuredArrow f d') ⥤ M) :=
    @accessibleProjectiveModelCategory _ _ M _ _ hMmax
  simp only [Functor.whiskeringLeft_obj_obj]
  rw [isCofibrant_iff_of_isInitial
    (Functor.whiskerLeft (e ⋙ CostructuredArrow.proj f d')
      ((Functor.isInitialConst D initialIsInitial).to F))
    (Functor.isInitialConst _ initialIsInitial)]
  rw [cofibration_iff, cofibrations_accessibleProjectiveModelCategory]
  intro X Y τ hτ
  have h := ((e ⋙ CostructuredArrow.proj f d').ranAdjunction M).hasLiftingProperty_iff
    ((Functor.isInitialConst D initialIsInitial).to F) τ
  simp only [Functor.whiskeringLeft_obj_map] at h
  rw [h]
  have hτ' : (trivialFibrations M).functorCategory D
      ((e ⋙ CostructuredArrow.proj f d').ran.map τ) := fun d =>
    trivialFibrations_ran_comp_costructuredArrowProj f d' e τ hτ d
  have hi : ((trivialFibrations M).functorCategory D).llp
      ((Functor.isInitialConst D initialIsInitial).to F) := by
    have hc : @Cofibration (D ⥤ M) _ _ _
        ((Functor.isInitialConst D initialIsInitial).to F)
        (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithCofibrations :=
      (isCofibrant_iff_of_isInitial ((Functor.isInitialConst D initialIsInitial).to F)
        (Functor.isInitialConst D initialIsInitial)).1 hF
    rw [cofibration_iff, cofibrations_accessibleProjectiveModelCategory] at hc
    exact hc
  exact hi _ hτ'

/-- Restriction along the `ULiftHom` structured-arrow projection preserves injectively fibrant
diagrams. -/
theorem isFibrant_restrict_structuredArrowProj_accessibleInjectiveModelCategory
    {F : D ⥤ M} (hF : @IsFibrant (D ⥤ M) _
      (@accessibleInjectiveModelCategory D _ M _ _ hM).categoryWithFibrations _ F) :
    @IsFibrant (ULiftHom.{w'} (StructuredArrow d' f) ⥤ M) _
      (@accessibleInjectiveModelCategory _ _ M _ _ hMmax).categoryWithFibrations _
      ((Functor.whiskeringLeft _ D M).obj
        (ULiftHom.down ⋙ StructuredArrow.proj d' f) |>.obj F) := by
  let e : ULiftHom.{w'} (StructuredArrow d' f) ⥤ StructuredArrow d' f := ULiftHom.down
  let _ : e.IsEquivalence := ULiftHom.equiv.isEquivalence_inverse
  let _ : IsLocallyPresentable.{max w w'} M := hMmax.isLocallyPresentable
  let _ := @accessibleInjectiveModelCategory D _ M _ _ hM
  let _ (d : D) :=
    HasColimitsOfShape.of_small M (CostructuredArrow (e ⋙ StructuredArrow.proj d' f) d)
  let _ := accessibleInjectiveModelCategory (ULiftHom.{w'} (StructuredArrow d' f)) M
  simp only [Functor.whiskeringLeft_obj_obj]
  rw [isFibrant_iff_of_isTerminal
    (Functor.whiskerLeft (e ⋙ StructuredArrow.proj d' f)
      ((Functor.isTerminalConst D terminalIsTerminal).from F))
    (Functor.isTerminalConst _ terminalIsTerminal)]
  rw [fibration_iff, fibrations_accessibleInjectiveModelCategory]
  intro X Y τ hτ
  have h := ((e ⋙ StructuredArrow.proj d' f).lanAdjunction M).hasLiftingProperty_iff τ
    ((Functor.isTerminalConst D terminalIsTerminal).from F)
  simp only [Functor.whiskeringLeft_obj_map] at h
  rw [← h]
  have hf := (isFibrant_iff_of_isTerminal
    ((Functor.isTerminalConst D terminalIsTerminal).from F)
    (Functor.isTerminalConst D terminalIsTerminal)).1 hF
  rw [fibration_iff, fibrations_accessibleInjectiveModelCategory] at hf
  exact hf _ (fun d => trivialCofibrations_lan_comp_structuredArrowProj f d' e τ hτ d)

end CommaRestriction

section AccessibleDerivedKan

variable (D' : Type w') [SmallCategory D'] [hM' : IsAccessibleModel.{w'} M] (f : D ⥤ D')
  {H : Type uH} [Category.{vH} H] {HJ : Type uHJ} [Category.{vHJ} HJ]
  {HD' : Type uHD'} [Category.{vHD'} HD']
  (L : M ⥤ H) [L.IsLocalization (weakEquivalences M)]
  (LD : (D ⥤ M) ⥤ HJ) [LD.IsLocalization ((weakEquivalences M).functorCategory D)]
  (LD' : (D' ⥤ M) ⥤ HD') [LD'.IsLocalization ((weakEquivalences M).functorCategory D')]

section Projective

variable [∀ X : D ⥤ M, f.HasLeftKanExtension X]

include hM hM'

/-- The projective model structure on the source diagram category. -/
local instance projectiveSourceModelCategory : ModelCategory (D ⥤ M) :=
  @accessibleProjectiveModelCategory D _ M _ _ hM
/-- The projective model structure on the target diagram category. -/
local instance projectiveTargetModelCategory : ModelCategory (D' ⥤ M) :=
  @accessibleProjectiveModelCategory D' _ M _ _ hM'
/-- The source diagram localization, regarded at projective weak equivalences. -/
local instance projectiveSourceLocalization : LD.IsLocalization (weakEquivalences (D ⥤ M)) :=
  Quillen.isLocalization_diagram_of_levelwise LD
    (@weakEquivalences_accessibleProjectiveModelCategory D _ M _ _ hM)
/-- The target diagram localization, regarded at projective weak equivalences. -/
local instance projectiveTargetLocalization : LD'.IsLocalization (weakEquivalences (D' ⥤ M)) :=
  Quillen.isLocalization_diagram_of_levelwise LD'
    (@weakEquivalences_accessibleProjectiveModelCategory D' _ M _ _ hM')
/-- A candidate is a homotopy left Kan extension for the projective structures exactly when one
projectively cofibrant replacement has weak-equivalent induced map. -/
theorem isHomotopyLeftKanExtension_iff_weakEquivalence_projective
    {F : D ⥤ M} {G : D' ⥤ M} (η : F ⟶
      (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G)
    {F' : D ⥤ M} (τ : F' ⟶ F)
    (hτ : @WeakEquivalence (D ⥤ M) _ _ _ τ
        (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithWeakEquivalences)
    (hF' : @IsCofibrant (D ⥤ M) _
      (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithCofibrations _ F') :
    IsHomotopyLeftKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f) LD' LD η ↔
      @WeakEquivalence (D' ⥤ M) _ _ _ (f.lan.map τ ≫ ((f.lanAdjunction M).homEquiv F G).symm η)
        (@accessibleProjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences := by
  exact @Quillen.isHomotopyLeftKanExtension_iff_weakEquivalence
    _ _ _ _ _ _ _ _ _ _ LD _ LD' _ (restrictionLocalizerMorphism (weakEquivalences M) f) _
    (f.lanAdjunction M)
    (@isQuillen_lanAdjunction_accessibleProjectiveModelCategory D _ M _ _ hM D' _ hM' f
      inferInstance) _ _ η _ τ hτ hF'

/-- The standard projectively cofibrant resolution computes an exhibited homotopy left Kan
extension. -/
theorem weakEquivalence_leftKan_cofibrant_resolution_projective
    {F : D ⥤ M} {G : D' ⥤ M} (η : F ⟶
      (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G)
    (h : IsHomotopyLeftKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f)
      LD' LD η) :
    @WeakEquivalence (D' ⥤ M) _ _ _ (f.lan.map (@CofibrantObject.HoCat.pResolutionObj (D ⥤ M) _
        (@accessibleProjectiveModelCategory D _ M _ _ hM) F) ≫
        ((f.lanAdjunction M).homEquiv F G).symm η)
        (@accessibleProjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences := by
  exact (isHomotopyLeftKanExtension_iff_weakEquivalence_projective
      (hM := hM) (hM' := hM') D M D' f LD LD' η
    (@CofibrantObject.HoCat.pResolutionObj (D ⥤ M) _
      (@accessibleProjectiveModelCategory D _ M _ _ hM) F) inferInstance inferInstance).1 h

/-- Every projectively cofibrant resolution detects a homotopy left Kan extension. -/
theorem isHomotopyLeftKanExtension_iff_forall_cofibrant_resolution_projective
    {F : D ⥤ M} {G : D' ⥤ M} (η : F ⟶
      (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G) :
    IsHomotopyLeftKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f) LD' LD η ↔
      ∀ {F' : D ⥤ M} (τ : F' ⟶ F),
        @IsCofibrant (D ⥤ M) _
          (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithCofibrations _ F' →
        @WeakEquivalence (D ⥤ M) _ _ _ τ
        (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithWeakEquivalences →
        @WeakEquivalence (D' ⥤ M) _ _ _ (f.lan.map τ ≫ ((f.lanAdjunction M).homEquiv F G).symm η)
        (@accessibleProjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences := by
  constructor
  · intro h F' τ hF' hτ
    exact (isHomotopyLeftKanExtension_iff_weakEquivalence_projective
      (hM := hM) (hM' := hM') D M D' f LD LD' η τ hτ hF').1 h
  · intro h
    apply (isHomotopyLeftKanExtension_iff_weakEquivalence_projective
      (hM := hM) (hM' := hM') D M D' f LD LD' η
      (@CofibrantObject.HoCat.pResolutionObj (D ⥤ M) _
        (@accessibleProjectiveModelCategory D _ M _ _ hM) F) inferInstance inferInstance).2
    exact h _ inferInstance inferInstance

/-- Some projectively cofibrant resolution detects a homotopy left Kan extension. -/
theorem isHomotopyLeftKanExtension_iff_exists_cofibrant_resolution_projective
    {F : D ⥤ M} {G : D' ⥤ M} (η : F ⟶
      (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G) :
    IsHomotopyLeftKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f) LD' LD η ↔
      ∃ (F' : D ⥤ M) (τ : F' ⟶ F),
        @IsCofibrant (D ⥤ M) _
          (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithCofibrations _ F' ∧
        @WeakEquivalence (D ⥤ M) _ _ _ τ
        (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithWeakEquivalences ∧
        @WeakEquivalence (D' ⥤ M) _ _ _ (f.lan.map τ ≫ ((f.lanAdjunction M).homEquiv F G).symm η)
        (@accessibleProjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences := by
  constructor
  · intro h
    exact ⟨CofibrantObject.HoCat.resolutionObj F, CofibrantObject.HoCat.pResolutionObj F,
      inferInstance, inferInstance, (isHomotopyLeftKanExtension_iff_weakEquivalence_projective
      (hM := hM) (hM' := hM') D M D' f LD LD' η
        (@CofibrantObject.HoCat.pResolutionObj (D ⥤ M) _
          (@accessibleProjectiveModelCategory D _ M _ _ hM) F) inferInstance inferInstance).1 h⟩
  · rintro ⟨F', τ, hF', hτ, hq⟩
    exact (isHomotopyLeftKanExtension_iff_weakEquivalence_projective
      (hM := hM) (hM' := hM') D M D' f LD LD' η τ hτ hF').2 hq

include LD LD' in
/-- The some-resolution and every-resolution projective left Kan criteria are equivalent. -/
theorem exists_leftKan_cofibrant_resolution_iff_forall_projective
    {F : D ⥤ M} {G : D' ⥤ M} (η : F ⟶
      (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G) :
    (∃ (F' : D ⥤ M) (τ : F' ⟶ F),
      @IsCofibrant (D ⥤ M) _
        (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithCofibrations _ F' ∧
      @WeakEquivalence (D ⥤ M) _ _ _ τ
        (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithWeakEquivalences ∧
      @WeakEquivalence (D' ⥤ M) _ _ _ (f.lan.map τ ≫ ((f.lanAdjunction M).homEquiv F G).symm η)
        (@accessibleProjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences) ↔
    ∀ {F' : D ⥤ M} (τ : F' ⟶ F),
      @IsCofibrant (D ⥤ M) _
        (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithCofibrations _ F' →
      @WeakEquivalence (D ⥤ M) _ _ _ τ
        (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithWeakEquivalences →
      @WeakEquivalence (D' ⥤ M) _ _ _ (f.lan.map τ ≫ ((f.lanAdjunction M).homEquiv F G).symm η)
        (@accessibleProjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences := by
  exact (isHomotopyLeftKanExtension_iff_exists_cofibrant_resolution_projective
    (hM := hM) (hM' := hM') D M D' f LD LD' η).symm.trans
    (isHomotopyLeftKanExtension_iff_forall_cofibrant_resolution_projective
      (hM := hM) (hM' := hM') D M D' f LD LD' η)

/-- The left Kan unit of a projectively cofibrant diagram exhibits a homotopy left Kan extension. -/
theorem isHomotopyLeftKanExtension_unit_of_isCofibrant_projective
    {F : D ⥤ M}
    (hF : @IsCofibrant (D ⥤ M) _
      (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithCofibrations _ F) :
    IsHomotopyLeftKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f) LD' LD
      ((f.lanAdjunction M).unit.app F) := by
  apply (isHomotopyLeftKanExtension_iff_weakEquivalence_projective
      (hM := hM) (hM' := hM') D M D' f LD LD'
    ((f.lanAdjunction M).unit.app F) (𝟙 F)
    ((weakEquivalence_iff _).2 (MorphismProperty.id_mem _ _)) hF).2
  have hq : ((f.lanAdjunction M).homEquiv F (f.lan.obj F)).symm
      ((f.lanAdjunction M).unit.app F) = 𝟙 (f.lan.obj F) :=
    (f.lanAdjunction M).homEquiv_symm_unit F
  simp only [Functor.id_obj, hq, CategoryTheory.Functor.map_id, Category.comp_id]
  infer_instance

end Projective

section Injective

variable [∀ X : D ⥤ M, f.HasRightKanExtension X]

include hM hM'

/-- The injective model structure on the source diagram category. -/
local instance injectiveSourceModelCategory : ModelCategory (D ⥤ M) :=
  @accessibleInjectiveModelCategory D _ M _ _ hM
/-- The injective model structure on the target diagram category. -/
local instance injectiveTargetModelCategory : ModelCategory (D' ⥤ M) :=
  @accessibleInjectiveModelCategory D' _ M _ _ hM'
/-- The source diagram localization, regarded at injective weak equivalences. -/
local instance injectiveSourceLocalization : LD.IsLocalization (weakEquivalences (D ⥤ M)) :=
  Quillen.isLocalization_diagram_of_levelwise LD
    (@weakEquivalences_accessibleInjectiveModelCategory D _ M _ _ hM)
/-- The target diagram localization, regarded at injective weak equivalences. -/
local instance injectiveTargetLocalization : LD'.IsLocalization (weakEquivalences (D' ⥤ M)) :=
  Quillen.isLocalization_diagram_of_levelwise LD'
    (@weakEquivalences_accessibleInjectiveModelCategory D' _ M _ _ hM')
/-- A candidate is a homotopy right Kan extension for the injective structures exactly when one
injectively fibrant replacement has weak-equivalent induced map. -/
theorem isHomotopyRightKanExtension_iff_weakEquivalence_injective
    {G : D' ⥤ M} {F : D ⥤ M} (η :
      (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G ⟶ F)
    {F' : D ⥤ M} (τ : F ⟶ F')
    (hτ : @WeakEquivalence (D ⥤ M) _ _ _ τ
        (@accessibleInjectiveModelCategory D _ M _ _ hM).categoryWithWeakEquivalences)
    (hF' : @IsFibrant (D ⥤ M) _
      (@accessibleInjectiveModelCategory D _ M _ _ hM).categoryWithFibrations _ F') :
    IsHomotopyRightKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f) LD' LD η ↔
      @WeakEquivalence (D' ⥤ M) _ _ _ ((f.ranAdjunction M).homEquiv G F η ≫ f.ran.map τ)
        (@accessibleInjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences := by
  exact @Quillen.isHomotopyRightKanExtension_iff_weakEquivalence
    _ _ _ _ _ _ _ _ _ _ LD' _ LD _ (restrictionLocalizerMorphism (weakEquivalences M) f) _
    (f.ranAdjunction M)
    (@isQuillen_ranAdjunction_accessibleInjectiveModelCategory D _ M _ _ hM D' _ hM' f
      inferInstance) _ _ η _ τ hτ hF'

/-- The standard injectively fibrant resolution computes an exhibited homotopy right Kan
extension. -/
theorem weakEquivalence_rightKan_fibrant_resolution_injective
    {G : D' ⥤ M} {F : D ⥤ M} (η :
      (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G ⟶ F)
    (h : IsHomotopyRightKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f)
      LD' LD η) :
    @WeakEquivalence (D' ⥤ M) _ _ _ ((f.ranAdjunction M).homEquiv G F η ≫
        f.ran.map (@FibrantObject.HoCat.iResolutionObj (D ⥤ M) _
          (@accessibleInjectiveModelCategory D _ M _ _ hM) F))
        (@accessibleInjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences := by
  exact (isHomotopyRightKanExtension_iff_weakEquivalence_injective
      (hM := hM) (hM' := hM') D M D' f LD LD' η
    (@FibrantObject.HoCat.iResolutionObj (D ⥤ M) _
      (@accessibleInjectiveModelCategory D _ M _ _ hM) F) inferInstance inferInstance).1 h

/-- Every injectively fibrant resolution detects a homotopy right Kan extension. -/
theorem isHomotopyRightKanExtension_iff_forall_fibrant_resolution_injective
    {G : D' ⥤ M} {F : D ⥤ M} (η :
      (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G ⟶ F) :
    IsHomotopyRightKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f) LD' LD η ↔
      ∀ {F' : D ⥤ M} (τ : F ⟶ F'),
        @IsFibrant (D ⥤ M) _
          (@accessibleInjectiveModelCategory D _ M _ _ hM).categoryWithFibrations _ F' →
        @WeakEquivalence (D ⥤ M) _ _ _ τ
        (@accessibleInjectiveModelCategory D _ M _ _ hM).categoryWithWeakEquivalences →
        @WeakEquivalence (D' ⥤ M) _ _ _ ((f.ranAdjunction M).homEquiv G F η ≫ f.ran.map τ)
        (@accessibleInjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences := by
  constructor
  · intro h F' τ hF' hτ
    exact (isHomotopyRightKanExtension_iff_weakEquivalence_injective
      (hM := hM) (hM' := hM') D M D' f LD LD' η τ hτ hF').1 h
  · intro h
    apply (isHomotopyRightKanExtension_iff_weakEquivalence_injective
      (hM := hM) (hM' := hM') D M D' f LD LD' η
      (@FibrantObject.HoCat.iResolutionObj (D ⥤ M) _
        (@accessibleInjectiveModelCategory D _ M _ _ hM) F) inferInstance inferInstance).2
    exact h _ inferInstance inferInstance

/-- Some injectively fibrant resolution detects a homotopy right Kan extension. -/
theorem isHomotopyRightKanExtension_iff_exists_fibrant_resolution_injective
    {G : D' ⥤ M} {F : D ⥤ M} (η :
      (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G ⟶ F) :
    IsHomotopyRightKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f) LD' LD η ↔
      ∃ (F' : D ⥤ M) (τ : F ⟶ F'),
        @IsFibrant (D ⥤ M) _
          (@accessibleInjectiveModelCategory D _ M _ _ hM).categoryWithFibrations _ F' ∧
        @WeakEquivalence (D ⥤ M) _ _ _ τ
        (@accessibleInjectiveModelCategory D _ M _ _ hM).categoryWithWeakEquivalences ∧
        @WeakEquivalence (D' ⥤ M) _ _ _ ((f.ranAdjunction M).homEquiv G F η ≫ f.ran.map τ)
        (@accessibleInjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences := by
  constructor
  · intro h
    exact ⟨FibrantObject.HoCat.resolutionObj F, FibrantObject.HoCat.iResolutionObj F,
      inferInstance, inferInstance, (isHomotopyRightKanExtension_iff_weakEquivalence_injective
      (hM := hM) (hM' := hM') D M D' f LD LD' η
        (@FibrantObject.HoCat.iResolutionObj (D ⥤ M) _
          (@accessibleInjectiveModelCategory D _ M _ _ hM) F) inferInstance inferInstance).1 h⟩
  · rintro ⟨F', τ, hF', hτ, hq⟩
    exact (isHomotopyRightKanExtension_iff_weakEquivalence_injective
      (hM := hM) (hM' := hM') D M D' f LD LD' η τ hτ hF').2 hq

include LD LD' in
/-- The some-resolution and every-resolution injective right Kan criteria are equivalent. -/
theorem exists_rightKan_fibrant_resolution_iff_forall_injective
    {G : D' ⥤ M} {F : D ⥤ M} (η :
      (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G ⟶ F) :
    (∃ (F' : D ⥤ M) (τ : F ⟶ F'),
      @IsFibrant (D ⥤ M) _
        (@accessibleInjectiveModelCategory D _ M _ _ hM).categoryWithFibrations _ F' ∧
      @WeakEquivalence (D ⥤ M) _ _ _ τ
        (@accessibleInjectiveModelCategory D _ M _ _ hM).categoryWithWeakEquivalences ∧
      @WeakEquivalence (D' ⥤ M) _ _ _ ((f.ranAdjunction M).homEquiv G F η ≫ f.ran.map τ)
        (@accessibleInjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences) ↔
    ∀ {F' : D ⥤ M} (τ : F ⟶ F'),
      @IsFibrant (D ⥤ M) _
        (@accessibleInjectiveModelCategory D _ M _ _ hM).categoryWithFibrations _ F' →
      @WeakEquivalence (D ⥤ M) _ _ _ τ
        (@accessibleInjectiveModelCategory D _ M _ _ hM).categoryWithWeakEquivalences →
      @WeakEquivalence (D' ⥤ M) _ _ _ ((f.ranAdjunction M).homEquiv G F η ≫ f.ran.map τ)
        (@accessibleInjectiveModelCategory D' _ M _ _ hM').categoryWithWeakEquivalences := by
  exact (isHomotopyRightKanExtension_iff_exists_fibrant_resolution_injective
    (hM := hM) (hM' := hM') D M D' f LD LD' η).symm.trans
    (isHomotopyRightKanExtension_iff_forall_fibrant_resolution_injective
      (hM := hM) (hM' := hM') D M D' f LD LD' η)

/-- The right Kan counit of an injectively fibrant diagram exhibits a homotopy right Kan
extension. -/
theorem isHomotopyRightKanExtension_counit_of_isFibrant_injective
    {F : D ⥤ M}
    (hF : @IsFibrant (D ⥤ M) _
      (@accessibleInjectiveModelCategory D _ M _ _ hM).categoryWithFibrations _ F) :
    IsHomotopyRightKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f) LD' LD
      ((f.ranAdjunction M).counit.app F) := by
  apply (isHomotopyRightKanExtension_iff_weakEquivalence_injective
      (hM := hM) (hM' := hM') D M D' f LD LD'
    ((f.ranAdjunction M).counit.app F) (𝟙 F)
    ((weakEquivalence_iff _).2 (MorphismProperty.id_mem _ _)) hF).2
  have hq : (f.ranAdjunction M).homEquiv (f.ran.obj F) F
      ((f.ranAdjunction M).counit.app F) = 𝟙 (f.ran.obj F) := by
    apply ((f.ranAdjunction M).homEquiv _ _).symm.injective
    exact (Equiv.symm_apply_apply _ _).trans ((f.ranAdjunction M).homEquiv_symm_id F).symm
  simp only [Functor.id_obj, hq, CategoryTheory.Functor.map_id, Category.id_comp]
  infer_instance

end Injective

end AccessibleDerivedKan

section PointwiseKan

variable (D' : Type w') [SmallCategory D'] (f : D ⥤ D')
  [hM' : IsAccessibleModel.{w'} M] [hMmax : IsAccessibleModel.{max w w'} M]

section Localization

variable {H : Type uH} [Category.{vH} H] {HD : Type uHD} [Category.{vHD} HD]
  {HD' : Type uHD'} [Category.{vHD'} HD']
  (L : M ⥤ H) [L.IsLocalization (weakEquivalences M)]
  (LD : (D ⥤ M) ⥤ HD) [LD.IsLocalization ((weakEquivalences M).functorCategory D)]
  (LD' : (D' ⥤ M) ⥤ HD') [LD'.IsLocalization ((weakEquivalences M).functorCategory D')]

include hM hMmax in
omit hM' in
/-- A projectively cofibrant replacement detects the homotopy-colimit universal property of
the induced cocone at one object, on the small `ULiftHom` comma category. -/
theorem weakEquivalence_leftKan_app_iff_isHomotopyColimitCocone
    [∀ X : D ⥤ M, f.HasLeftKanExtension X] {F : D ⥤ M} {G : D' ⥤ M}
    (η : F ⟶ (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G)
    {F' : D ⥤ M} (τ : F' ⟶ F)
    (hτ : (weakEquivalences M).functorCategory D τ) (hF' : @IsCofibrant (D ⥤ M) _
      (@accessibleProjectiveModelCategory D _ M _ _ hM).categoryWithCofibrations _ F')
    (d' : D') :
    (weakEquivalences M)
        ((f.lan.map τ ≫ ((f.lanAdjunction M).homEquiv F G).symm η).app d') ↔
      IsHomotopyColimitCocone (weakEquivalences M) (weakEquivalences M).Q
        ((weakEquivalences M).functorCategory
          (ULiftHom.{w'} (CostructuredArrow f d'))).Q
        (((Functor.LeftExtension.mk G η).coconeAt d').whisker ULiftHom.down) := by
  let e : ULiftHom.{w'} (CostructuredArrow f d') ⥤ CostructuredArrow f d' := ULiftHom.down
  let _ : e.IsEquivalence := ULiftHom.equiv.isEquivalence_inverse
  let _ : IsLocallyPresentable.{max w w'} M := hMmax.isLocallyPresentable
  let _ (d'' : D') : HasColimitsOfShape (CostructuredArrow f d'') M :=
    HasColimitsOfShape.of_small M _
  let _ : f.HasPointwiseLeftKanExtension F' := fun d'' =>
    hasPointwiseLeftKanExtensionAt_costructuredArrowProj f d'' F'
  let _ := HasColimitsOfShape.of_small M (ULiftHom.{w'} (CostructuredArrow f d'))
  let commaMC : ModelCategory (ULiftHom.{w'} (CostructuredArrow f d') ⥤ M) :=
    @accessibleProjectiveModelCategory _ _ M _ _ hMmax
  let _ : ModelCategory (ULiftHom.{w'} (CostructuredArrow f d') ⥤ M) := commaMC
  let _ := isQuillen_colimConstAdj_accessibleProjectiveModelCategory
    (D := ULiftHom.{w'} (CostructuredArrow f d')) (M := M) (hM := hMmax)
  have hτd : @WeakEquivalence (ULiftHom.{w'} (CostructuredArrow f d') ⥤ M) _ _ _
      (Functor.whiskerLeft e (Functor.whiskerLeft (CostructuredArrow.proj f d') τ))
      commaMC.categoryWithWeakEquivalences := by
    rw [weakEquivalence_iff, weakEquivalences_accessibleProjectiveModelCategory
      (D := ULiftHom.{w'} (CostructuredArrow f d')) (M := M) (hM := hMmax)]
    exact fun j => hτ j.left
  have hF'd := @isCofibrant_restrict_costructuredArrowProj_accessibleProjectiveModelCategory
    D _ M _ _ hM D' _ hMmax f d' F' hF'
  have hc := Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    (weakEquivalences M).Q
    ((weakEquivalences M).functorCategory (ULiftHom.{w'} (CostructuredArrow f d'))).Q
    (weakEquivalences_accessibleProjectiveModelCategory
      (D := ULiftHom.{w'} (CostructuredArrow f d')) (M := M) (hM := hMmax))
    (Functor.whiskerLeft e (Functor.whiskerLeft (CostructuredArrow.proj f d') τ)) hτd hF'd
    (((Functor.LeftExtension.mk G η).coconeAt d').whisker e)
  rw [hc, weakEquivalence_iff,
    Functor.colimit_desc_precompose_whisker_coconeAt_mem_iff
      f (weakEquivalences M) τ η d' e
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit f F' d')]

include hM hMmax in
omit hM' in
/-- An injectively fibrant replacement detects the homotopy-limit universal property of the
induced cone at one object, on the small `ULiftHom` comma category. -/
theorem weakEquivalence_rightKan_app_iff_isHomotopyLimitCone
    [∀ X : D ⥤ M, f.HasRightKanExtension X] {G : D' ⥤ M} {F : D ⥤ M}
    (η : (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G ⟶ F)
    {F' : D ⥤ M} (τ : F ⟶ F')
    (hτ : (weakEquivalences M).functorCategory D τ) (hF' : @IsFibrant (D ⥤ M) _
      (@accessibleInjectiveModelCategory D _ M _ _ hM).categoryWithFibrations _ F')
    (d' : D') :
    (weakEquivalences M)
        (((f.ranAdjunction M).homEquiv G F η ≫ f.ran.map τ).app d') ↔
      IsHomotopyLimitCone (weakEquivalences M) (weakEquivalences M).Q
        ((weakEquivalences M).functorCategory (ULiftHom.{w'} (StructuredArrow d' f))).Q
        (((Functor.RightExtension.mk G η).coneAt d').whisker ULiftHom.down) := by
  let e : ULiftHom.{w'} (StructuredArrow d' f) ⥤ StructuredArrow d' f := ULiftHom.down
  let _ : e.IsEquivalence := ULiftHom.equiv.isEquivalence_inverse
  let _ : IsLocallyPresentable.{max w w'} M := hMmax.isLocallyPresentable
  let _ (d'' : D') : HasLimitsOfShape (StructuredArrow d'' f) M :=
    HasLimitsOfShape.of_small M _
  let _ : f.HasPointwiseRightKanExtension F' := fun d'' =>
    hasPointwiseRightKanExtensionAt_structuredArrowProj f d'' F'
  let _ := HasLimitsOfShape.of_small M (ULiftHom.{w'} (StructuredArrow d' f))
  let commaMC : ModelCategory (ULiftHom.{w'} (StructuredArrow d' f) ⥤ M) :=
    @accessibleInjectiveModelCategory _ _ M _ _ hMmax
  let _ : ModelCategory (ULiftHom.{w'} (StructuredArrow d' f) ⥤ M) := commaMC
  let _ := isQuillen_constLimAdj_accessibleInjectiveModelCategory
    (D := ULiftHom.{w'} (StructuredArrow d' f)) (M := M) (hM := hMmax)
  have hτd : @WeakEquivalence (ULiftHom.{w'} (StructuredArrow d' f) ⥤ M) _ _ _
      (Functor.whiskerLeft e (Functor.whiskerLeft (StructuredArrow.proj d' f) τ))
      commaMC.categoryWithWeakEquivalences := by
    rw [weakEquivalence_iff, weakEquivalences_accessibleInjectiveModelCategory
      (D := ULiftHom.{w'} (StructuredArrow d' f)) (M := M) (hM := hMmax)]
    exact fun j => hτ j.right
  have hF'd := @isFibrant_restrict_structuredArrowProj_accessibleInjectiveModelCategory
    D _ M _ _ hM D' _ hMmax f d' F' hF'
  have hc := Quillen.isHomotopyLimitCone_iff_weakEquivalence_limit_lift_comp_limMap
    (weakEquivalences M).Q
    ((weakEquivalences M).functorCategory (ULiftHom.{w'} (StructuredArrow d' f))).Q
    (weakEquivalences_accessibleInjectiveModelCategory
      (D := ULiftHom.{w'} (StructuredArrow d' f)) (M := M) (hM := hMmax))
    (Functor.whiskerLeft e (Functor.whiskerLeft (StructuredArrow.proj d' f) τ)) hτd hF'd
    (((Functor.RightExtension.mk G η).coneAt d').whisker e)
  rw [hc, weakEquivalence_iff,
    Functor.limit_lift_comp_limMap_whisker_coneAt_mem_iff
      f (weakEquivalences M) η τ d' e
      (Functor.isPointwiseRightKanExtensionRanCounit f F' d')]

include hM hM' hMmax in
/-- A left Kan candidate is a homotopy left Kan extension exactly when every induced cocone on
the small `ULiftHom` comma category is a homotopy colimit cocone. -/
theorem isHomotopyLeftKanExtension_iff_isHomotopyColimitCocone
    {F : D ⥤ M} {G : D' ⥤ M}
    (η : F ⟶ (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G) :
    IsHomotopyLeftKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f)
      ((weakEquivalences M).functorCategory D').Q
      ((weakEquivalences M).functorCategory D).Q η ↔
    ∀ d', IsHomotopyColimitCocone (weakEquivalences M) (weakEquivalences M).Q
      ((weakEquivalences M).functorCategory (ULiftHom.{w'} (CostructuredArrow f d'))).Q
      (((Functor.LeftExtension.mk G η).coconeAt d').whisker ULiftHom.down) := by
  let _ : IsLocallyPresentable.{max w w'} M := hMmax.isLocallyPresentable
  let _ (d' : D') : HasColimitsOfShape (CostructuredArrow f d') M :=
    HasColimitsOfShape.of_small M _
  let _ (d' : D') : HasColimitsOfShape (ULiftHom.{w'} (CostructuredArrow f d')) M :=
    HasColimitsOfShape.of_small M _
  let sourceMC : ModelCategory (D ⥤ M) := @accessibleProjectiveModelCategory D _ M _ _ hM
  let targetMC : ModelCategory (D' ⥤ M) := @accessibleProjectiveModelCategory D' _ M _ _ hM'
  let _ : ModelCategory (D ⥤ M) := sourceMC
  let _ : ModelCategory (D' ⥤ M) := targetMC
  let F' : D ⥤ M := @CofibrantObject.HoCat.resolutionObj (D ⥤ M) _ sourceMC F
  let τ : F' ⟶ F := @CofibrantObject.HoCat.pResolutionObj (D ⥤ M) _ sourceMC F
  have hτ : @WeakEquivalence (D ⥤ M) _ _ _ τ sourceMC.categoryWithWeakEquivalences :=
    inferInstance
  have hF' : @IsCofibrant (D ⥤ M) _ sourceMC.categoryWithCofibrations _ F' := inferInstance
  have hτ0 : (weakEquivalences M).functorCategory D τ := by
    rw [← weakEquivalences_accessibleProjectiveModelCategory (D := D) (M := M) (hM := hM),
      ← weakEquivalence_iff]
    exact hτ
  let q := f.lan.map τ ≫ ((f.lanAdjunction M).homEquiv F G).symm η
  rw [isHomotopyLeftKanExtension_iff_weakEquivalence_projective
    (hM := hM) (hM' := hM') D M D' f
    ((weakEquivalences M).functorCategory D).Q
    ((weakEquivalences M).functorCategory D').Q η τ hτ hF']
  -- The local abbreviation `q` is exactly the comparison produced by the replacement criterion.
  change @WeakEquivalence (D' ⥤ M) _ _ _ q targetMC.categoryWithWeakEquivalences ↔ _
  rw [weakEquivalence_iff, weakEquivalences_accessibleProjectiveModelCategory
    (D := D') (M := M) (hM := hM')]
  constructor
  · intro h d'
    exact (@weakEquivalence_leftKan_app_iff_isHomotopyColimitCocone
      D _ M _ _ hM D' _ f hMmax inferInstance F G η F' τ hτ0 hF' d').1 (h d')
  · intro h d'
    exact (@weakEquivalence_leftKan_app_iff_isHomotopyColimitCocone
      D _ M _ _ hM D' _ f hMmax inferInstance F G η F' τ hτ0 hF' d').2 (h d')

include hM hM' hMmax in
/-- A right Kan candidate is a homotopy right Kan extension exactly when every induced cone on
the small `ULiftHom` comma category is a homotopy limit cone. -/
theorem isHomotopyRightKanExtension_iff_isHomotopyLimitCone
    {G : D' ⥤ M} {F : D ⥤ M}
    (η : (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G ⟶ F) :
    IsHomotopyRightKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f)
      ((weakEquivalences M).functorCategory D').Q
      ((weakEquivalences M).functorCategory D).Q η ↔
    ∀ d', IsHomotopyLimitCone (weakEquivalences M) (weakEquivalences M).Q
      ((weakEquivalences M).functorCategory (ULiftHom.{w'} (StructuredArrow d' f))).Q
      (((Functor.RightExtension.mk G η).coneAt d').whisker ULiftHom.down) := by
  let _ : IsLocallyPresentable.{max w w'} M := hMmax.isLocallyPresentable
  let _ (d' : D') : HasLimitsOfShape (StructuredArrow d' f) M :=
    HasLimitsOfShape.of_small M _
  let _ (d' : D') : HasLimitsOfShape (ULiftHom.{w'} (StructuredArrow d' f)) M :=
    HasLimitsOfShape.of_small M _
  let sourceMC : ModelCategory (D ⥤ M) := @accessibleInjectiveModelCategory D _ M _ _ hM
  let targetMC : ModelCategory (D' ⥤ M) := @accessibleInjectiveModelCategory D' _ M _ _ hM'
  let _ : ModelCategory (D ⥤ M) := sourceMC
  let _ : ModelCategory (D' ⥤ M) := targetMC
  let F' : D ⥤ M := @FibrantObject.HoCat.resolutionObj (D ⥤ M) _ sourceMC F
  let τ : F ⟶ F' := @FibrantObject.HoCat.iResolutionObj (D ⥤ M) _ sourceMC F
  have hτ : @WeakEquivalence (D ⥤ M) _ _ _ τ sourceMC.categoryWithWeakEquivalences :=
    inferInstance
  have hF' : @IsFibrant (D ⥤ M) _ sourceMC.categoryWithFibrations _ F' := inferInstance
  have hτ0 : (weakEquivalences M).functorCategory D τ := by
    simpa only [← weakEquivalences_accessibleInjectiveModelCategory
      (D := D) (M := M) (hM := hM), ← weakEquivalence_iff] using hτ
  let q := (f.ranAdjunction M).homEquiv G F η ≫ f.ran.map τ
  rw [isHomotopyRightKanExtension_iff_weakEquivalence_injective
    (hM := hM) (hM' := hM') D M D' f
    ((weakEquivalences M).functorCategory D).Q
    ((weakEquivalences M).functorCategory D').Q η τ hτ hF']
  -- The local abbreviation `q` is exactly the comparison produced by the replacement criterion.
  change @WeakEquivalence (D' ⥤ M) _ _ _ q targetMC.categoryWithWeakEquivalences ↔ _
  rw [weakEquivalence_iff, weakEquivalences_accessibleInjectiveModelCategory
    (D := D') (hM := hM')]
  exact ⟨fun h d' => (@weakEquivalence_rightKan_app_iff_isHomotopyLimitCone
    D _ M _ _ hM D' _ f hMmax inferInstance G F η F' τ hτ0 hF' d').1 (h d'),
    fun h d' => (@weakEquivalence_rightKan_app_iff_isHomotopyLimitCone
      D _ M _ _ hM D' _ f hMmax inferInstance G F η F' τ hτ0 hF' d').2 (h d')⟩

include hM hM' hMmax in
/-- The pointwise homotopy-colimit criterion for a left Kan candidate, with arbitrary
localizations of the model category and its two diagram categories. -/
theorem isHomotopyLeftKanExtension_iff_isHomotopyColimitCocone_of_localization
    {F : D ⥤ M} {G : D' ⥤ M}
    (η : F ⟶ (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G) :
    IsHomotopyLeftKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f)
      LD' LD η ↔
    ∀ d', IsHomotopyColimitCocone (weakEquivalences M) L
      ((weakEquivalences M).functorCategory (ULiftHom.{w'} (CostructuredArrow f d'))).Q
      (((Functor.LeftExtension.mk G η).coconeAt d').whisker ULiftHom.down) := by
  calc
    _ ↔ IsHomotopyLeftKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f)
        ((weakEquivalences M).functorCategory D').Q
        ((weakEquivalences M).functorCategory D).Q η :=
      isHomotopyLeftKanExtension_iff _ LD' _ LD _ η
    _ ↔ _ := @isHomotopyLeftKanExtension_iff_isHomotopyColimitCocone
      D _ M _ _ hM D' _ f hM' hMmax F G η
    _ ↔ _ := by
      apply forall_congr'
      intro d'
      exact isHomotopyColimitCocone_iff (weakEquivalences M) (weakEquivalences M).Q L
        ((weakEquivalences M).functorCategory (ULiftHom.{w'} (CostructuredArrow f d'))).Q
        ((weakEquivalences M).functorCategory (ULiftHom.{w'} (CostructuredArrow f d'))).Q
        (((Functor.LeftExtension.mk G η).coconeAt d').whisker ULiftHom.down)

include hM hM' hMmax in
/-- The pointwise homotopy-limit criterion for a right Kan candidate, with arbitrary
localizations of the model category and its two diagram categories. -/
theorem isHomotopyRightKanExtension_iff_isHomotopyLimitCone_of_localization
    {G : D' ⥤ M} {F : D ⥤ M}
    (η : (restrictionLocalizerMorphism (weakEquivalences M) f).functor.obj G ⟶ F) :
    IsHomotopyRightKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f)
      LD' LD η ↔
    ∀ d', IsHomotopyLimitCone (weakEquivalences M) L
      ((weakEquivalences M).functorCategory (ULiftHom.{w'} (StructuredArrow d' f))).Q
      (((Functor.RightExtension.mk G η).coneAt d').whisker ULiftHom.down) := by
  calc
    _ ↔ IsHomotopyRightKanExtension (restrictionLocalizerMorphism (weakEquivalences M) f)
        ((weakEquivalences M).functorCategory D').Q
        ((weakEquivalences M).functorCategory D).Q η :=
      isHomotopyRightKanExtension_iff _ LD _ LD' _ η
    _ ↔ _ := @isHomotopyRightKanExtension_iff_isHomotopyLimitCone
      D _ M _ _ hM D' _ f hM' hMmax G F η
    _ ↔ _ := by
      apply forall_congr'
      intro d'
      exact isHomotopyLimitCone_iff (weakEquivalences M) (weakEquivalences M).Q L
        ((weakEquivalences M).functorCategory (ULiftHom.{w'} (StructuredArrow d' f))).Q
        ((weakEquivalences M).functorCategory (ULiftHom.{w'} (StructuredArrow d' f))).Q
        (((Functor.RightExtension.mk G η).coneAt d').whisker ULiftHom.down)

end Localization

end PointwiseKan
section ProjectionKan

variable (D' : Type w') [SmallCategory D'] [hMmax : IsAccessibleModel.{max w w'} M]
  {H : Type uH} [Category.{vH} H] {HD : Type uHD} [Category.{vHD} HD]
  {HDP : Type uHD'} [Category.{vHD'} HDP]
  (L : M ⥤ H) [L.IsLocalization (weakEquivalences M)]
  (LD : (D ⥤ M) ⥤ HD) [LD.IsLocalization ((weakEquivalences M).functorCategory D)]
  (LP : (D × D' ⥤ M) ⥤ HDP)
  [LP.IsLocalization ((weakEquivalences M).functorCategory (D × D'))]

include hM hMmax in
/-- For the first projection from a product of small categories, a cocone on a homotopy left
Kan extension exhibits a homotopy colimit exactly when its composite cocone on the source does. -/
theorem isHomotopyColimitCocone_comp_isHomotopyLeftKanExtension_prodFst_iff
    {F : D × D' ⥤ M} {G : D ⥤ M}
    (η : F ⟶ (restrictionLocalizerMorphism (weakEquivalences M)
      (CategoryTheory.Prod.fst D D')).functor.obj G)
    (hη : IsHomotopyLeftKanExtension
      (restrictionLocalizerMorphism (weakEquivalences M) (CategoryTheory.Prod.fst D D')) LD LP η)
    (c : Cocone G) :
    IsHomotopyColimitCocone (weakEquivalences M) L LD c ↔
      IsHomotopyColimitCocone (weakEquivalences M) L LP
        ((Cocone.precompose η).obj (c.whisker (CategoryTheory.Prod.fst D D'))) := by
  let W := weakEquivalences M
  let pr := CategoryTheory.Prod.fst D D'
  let QD := (W.functorCategory D).Q
  let QP := (W.functorCategory (D × D')).Q
  have hηQ : IsHomotopyLeftKanExtension (restrictionLocalizerMorphism W pr) QD QP η := by
    apply (isHomotopyLeftKanExtension_iff_isHomotopyColimitCocone
      (hM := hMmax) (hM' := hM) (hMmax := hMmax) (D × D') M D pr η).2
    have hp := (isHomotopyLeftKanExtension_iff_isHomotopyColimitCocone_of_localization
      (hM := hMmax) (hM' := hM) (hMmax := hMmax) (D × D') M D pr L LP LD η).1 hη
    intro d
    exact (isHomotopyColimitCocone_iff W L W.Q _ _
      (((Functor.LeftExtension.mk G η).coconeAt d).whisker ULiftHom.down)).1 (hp d)
  calc
    IsHomotopyColimitCocone W L LD c ↔ IsHomotopyColimitCocone W W.Q QD c :=
      isHomotopyColimitCocone_iff W L W.Q LD QD c
    _ ↔ IsHomotopyColimitCocone W W.Q QP ((Cocone.precompose η).obj (c.whisker pr)) :=
      isHomotopyColimitCocone_comp_isHomotopyLeftKanExtension_iff W pr W.Q QP QD η hηQ c
    _ ↔ IsHomotopyColimitCocone W L LP ((Cocone.precompose η).obj (c.whisker pr)) :=
      isHomotopyColimitCocone_iff W W.Q L QP LP ((Cocone.precompose η).obj (c.whisker pr))

end ProjectionKan

end
section BasePostcomposition

variable (M' : Type u') [Category.{v'} M'] [ModelCategory M'] [IsAccessibleModel.{w} M']
  {F : M ⥤ M'} {G : M' ⥤ M} (adj : F ⊣ G) [adj.IsQuillen]

/-- For a small category `D` and a Quillen adjunction between accessible model categories,
postcomposition gives a Quillen adjunction between the accessible projective diagram model
structures on `D`. -/
theorem isQuillen_whiskerRight_accessibleProjectiveModelCategory :
    @Adjunction.IsQuillen (D ⥤ M) _
      (accessibleProjectiveModelCategory D M).categoryWithCofibrations
      (accessibleProjectiveModelCategory D M).categoryWithWeakEquivalences (D ⥤ M') _
      (accessibleProjectiveModelCategory D M').categoryWithCofibrations
      (accessibleProjectiveModelCategory D M').categoryWithWeakEquivalences
      ((Functor.whiskeringRight D M M').obj F) ((Functor.whiskeringRight D M' M).obj G)
      (adj.whiskerRight D) := by
  let _ : ModelCategory (D ⥤ M) := accessibleProjectiveModelCategory D M
  let _ : ModelCategory (D ⥤ M') := accessibleProjectiveModelCategory D M'
  have hG : G.IsRightQuillen := adj.isRightQuillen
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  constructor
  · intro X Y p hp
    rw [MorphismProperty.inverseImage_iff]
    rw [fibrations_accessibleProjectiveModelCategory] at hp ⊢
    intro d
    simpa only [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app,
      MorphismProperty.inverseImage_iff] using hG.fibrations_le _ (hp d)
  · intro X Y p hp
    rw [MorphismProperty.inverseImage_iff]
    rw [trivialFibrations_accessibleProjectiveModelCategory] at hp ⊢
    intro d
    simpa only [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app,
      MorphismProperty.inverseImage_iff] using hG.trivialFibrations_le _ (hp d)

/-- For a small category `D` and a Quillen adjunction between accessible model categories,
postcomposition gives a Quillen adjunction between the accessible injective diagram model
structures on `D`. -/
theorem isQuillen_whiskerRight_accessibleInjectiveModelCategory :
    @Adjunction.IsQuillen (D ⥤ M) _
      (accessibleInjectiveModelCategory D M).categoryWithCofibrations
      (accessibleInjectiveModelCategory D M).categoryWithWeakEquivalences (D ⥤ M') _
      (accessibleInjectiveModelCategory D M').categoryWithCofibrations
      (accessibleInjectiveModelCategory D M').categoryWithWeakEquivalences
      ((Functor.whiskeringRight D M M').obj F) ((Functor.whiskeringRight D M' M).obj G)
      (adj.whiskerRight D) := by
  let _ : ModelCategory (D ⥤ M) := accessibleInjectiveModelCategory D M
  let _ : ModelCategory (D ⥤ M') := accessibleInjectiveModelCategory D M'
  have hF : F.IsLeftQuillen := Adjunction.IsQuillen.isLeftQuillen adj
  rw [Adjunction.isQuillen_iff_isLeftQuillen]
  constructor
  · intro X Y p hp
    rw [MorphismProperty.inverseImage_iff]
    rw [cofibrations_accessibleInjectiveModelCategory] at hp ⊢
    intro d
    simpa only [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app,
      MorphismProperty.inverseImage_iff] using hF.cofibrations_le _ (hp d)
  · intro X Y p hp
    rw [MorphismProperty.inverseImage_iff]
    rw [trivialCofibrations_accessibleInjectiveModelCategory] at hp ⊢
    intro d
    simpa only [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app,
      MorphismProperty.inverseImage_iff] using hF.trivialCofibrations_le _ (hp d)

end BasePostcomposition

/-- The identity functor from the projective to the injective diagram model structure is left
Quillen. -/
theorem isLeftQuillen_id_accessibleProjectiveModelCategory_accessibleInjectiveModelCategory :
    @Functor.IsLeftQuillen (D ⥤ M) _ (D ⥤ M) _
      (accessibleProjectiveModelCategory D M).categoryWithCofibrations
      (accessibleProjectiveModelCategory D M).categoryWithWeakEquivalences
      (accessibleInjectiveModelCategory D M).categoryWithCofibrations
      (accessibleInjectiveModelCategory D M).categoryWithWeakEquivalences (𝟭 _) := by
  apply (@Adjunction.isLeftQuillen_iff_cofibrations_le_and_fibrations_le
    (D ⥤ M) _ (D ⥤ M) _ (𝟭 _) (𝟭 _) Adjunction.id
    (accessibleProjectiveModelCategory D M).categoryWithCofibrations
    (accessibleProjectiveModelCategory D M).categoryWithFibrations
    (accessibleProjectiveModelCategory D M).categoryWithWeakEquivalences
    (accessibleInjectiveModelCategory D M).categoryWithCofibrations
    (accessibleInjectiveModelCategory D M).categoryWithFibrations
    (accessibleInjectiveModelCategory D M).categoryWithWeakEquivalences
    (by infer_instance) (by infer_instance)).2
  constructor
  · intro X Y f hf
    rw [MorphismProperty.inverseImage_iff, cofibrations_accessibleInjectiveModelCategory]
    simpa only [Functor.id_map] using
      (cofibrations_accessibleProjectiveModelCategory_le D M _ hf)
  · intro X Y f hf
    rw [MorphismProperty.inverseImage_iff, fibrations_accessibleProjectiveModelCategory]
    simpa only [Functor.id_map] using
      (fibrations_accessibleInjectiveModelCategory_le D M _ hf)

/-- The identity adjunction from the projective to the injective diagram model structure is a
Quillen equivalence. -/
theorem isQuillenEquivalence_id_accessibleProjectiveModelCategory_accessibleInjectiveModelCategory :
    @Adjunction.IsQuillenEquivalence (D ⥤ M) _
      (accessibleProjectiveModelCategory D M) (D ⥤ M) _
      (accessibleInjectiveModelCategory D M) (𝟭 _) (𝟭 _) Adjunction.id
      (isLeftQuillen_id_accessibleProjectiveModelCategory_accessibleInjectiveModelCategory D M) :=
  Adjunction.isQuillenEquivalence_id_of_weakEquivalences_eq
    (accessibleProjectiveModelCategory D M) (accessibleInjectiveModelCategory D M)
    ((weakEquivalences_accessibleProjectiveModelCategory D M).trans
      (weakEquivalences_accessibleInjectiveModelCategory D M).symm)
    (hQ := isLeftQuillen_id_accessibleProjectiveModelCategory_accessibleInjectiveModelCategory D M)

omit [IsAccessibleModel M] in
private lemma isLeftProper_of_levelwise (MC : ModelCategory (D ⥤ M))
    (hW : @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
      (weakEquivalences M).functorCategory D)
    (hC : @cofibrations _ _ MC.categoryWithCofibrations ≤
      (cofibrations M).functorCategory D) [IsLeftProper M] :
    @IsLeftProper _ _ MC.categoryWithWeakEquivalences MC.categoryWithCofibrations := by
  rw [isLeftProper_iff]
  intro A B X Y t l r b h hl ht
  rw [cofibration_iff] at hl
  rw [weakEquivalence_iff, hW] at ht ⊢
  intro d
  rw [← weakEquivalence_iff]
  apply (isLeftProper_iff M).1 inferInstance (h.app d)
  · rw [cofibration_iff]
    exact hC _ hl d
  · rw [weakEquivalence_iff]
    exact ht d

omit [IsAccessibleModel M] in
private lemma isRightProper_of_levelwise (MC : ModelCategory (D ⥤ M))
    (hW : @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
      (weakEquivalences M).functorCategory D)
    (hF : @fibrations _ _ MC.categoryWithFibrations ≤
      (fibrations M).functorCategory D) [IsRightProper M] :
    @IsRightProper _ _ MC.categoryWithWeakEquivalences MC.categoryWithFibrations := by
  rw [isRightProper_iff]
  intro A B X Y t l r b h hr hb
  rw [fibration_iff] at hr
  rw [weakEquivalence_iff, hW] at hb ⊢
  intro d
  rw [← weakEquivalence_iff]
  apply (isRightProper_iff M).1 inferInstance (h.app d)
  · rw [fibration_iff]
    exact hF _ hr d
  · rw [weakEquivalence_iff]
    exact hb d

/-- The projective diagram model structure is left proper when the base is left proper. -/
theorem isLeftProper_accessibleProjectiveModelCategory [IsLeftProper M] :
    @IsLeftProper (D ⥤ M) _ (accessibleProjectiveModelCategory D M).categoryWithWeakEquivalences
      (accessibleProjectiveModelCategory D M).categoryWithCofibrations :=
  isLeftProper_of_levelwise D M (accessibleProjectiveModelCategory D M)
    (weakEquivalences_accessibleProjectiveModelCategory D M)
    (cofibrations_accessibleProjectiveModelCategory_le D M)

/-- The injective diagram model structure is left proper when the base is left proper. -/
theorem isLeftProper_accessibleInjectiveModelCategory [IsLeftProper M] :
    @IsLeftProper (D ⥤ M) _ (accessibleInjectiveModelCategory D M).categoryWithWeakEquivalences
      (accessibleInjectiveModelCategory D M).categoryWithCofibrations :=
  isLeftProper_of_levelwise D M (accessibleInjectiveModelCategory D M)
    (weakEquivalences_accessibleInjectiveModelCategory D M)
    (cofibrations_accessibleInjectiveModelCategory D M).le

/-- The projective diagram model structure is right proper when the base is right proper. -/
theorem isRightProper_accessibleProjectiveModelCategory [IsRightProper M] :
    @IsRightProper (D ⥤ M) _ (accessibleProjectiveModelCategory D M).categoryWithWeakEquivalences
      (accessibleProjectiveModelCategory D M).categoryWithFibrations :=
  isRightProper_of_levelwise D M (accessibleProjectiveModelCategory D M)
    (weakEquivalences_accessibleProjectiveModelCategory D M)
    (fibrations_accessibleProjectiveModelCategory D M).le

/-- The injective diagram model structure is right proper when the base is right proper. -/
theorem isRightProper_accessibleInjectiveModelCategory [IsRightProper M] :
    @IsRightProper (D ⥤ M) _ (accessibleInjectiveModelCategory D M).categoryWithWeakEquivalences
      (accessibleInjectiveModelCategory D M).categoryWithFibrations :=
  isRightProper_of_levelwise D M (accessibleInjectiveModelCategory D M)
    (weakEquivalences_accessibleInjectiveModelCategory D M)
    (fibrations_accessibleInjectiveModelCategory_le D M)

end HomotopicalAlgebra
