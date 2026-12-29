/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Recognition
public import TauCeti.AlgebraicTopology.ModelCategory.Accessible
public import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty
public import TauCeti.CategoryTheory.Presentable.LocallyPresentable
public import TauCeti.CategoryTheory.SmallObject.LocallyPresentable
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
public import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# Projective model structures on diagram categories

For a small category `D` and a cofibrantly generated model category `M`, the projective
generating maps are the strict `ofHoms` family of images under the left adjoints to evaluation.
Their right lifting classes are levelwise. Hovey's recognition theorem then gives the projective
model structure, with levelwise weak equivalences and fibrations.

The acyclicity step is direct. Evaluation at `d` has a right adjoint whose components are products.
Right lifting classes are closed under these products, so evaluation carries maps with the left
lifting property against levelwise fibrations to trivial cofibrations in `M`.

For combinatorial `M`, local presentability of `D ⥤ M` supplies both small object arguments. All
families and smallness statements use the generating universe `w`; no isomorphism-closed image or
larger universe is needed.

## References

* P. S. Hirschhorn, *Model categories and their localizations*, Theorem 11.6.1.
* J. Lurie, *Higher topos theory*, Proposition A.2.8.2.
-/

public section

namespace HomotopicalAlgebra.Projective

open CategoryTheory Limits MorphismProperty

universe w v u

variable (D : Type w) [SmallCategory D] (M : Type u) [Category.{v} M]
  [HasColimitsOfSize.{w, w} M]

/-- The explicit representable generators on a diagram category. -/
def projectiveGenerators {ι : Type w} {A B : ι → M} (f : ∀ i, A i ⟶ B i) :
    MorphismProperty (D ⥤ M) :=
  ofHoms (fun x : Σ _ : D, ι ↦ (evaluationLeftAdjoint M x.1).map (f x.2))

/-- Every map displayed by the explicit representable family is a generator. -/
lemma map_mem_projectiveGenerators {ι : Type w} {A B : ι → M}
    (f : ∀ i, A i ⟶ B i) (d : D) (x : ι) :
    projectiveGenerators D M f ((evaluationLeftAdjoint M d).map (f x)) := by
  rw [projectiveGenerators]
  exact ofHoms.mk (⟨d, x⟩ : Σ _ : D, ι)

/-- Identify the explicit representable family with the union of strict images. -/
lemma projectiveGenerators_eq_iSup {ι : Type w} {A B : ι → M}
    (f : ∀ i, A i ⟶ B i) :
    projectiveGenerators D M f =
      ⨆ d : D, (ofHoms f).strictMap (evaluationLeftAdjoint M d) := by
  simp only [projectiveGenerators, strictMap_ofHoms, iSup_ofHoms]

/-- The explicit representable family is small in the generating universe. -/
instance isSmall_projectiveGenerators {ι : Type w} {A B : ι → M}
    (f : ∀ i, A i ⟶ B i) : IsSmall.{w} (projectiveGenerators D M f) := by
  rw [projectiveGenerators_eq_iSup]
  let _ (d : D) : IsSmall.{w} ((ofHoms f).strictMap (evaluationLeftAdjoint M d)) :=
    isSmall_strictMap (ofHoms f) (evaluationLeftAdjoint M d)
  infer_instance

/-- Right lifting against representable generators is a levelwise condition. -/
lemma rlp_projectiveGenerators {ι : Type w} {A B : ι → M}
    (f : ∀ i, A i ⟶ B i) :
    (projectiveGenerators D M f).rlp = ((ofHoms f).rlp).functorCategory D := by
  rw [projectiveGenerators_eq_iSup]
  simp only [rlp_iSup, (evaluationAdjunctionRight M _).rlp_strictMap]
  ext X Y p
  simp only [iInf_iff, inverseImage_iff, functorCategory]
  rfl

omit [HasColimitsOfSize.{w, w} M] in
/-- Components of evaluation's right adjoint preserve every right lifting class. -/
lemma rlp_evaluationRightAdjoint [HasLimitsOfSize.{w, w} M]
    (T : MorphismProperty M) (d : D) {X Y : M} (p : X ⟶ Y) (hp : T.rlp p) (e : D) :
    T.rlp (((evaluationRightAdjoint M d).map p).app e) := by
  change T.rlp (Limits.Pi.map (fun _ : e ⟶ d ↦ p))
  let α : Discrete.functor (fun _ : e ⟶ d ↦ X) ⟶
      Discrete.functor (fun _ : e ⟶ d ↦ Y) := Discrete.natTrans (fun _ ↦ p)
  have hα : T.rlp.functorCategory (Discrete (e ⟶ d)) α := fun _ ↦ hp
  exact MorphismProperty.limMap α hα

/-- Components of evaluation's left adjoint preserve every left lifting class. -/
lemma llp_evaluationLeftAdjoint
    (T : MorphismProperty M) (d : D) {X Y : M} (p : X ⟶ Y) (hp : T.llp p) (e : D) :
    T.llp (((evaluationLeftAdjoint M d).map p).app e) := by
  -- Mathlib computes this component of evaluation's left adjoint as a coproduct.
  change T.llp (Limits.Sigma.map (fun _ : d ⟶ e => p))
  let α : Discrete.functor (fun _ : d ⟶ e => X) ⟶
      Discrete.functor (fun _ : d ⟶ e => Y) := Discrete.natTrans (fun _ => p)
  have hα : T.llp.functorCategory (Discrete (d ⟶ e)) α := fun _ => hp
  exact MorphismProperty.colimMap α hα

/-- Generating cofibrations detect levelwise trivial fibrations. -/
lemma rlp_projectiveGenerators_eq_trivialFibrations
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms i) (ofHoms j)) :
    (projectiveGenerators D M i).rlp = (trivialFibrations M).functorCategory D := by
  have hI : trivialFibrations M = (ofHoms i).rlp := by
    rw [← cofibrations_rlp M, hgen.cofibrations_eq, rlp_llp_rlp]
  rw [rlp_projectiveGenerators, ← hI]

/-- Generating trivial cofibrations detect levelwise fibrations. -/
lemma rlp_projectiveGenerators_eq_fibrations
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms i) (ofHoms j)) :
    (projectiveGenerators D M j).rlp = (fibrations M).functorCategory D := by
  have hJ : fibrations M = (ofHoms j).rlp := by
    rw [← trivialCofibrations_rlp M, hgen.trivialCofibrations_eq, rlp_llp_rlp]
  rw [rlp_projectiveGenerators, ← hJ]

/-- The left class generated by trivial cofibrations consists of levelwise weak equivalences. -/
lemma llp_rlp_projectiveGenerators_le_weakEquivalences
    [HasLimitsOfSize.{w, w} M]
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms i) (ofHoms j)) :
    (projectiveGenerators D M j).rlp.llp ≤
      (weakEquivalences M).functorCategory D := by
  intro X Y f hf d
  rw [rlp_projectiveGenerators] at hf
  have hRan : (ofHoms j).rlp ≤
      (((ofHoms j).rlp).functorCategory D).inverseImage
        (evaluationRightAdjoint M d) := by
    intro A B p hp e
    exact rlp_evaluationRightAdjoint D M (ofHoms j) d p hp e
  have hm := (evaluationAdjunctionLeft M d).strictMap_llp_le_llp hRan
  have htc : (ofHoms j).rlp.llp (f.app d) :=
    hm (((evaluation D M).obj d).map f) ⟨hf⟩
  have htc' : trivialCofibrations M (f.app d) := by
    rw [hgen.trivialCofibrations_eq]
    exact htc
  exact htc'.2

/-- Every representable trivial-cofibration generator lies in the cofibrant left class. -/
lemma projectiveGenerators_le_llp
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms i) (ofHoms j)) :
    projectiveGenerators D M j ≤ (projectiveGenerators D M i).rlp.llp := by
  rw [projectiveGenerators_eq_iSup D M j, iSup_le_iff]
  intro d
  rw [strictMap_ofHoms, ofHoms_le_iff]
  intro x
  have hj : (ofHoms j).rlp.llp (j x) :=
    (ofHoms j).le_llp_rlp _ (ofHoms.mk x)
  have htc : trivialCofibrations M (j x) := by
    rwa [hgen.trivialCofibrations_eq]
  have hc : (ofHoms i).rlp.llp (j x) := by
    rw [← hgen.cofibrations_eq]
    exact htc.1
  have heval : (projectiveGenerators D M i).rlp ≤
      ((ofHoms i).rlp).inverseImage ((evaluation D M).obj d) := by
    rw [rlp_projectiveGenerators]
    exact fun _ _ _ hp ↦ hp d
  exact ((evaluationAdjunctionRight M d).strictMap_llp_le_llp heval) _
    (map_mem_strictMap _ _ _ hc)

/-- Hovey recognition gives the projective model structure and computes all five classes. -/
theorem exists_projectiveModelCategory
    [HasLimitsOfSize.{w, w} M]
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms i) (ofHoms j))
    [HasSmallObjectArgument.{w} (projectiveGenerators D M i)]
    [HasSmallObjectArgument.{w} (projectiveGenerators D M j)] :
    ∃ MC : ModelCategory (D ⥤ M),
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
          (weakEquivalences M).functorCategory D ∧
        @cofibrations _ _ MC.categoryWithCofibrations =
          (projectiveGenerators D M i).rlp.llp ∧
        @fibrations _ _ MC.categoryWithFibrations =
          (projectiveGenerators D M j).rlp ∧
        @trivialCofibrations _ _ MC.categoryWithCofibrations
          MC.categoryWithWeakEquivalences = (projectiveGenerators D M j).rlp.llp ∧
        @trivialFibrations _ _ MC.categoryWithFibrations
          MC.categoryWithWeakEquivalences = (projectiveGenerators D M i).rlp := by
  let _ : HasFiniteLimits (D ⥤ M) :=
    hasFiniteLimits_of_hasLimitsOfSize.{w, w} (D ⥤ M)
  let _ : HasFiniteColimits (D ⥤ M) :=
    hasFiniteColimits_of_hasColimitsOfSize.{w, w} (D ⥤ M)
  let _ : ((weakEquivalences M).functorCategory D).HasTwoOutOfThreeProperty :=
    { comp_mem := fun f g hf hg d ↦ (weakEquivalences M).comp_mem _ _ (hf d) (hg d)
      of_postcomp := fun f g hg hfg d ↦
        (weakEquivalences M).of_postcomp _ _ (hg d) (hfg d)
      of_precomp := fun f g hf hfg d ↦
        (weakEquivalences M).of_precomp _ _ (hf d) (hfg d) }
  have hJW := llp_rlp_projectiveGenerators_le_weakEquivalences D M i j hgen
  have hJI : (projectiveGenerators D M j).rlp.llp ≤
      (projectiveGenerators D M i).rlp.llp :=
    llp_rlp_le_llp_iff.2 (projectiveGenerators_le_llp D M i j hgen)
  have hI : (projectiveGenerators D M i).rlp ≤
      (weakEquivalences M).functorCategory D := by
    rw [rlp_projectiveGenerators_eq_trivialFibrations D M i j hgen]
    exact fun _ _ _ hp d ↦ (hp d).2
  have hcompat : (weakEquivalences M).functorCategory D ⊓
      (projectiveGenerators D M j).rlp ≤ (projectiveGenerators D M i).rlp := by
    rw [rlp_projectiveGenerators_eq_trivialFibrations D M i j hgen,
      rlp_projectiveGenerators_eq_fibrations D M i j hgen]
    exact fun _ _ _ hp d ↦ ⟨hp.2 d, hp.1 d⟩
  exact exists_modelCategory_of_generators _ _ _ (le_inf hJW hJI) hI (Or.inr hcompat)

/-- The named projective model structure, with no global instance installed. -/
@[expose, instance_reducible]
noncomputable def projectiveModelCategory
    [HasLimitsOfSize.{w, w} M]
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms i) (ofHoms j))
    [HasSmallObjectArgument.{w} (projectiveGenerators D M i)]
    [HasSmallObjectArgument.{w} (projectiveGenerators D M j)] :
    ModelCategory (D ⥤ M) :=
  (exists_projectiveModelCategory D M i j hgen).choose

/-- The five projective classes computed by Hovey recognition. -/
lemma projectiveModelCategory_spec
    [HasLimitsOfSize.{w, w} M]
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms i) (ofHoms j))
    [HasSmallObjectArgument.{w} (projectiveGenerators D M i)]
    [HasSmallObjectArgument.{w} (projectiveGenerators D M j)] :
    @weakEquivalences _ _ (projectiveModelCategory D M i j hgen).categoryWithWeakEquivalences =
        (weakEquivalences M).functorCategory D ∧
      @cofibrations _ _ (projectiveModelCategory D M i j hgen).categoryWithCofibrations =
        (projectiveGenerators D M i).rlp.llp ∧
      @fibrations _ _ (projectiveModelCategory D M i j hgen).categoryWithFibrations =
        (projectiveGenerators D M j).rlp ∧
      @trivialCofibrations _ _ (projectiveModelCategory D M i j hgen).categoryWithCofibrations
        (projectiveModelCategory D M i j hgen).categoryWithWeakEquivalences =
          (projectiveGenerators D M j).rlp.llp ∧
      @trivialFibrations _ _ (projectiveModelCategory D M i j hgen).categoryWithFibrations
        (projectiveModelCategory D M i j hgen).categoryWithWeakEquivalences =
          (projectiveGenerators D M i).rlp :=
  (exists_projectiveModelCategory D M i j hgen).choose_spec

/-- Projective weak equivalences are exactly levelwise weak equivalences. -/
lemma weakEquivalences_projectiveModelCategory
    [HasLimitsOfSize.{w, w} M]
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms i) (ofHoms j))
    [HasSmallObjectArgument.{w} (projectiveGenerators D M i)]
    [HasSmallObjectArgument.{w} (projectiveGenerators D M j)] :
    @weakEquivalences _ _ (projectiveModelCategory D M i j hgen).categoryWithWeakEquivalences =
      (weakEquivalences M).functorCategory D :=
  (projectiveModelCategory_spec D M i j hgen).1

/-- Projective cofibrations are generated by the representable cofibration family. -/
lemma cofibrations_projectiveModelCategory
    [HasLimitsOfSize.{w, w} M]
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms i) (ofHoms j))
    [HasSmallObjectArgument.{w} (projectiveGenerators D M i)]
    [HasSmallObjectArgument.{w} (projectiveGenerators D M j)] :
    @cofibrations _ _ (projectiveModelCategory D M i j hgen).categoryWithCofibrations =
      (projectiveGenerators D M i).rlp.llp :=
  (projectiveModelCategory_spec D M i j hgen).2.1

/-- Projective fibrations are exactly levelwise fibrations. -/
lemma fibrations_projectiveModelCategory
    [HasLimitsOfSize.{w, w} M]
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms i) (ofHoms j))
    [HasSmallObjectArgument.{w} (projectiveGenerators D M i)]
    [HasSmallObjectArgument.{w} (projectiveGenerators D M j)] :
    @fibrations _ _ (projectiveModelCategory D M i j hgen).categoryWithFibrations =
      (fibrations M).functorCategory D :=
  (projectiveModelCategory_spec D M i j hgen).2.2.1.trans
    (rlp_projectiveGenerators_eq_fibrations D M i j hgen)

/-- Projective trivial cofibrations are generated by the representable acyclic family. -/
lemma trivialCofibrations_projectiveModelCategory
    [HasLimitsOfSize.{w, w} M]
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms i) (ofHoms j))
    [HasSmallObjectArgument.{w} (projectiveGenerators D M i)]
    [HasSmallObjectArgument.{w} (projectiveGenerators D M j)] :
    @trivialCofibrations _ _ (projectiveModelCategory D M i j hgen).categoryWithCofibrations
      (projectiveModelCategory D M i j hgen).categoryWithWeakEquivalences =
        (projectiveGenerators D M j).rlp.llp :=
  (projectiveModelCategory_spec D M i j hgen).2.2.2.1

/-- Projective trivial fibrations are the RLP of the representable cofibration family. -/
lemma trivialFibrations_projectiveModelCategory
    [HasLimitsOfSize.{w, w} M]
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms i) (ofHoms j))
    [HasSmallObjectArgument.{w} (projectiveGenerators D M i)]
    [HasSmallObjectArgument.{w} (projectiveGenerators D M j)] :
    @trivialFibrations _ _ (projectiveModelCategory D M i j hgen).categoryWithFibrations
      (projectiveModelCategory D M i j hgen).categoryWithWeakEquivalences =
        (projectiveGenerators D M i).rlp :=
  (projectiveModelCategory_spec D M i j hgen).2.2.2.2

/-- The named projective structure is cofibrantly generated by the explicit families. -/
lemma isCofibrantlyGenerated_projectiveModelCategory
    [HasLimitsOfSize.{w, w} M]
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms i) (ofHoms j))
    [HasSmallObjectArgument.{w} (projectiveGenerators D M i)]
    [HasSmallObjectArgument.{w} (projectiveGenerators D M j)] :
    @IsCofibrantlyGenerated.{w} (D ⥤ M) _ (projectiveModelCategory D M i j hgen)
      (projectiveGenerators D M i) (projectiveGenerators D M j)
      (isSmall_projectiveGenerators D M i) (isSmall_projectiveGenerators D M j) := by
  let _ := projectiveModelCategory D M i j hgen
  exact
    { hasSmallObjectArgument_I := inferInstance
      hasSmallObjectArgument_J := inferInstance
      cofibrations_eq := (projectiveModelCategory_spec D M i j hgen).2.1
      trivialCofibrations_eq := (projectiveModelCategory_spec D M i j hgen).2.2.2.1 }

omit [HasColimitsOfSize.{w, w} M] in
/-- A combinatorial model category has all colimits in its generating universe. -/
lemma hasColimitsOfSize_of_isCombinatorialModel
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hcomb : IsCombinatorialModel.{w} M (ofHoms i) (ofHoms j)) :
    HasColimitsOfSize.{w, w} M := by
  let _ : IsLocallyPresentable.{w} M := hcomb.isLocallyPresentable
  let _ : LocallySmall.{w} M := by
    obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} M
    infer_instance
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} M
  infer_instance

omit [HasColimitsOfSize.{w, w} M] in
/-- The projective model structure associated with a combinatorial model category. -/
@[expose, instance_reducible]
noncomputable def combinatorialProjectiveModelCategory
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hcomb : IsCombinatorialModel.{w} M (ofHoms i) (ofHoms j)) :
    ModelCategory (D ⥤ M) := by
  let _ : IsLocallyPresentable.{w} M := hcomb.isLocallyPresentable
  let _ : HasColimitsOfSize.{w, w} M :=
    hasColimitsOfSize_of_isCombinatorialModel M i j hcomb
  let _ : HasLimitsOfSize.{w, w} M := inferInstance
  let _ : HasSmallObjectArgument.{w} (projectiveGenerators D M i) :=
    hasSmallObjectArgument_of_isLocallyPresentable _
  let _ : HasSmallObjectArgument.{w} (projectiveGenerators D M j) :=
    hasSmallObjectArgument_of_isLocallyPresentable _
  exact projectiveModelCategory D M i j hcomb.isCofibrantlyGenerated

omit [HasColimitsOfSize.{w, w} M] in
/-- The five classes of the combinatorial projective structure. -/
lemma combinatorialProjectiveModelCategory_spec
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hcomb : IsCombinatorialModel.{w} M (ofHoms i) (ofHoms j)) :
    let _ : HasColimitsOfSize.{w, w} M :=
      hasColimitsOfSize_of_isCombinatorialModel M i j hcomb
    @weakEquivalences _ _
        (combinatorialProjectiveModelCategory D M i j hcomb).categoryWithWeakEquivalences =
        (weakEquivalences M).functorCategory D ∧
      @cofibrations _ _
        (combinatorialProjectiveModelCategory D M i j hcomb).categoryWithCofibrations =
          (projectiveGenerators D M i).rlp.llp ∧
      @fibrations _ _
        (combinatorialProjectiveModelCategory D M i j hcomb).categoryWithFibrations =
          (projectiveGenerators D M j).rlp ∧
      @trivialCofibrations _ _
        (combinatorialProjectiveModelCategory D M i j hcomb).categoryWithCofibrations
        (combinatorialProjectiveModelCategory D M i j hcomb).categoryWithWeakEquivalences =
          (projectiveGenerators D M j).rlp.llp ∧
      @trivialFibrations _ _
        (combinatorialProjectiveModelCategory D M i j hcomb).categoryWithFibrations
        (combinatorialProjectiveModelCategory D M i j hcomb).categoryWithWeakEquivalences =
          (projectiveGenerators D M i).rlp := by
  let _ : IsLocallyPresentable.{w} M := hcomb.isLocallyPresentable
  let _ : HasColimitsOfSize.{w, w} M :=
    hasColimitsOfSize_of_isCombinatorialModel M i j hcomb
  let _ : HasLimitsOfSize.{w, w} M := inferInstance
  let _ : HasSmallObjectArgument.{w} (projectiveGenerators D M i) :=
    hasSmallObjectArgument_of_isLocallyPresentable _
  let _ : HasSmallObjectArgument.{w} (projectiveGenerators D M j) :=
    hasSmallObjectArgument_of_isLocallyPresentable _
  exact projectiveModelCategory_spec D M i j hcomb.isCofibrantlyGenerated

omit [HasColimitsOfSize.{w, w} M] in
/-- The combinatorial projective structure is combinatorial with the same explicit generators. -/
lemma isCombinatorialModel_combinatorialProjectiveModelCategory
    {ιI ιJ : Type w} {AI BI : ιI → M} {AJ BJ : ιJ → M}
    (i : ∀ x, AI x ⟶ BI x) (j : ∀ x, AJ x ⟶ BJ x) [ModelCategory M]
    (hcomb : IsCombinatorialModel.{w} M (ofHoms i) (ofHoms j)) :
    let _ : HasColimitsOfSize.{w, w} M :=
      hasColimitsOfSize_of_isCombinatorialModel M i j hcomb
    @IsCombinatorialModel.{w} (D ⥤ M) _ (combinatorialProjectiveModelCategory D M i j hcomb)
      (projectiveGenerators D M i) (projectiveGenerators D M j)
      (isSmall_projectiveGenerators D M i) (isSmall_projectiveGenerators D M j) := by
  let _ : IsLocallyPresentable.{w} M := hcomb.isLocallyPresentable
  let _ : HasColimitsOfSize.{w, w} M :=
    hasColimitsOfSize_of_isCombinatorialModel M i j hcomb
  let _ : HasLimitsOfSize.{w, w} M := inferInstance
  let _ : HasSmallObjectArgument.{w} (projectiveGenerators D M i) :=
    hasSmallObjectArgument_of_isLocallyPresentable _
  let _ : HasSmallObjectArgument.{w} (projectiveGenerators D M j) :=
    hasSmallObjectArgument_of_isLocallyPresentable _
  let _ := combinatorialProjectiveModelCategory D M i j hcomb
  exact
    { isCofibrantlyGenerated :=
        isCofibrantlyGenerated_projectiveModelCategory D M i j hcomb.isCofibrantlyGenerated
      isLocallyPresentable := inferInstance }

end HomotopicalAlgebra.Projective
