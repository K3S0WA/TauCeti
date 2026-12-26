/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.InducedGenerators
public import TauCeti.AlgebraicTopology.ModelCategory.Pi
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# The generated projective model structure on diagrams

For a small category `D`, evaluation at `d : D` has a left adjoint sending `X` to the diagram
whose value at `e` is the coproduct of `D(d, e)` copies of `X`. The strict images of generators
of `M` under these left adjoints are the projective generators. Their right lifting classes are
the levelwise trivial fibrations and fibrations.

The projective model structure is right-induced from the componentwise model structure on
`D → M`. The right adjoint is precomposition along `Discrete D ⥤ D`, followed by the canonical
equivalence between discrete diagrams and products. Its left adjoint is the corresponding left
Kan extension. The acyclicity hypothesis is checked using the right adjoints of evaluation:
products of fibrations are fibrations, so a map lifting against levelwise fibrations is a
levelwise trivial cofibration.

## References

* P. S. Hirschhorn, *Model categories and their localizations*, Theorem 11.6.1.
* J. Lurie, *Higher topos theory*, Proposition A.2.8.2.
-/

public section

noncomputable section

namespace HomotopicalAlgebra.Projective

open CategoryTheory Limits MorphismProperty

universe w vD vM uD uM

variable {D : Type uD} [Category.{vD} D]
variable {M : Type uM} [Category.{vM} M]

/-- The objectwise functor from diagrams to the product of their values. -/
def diagramToPi (D : Type uD) [Category.{vD} D] (M : Type uM) [Category.{vM} M] :
    (D ⥤ M) ⥤ (D → M) :=
  (Functor.whiskeringLeft (Discrete D) D M).obj (Discrete.functor id) ⋙
    (piEquivalenceFunctorDiscrete D M).inverse

/-- Projective generators are the strict images under all representable left adjoints. -/
noncomputable def projectiveGenerators (D : Type uD) [Category.{vD} D]
    [Small.{w} D] [LocallySmall.{w} D]
    [HasColimitsOfSize.{w, w} M] (I : MorphismProperty M) :
    MorphismProperty (D ⥤ M) := by
  letI (a b : D) : HasCoproductsOfShape (a ⟶ b) M :=
    hasCoproductsOfShape_of_small M _
  exact ⨆ d : D, I.strictMap (evaluationLeftAdjoint M d)

/-- Smallness of projective generators in the original generating universe. -/
instance isSmall_projectiveGenerators (D : Type uD) [Category.{vD} D]
    [Small.{w} D] [LocallySmall.{w} D]
    [HasColimitsOfSize.{w, w} M] (I : MorphismProperty M) [I.IsSmall.{w}] :
    (projectiveGenerators D I).IsSmall.{w} := by
  let _ (a b : D) : HasCoproductsOfShape (a ⟶ b) M :=
    hasCoproductsOfShape_of_small M _
  rw [projectiveGenerators]
  infer_instance

/-- Strict images of an explicit family give the displayed representable family. -/
lemma projectiveGenerators_ofHoms [Small.{w} D] [LocallySmall.{w} D]
    [HasColimitsOfSize.{w, w} M] {ι : Type w} {A B : ι → M}
    (f : ∀ i, A i ⟶ B i) :
    projectiveGenerators D (ofHoms f) = ofHoms (fun x : Σ _ : D, ι ↦
      (evaluationLeftAdjoint M x.1).map (f x.2)) := by
  let _ (a b : D) : HasCoproductsOfShape (a ⟶ b) M :=
    hasCoproductsOfShape_of_small M _
  simp only [projectiveGenerators, strictMap_ofHoms, iSup_ofHoms]

/-- Right lifting against projective generators is levelwise right lifting. -/
lemma rlp_projectiveGenerators [Small.{w} D] [LocallySmall.{w} D]
    [HasColimitsOfSize.{w, w} M] (I : MorphismProperty M) :
    (projectiveGenerators D I).rlp = I.rlp.functorCategory D := by
  let _ (a b : D) : HasCoproductsOfShape (a ⟶ b) M :=
    hasCoproductsOfShape_of_small M _
  simp only [projectiveGenerators, rlp_iSup, (evaluationAdjunctionRight M _).rlp_strictMap]
  ext X Y p
  simp only [iInf_iff]
  rfl

/-- Colimits needed for left Kan extension from discrete diagrams. -/
local instance hasColimit_costructuredArrow_discrete [Small.{w} D]
    [LocallySmall.{w} D] [HasColimitsOfSize.{w, w} M]
    (F : Discrete D ⥤ M) (d : D) :
    HasColimit (CostructuredArrow.proj (Discrete.functor (C := D) id) d ⋙ F) := by
  let _ : HasColimitsOfShape (CostructuredArrow (Discrete.functor (C := D) id) d) M :=
    hasColimitsOfShape_of_essentiallySmall _ _
  infer_instance

/-- The left-Kan adjunction inducing the projective structure from the product. -/
noncomputable def diagramToPiAdjunction [Small.{w} D] [LocallySmall.{w} D]
    [HasColimitsOfSize.{w, w} M] :
    ((piEquivalenceFunctorDiscrete D M).functor ⋙
      (Discrete.functor (C := D) id).lan) ⊣ diagramToPi D M :=
  (piEquivalenceFunctorDiscrete D M).toAdjunction.comp
    ((Discrete.functor (C := D) id).lanAdjunction M)

lemma fibrations_diagramToPi [ModelCategory M] :
    (fibrations (D → M)).inverseImage (diagramToPi D M) =
      (fibrations M).functorCategory D := by
  rw [fibrations_piModelCategory]
  ext X Y f
  rfl

lemma weakEquivalences_diagramToPi [ModelCategory M] :
    (weakEquivalences (D → M)).inverseImage (diagramToPi D M) =
      (weakEquivalences M).functorCategory D := by
  rw [weakEquivalences_piModelCategory]
  ext X Y f
  rfl

lemma trivialFibrations_diagramToPi [ModelCategory M] :
    (trivialFibrations (D → M)).inverseImage (diagramToPi D M) =
      (trivialFibrations M).functorCategory D := by
  rw [trivialFibrations_pi]
  ext X Y f
  rfl

/-- The right-induced acyclicity hypothesis, checked one evaluation at a time. -/
lemma llp_fibrations_diagramToPi_le_weakEquivalences [ModelCategory M]
    [LocallySmall.{w} D] [HasLimitsOfSize.{w, w} M] :
    ((fibrations (D → M)).inverseImage (diagramToPi D M)).llp ≤
      (weakEquivalences (D → M)).inverseImage (diagramToPi D M) := by
  let _ (a b : D) : HasProductsOfShape (a ⟶ b) M :=
    hasProductsOfShape_of_small M _
  intro X Y f hf d
  have htc : trivialCofibrations M (f.app d) := by
    rw [← fibrations_llp M]
    intro A B p hp
    apply ((evaluationAdjunctionLeft M d).hasLiftingProperty_iff f p).2
    apply hf
    rw [fibrations_diagramToPi]
    intro e
    change fibrations M (Limits.Pi.map (fun _ : e ⟶ d ↦ p))
    simp only [Limits.Pi.map]
    let q : Discrete.functor (fun _ : e ⟶ d ↦ A) ⟶
        Discrete.functor (fun _ : e ⟶ d ↦ B) := Discrete.natTrans (fun _ ↦ p)
    exact (fibrations M).limMap q (fun _ ↦ hp)
  simpa [diagramToPi] using trivialCofibrations_sub_weakEquivalences M _ htc


/-- Generation identifies the levelwise trivial fibrations with the first lifting class. -/
lemma trivialFibrations_diagramToPi_eq_rlp [ModelCategory M]
    [Small.{w} D] [LocallySmall.{w} D] [HasColimitsOfSize.{w, w} M]
    {I J : MorphismProperty M} [I.IsSmall.{w}] [J.IsSmall.{w}]
    (hgen : IsCofibrantlyGenerated.{w} M I J) :
    (trivialFibrations (D → M)).inverseImage (diagramToPi D M) =
      (projectiveGenerators D I).rlp := by
  have hI : trivialFibrations M = I.rlp := by
    rw [← cofibrations_rlp M, hgen.cofibrations_eq, rlp_llp_rlp]
  rw [trivialFibrations_diagramToPi, rlp_projectiveGenerators, ← hI]

/-- Generation identifies the levelwise fibrations with the second lifting class. -/
lemma fibrations_diagramToPi_eq_rlp [ModelCategory M]
    [Small.{w} D] [LocallySmall.{w} D] [HasColimitsOfSize.{w, w} M]
    {I J : MorphismProperty M} [I.IsSmall.{w}] [J.IsSmall.{w}]
    (hgen : IsCofibrantlyGenerated.{w} M I J) :
    (fibrations (D → M)).inverseImage (diagramToPi D M) =
      (projectiveGenerators D J).rlp := by
  have hJ : fibrations M = J.rlp := by
    rw [← trivialCofibrations_rlp M, hgen.trivialCofibrations_eq, rlp_llp_rlp]
  rw [fibrations_diagramToPi, rlp_projectiveGenerators, ← hJ]

section Model

variable [ModelCategory M] [Small.{w} D] [LocallySmall.{w} D]
variable [HasLimitsOfSize.{w, w} M] [HasColimitsOfSize.{w, w} M]
variable {I J : MorphismProperty M} [I.IsSmall.{w}] [J.IsSmall.{w}]
variable (hgen : IsCofibrantlyGenerated.{w} M I J)
variable [HasSmallObjectArgument.{w} (projectiveGenerators D I)]
variable [HasSmallObjectArgument.{w} (projectiveGenerators D J)]

/-- The projective model structure, right-induced from the componentwise product model. -/
@[expose, instance_reducible]
noncomputable def projectiveModelCategory : ModelCategory (D ⥤ M) := by
  let _ : ModelCategory (D → M) := piModelCategory
  let _ := (diagramToPiAdjunction (D := D) (M := M)).isRightAdjoint
  let _ : HasFactorization
      ((trivialFibrations (D → M)).inverseImage (diagramToPi D M)).llp
      ((trivialFibrations (D → M)).inverseImage (diagramToPi D M)) := by
    rw [trivialFibrations_diagramToPi_eq_rlp hgen]
    infer_instance
  let _ : HasFactorization
      ((fibrations (D → M)).inverseImage (diagramToPi D M)).llp
      ((fibrations (D → M)).inverseImage (diagramToPi D M)) := by
    rw [fibrations_diagramToPi_eq_rlp hgen]
    infer_instance
  exact ModelCategory.rightInduced (diagramToPi D M)
    (llp_fibrations_diagramToPi_le_weakEquivalences (D := D) (M := M))

/-- Weak equivalences in the projective structure are levelwise. -/
lemma weakEquivalences_projectiveModelCategory :
    @weakEquivalences _ _ (projectiveModelCategory hgen).categoryWithWeakEquivalences =
      (weakEquivalences M).functorCategory D := by
  unfold projectiveModelCategory ModelCategory.rightInduced
  change (weakEquivalences (D → M)).inverseImage (diagramToPi D M) = _
  exact weakEquivalences_diagramToPi

/-- Fibrations in the projective structure are levelwise. -/
lemma fibrations_projectiveModelCategory :
    @fibrations _ _ (projectiveModelCategory hgen).categoryWithFibrations =
      (fibrations M).functorCategory D := by
  unfold projectiveModelCategory ModelCategory.rightInduced
  change (fibrations (D → M)).inverseImage (diagramToPi D M) = _
  exact fibrations_diagramToPi

/-- Projective cofibrations are generated by the representable strict images. -/
lemma cofibrations_projectiveModelCategory :
    @cofibrations _ _ (projectiveModelCategory hgen).categoryWithCofibrations =
      (projectiveGenerators D I).rlp.llp := by
  unfold projectiveModelCategory ModelCategory.rightInduced
  change ((trivialFibrations (D → M)).inverseImage (diagramToPi D M)).llp = _
  rw [trivialFibrations_diagramToPi_eq_rlp hgen]

/-- Projective trivial cofibrations are generated by the acyclic representable strict images. -/
lemma trivialCofibrations_projectiveModelCategory :
    @trivialCofibrations _ _
      (projectiveModelCategory hgen).categoryWithCofibrations
      (projectiveModelCategory hgen).categoryWithWeakEquivalences =
      (projectiveGenerators D J).rlp.llp := by
  let _ : ModelCategory (D → M) := piModelCategory
  let _ : HasFactorization
      ((fibrations (D → M)).inverseImage (diagramToPi D M)).llp
      ((fibrations (D → M)).inverseImage (diagramToPi D M)) := by
    rw [fibrations_diagramToPi_eq_rlp hgen]
    infer_instance
  unfold projectiveModelCategory ModelCategory.rightInduced
  change ((trivialFibrations (D → M)).inverseImage (diagramToPi D M)).llp ⊓
    (weakEquivalences (D → M)).inverseImage (diagramToPi D M) = _
  rw [rightInduced_trivialCofibrations_eq (diagramToPi D M)
    (llp_fibrations_diagramToPi_le_weakEquivalences (D := D) (M := M)),
    fibrations_diagramToPi_eq_rlp hgen]

/-- Projective trivial fibrations are levelwise trivial fibrations. -/
lemma trivialFibrations_projectiveModelCategory :
    @trivialFibrations _ _
      (projectiveModelCategory hgen).categoryWithFibrations
      (projectiveModelCategory hgen).categoryWithWeakEquivalences =
      (projectiveGenerators D I).rlp := by
  unfold projectiveModelCategory ModelCategory.rightInduced
  change (trivialFibrations (D → M)).inverseImage (diagramToPi D M) = _
  exact trivialFibrations_diagramToPi_eq_rlp hgen

/-- The named projective structure is cofibrantly generated by the displayed families. -/
theorem isCofibrantlyGenerated_projectiveModelCategory :
    @IsCofibrantlyGenerated.{w} (D ⥤ M) _ (projectiveModelCategory hgen)
      (projectiveGenerators D I) (projectiveGenerators D J)
      (isSmall_projectiveGenerators D I) (isSmall_projectiveGenerators D J) := by
  let _ : ModelCategory (D ⥤ M) := projectiveModelCategory hgen
  exact
    { hasSmallObjectArgument_I := inferInstance
      hasSmallObjectArgument_J := inferInstance
      cofibrations_eq := cofibrations_projectiveModelCategory hgen
      trivialCofibrations_eq := trivialCofibrations_projectiveModelCategory hgen }

end Model

/-- Existence and all five class computations for the cofibrantly generated projective model. -/
theorem exists_cofibrantlyGenerated_projective [ModelCategory M]
    [Small.{w} D] [LocallySmall.{w} D]
    [HasLimitsOfSize.{w, w} M] [HasColimitsOfSize.{w, w} M]
    {I J : MorphismProperty M} [I.IsSmall.{w}] [J.IsSmall.{w}]
    (hgen : IsCofibrantlyGenerated.{w} M I J)
    [HasSmallObjectArgument.{w} (projectiveGenerators D I)]
    [HasSmallObjectArgument.{w} (projectiveGenerators D J)] :
    ∃ MC : ModelCategory (D ⥤ M),
      @IsCofibrantlyGenerated.{w} (D ⥤ M) _ MC
        (projectiveGenerators D I) (projectiveGenerators D J)
        (isSmall_projectiveGenerators D I) (isSmall_projectiveGenerators D J) ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
        (weakEquivalences M).functorCategory D ∧
      @fibrations _ _ MC.categoryWithFibrations = (fibrations M).functorCategory D ∧
      @cofibrations _ _ MC.categoryWithCofibrations = (projectiveGenerators D I).rlp.llp ∧
      @trivialCofibrations _ _ MC.categoryWithCofibrations MC.categoryWithWeakEquivalences =
        (projectiveGenerators D J).rlp.llp ∧
      @trivialFibrations _ _ MC.categoryWithFibrations MC.categoryWithWeakEquivalences =
        (projectiveGenerators D I).rlp := by
  let MC : ModelCategory (D ⥤ M) := projectiveModelCategory hgen
  exact ⟨MC, isCofibrantlyGenerated_projectiveModelCategory hgen,
    weakEquivalences_projectiveModelCategory hgen, fibrations_projectiveModelCategory hgen,
    cofibrations_projectiveModelCategory hgen, trivialCofibrations_projectiveModelCategory hgen,
    trivialFibrations_projectiveModelCategory hgen⟩


section Combinatorial

variable [ModelCategory M] [Small.{w} D] [LocallySmall.{w} D]
variable {I J : MorphismProperty M} [I.IsSmall.{w}] [J.IsSmall.{w}]
variable [hcomb : IsCombinatorialModel.{w} M I J]


/-- The projective structure on a combinatorial model category is combinatorial. -/
theorem exists_combinatorialModel_projective :
    let _ : IsLocallyPresentable.{w} M := hcomb.isLocallyPresentable
    ∃ MC : ModelCategory (D ⥤ M),
      @IsCombinatorialModel.{w} (D ⥤ M) _ MC
        (projectiveGenerators D I) (projectiveGenerators D J)
        (isSmall_projectiveGenerators D I) (isSmall_projectiveGenerators D J) ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
        (weakEquivalences M).functorCategory D ∧
      @fibrations _ _ MC.categoryWithFibrations = (fibrations M).functorCategory D ∧
      @cofibrations _ _ MC.categoryWithCofibrations = (projectiveGenerators D I).rlp.llp ∧
      @trivialCofibrations _ _ MC.categoryWithCofibrations MC.categoryWithWeakEquivalences =
        (projectiveGenerators D J).rlp.llp ∧
      @trivialFibrations _ _ MC.categoryWithFibrations MC.categoryWithWeakEquivalences =
        (projectiveGenerators D I).rlp := by
  let _ : IsLocallyPresentable.{w} M := hcomb.isLocallyPresentable
  let _ : IsLocallyPresentable.{w} (D ⥤ M) := inferInstance
  let _ : HasSmallObjectArgument.{w} (projectiveGenerators D I) :=
    hasSmallObjectArgument_of_isLocallyPresentable _
  let _ : HasSmallObjectArgument.{w} (projectiveGenerators D J) :=
    hasSmallObjectArgument_of_isLocallyPresentable _
  obtain ⟨MC, hgen, hW, hF, hC, hTC, hTF⟩ :=
    exists_cofibrantlyGenerated_projective (D := D) (I := I) (J := J)
      hcomb.isCofibrantlyGenerated
  exact ⟨MC, ⟨hgen, inferInstance⟩, hW, hF, hC, hTC, hTF⟩

end Combinatorial


/-- The cofibrantly generated projective model for explicit generating families. -/
theorem exists_cofibrantlyGenerated_projective_ofHoms [ModelCategory M]
    [Small.{w} D] [LocallySmall.{w} D]
    [HasLimitsOfSize.{w, w} M] [HasColimitsOfSize.{w, w} M]
    {ι κ : Type w} {A B : ι → M} {A' B' : κ → M}
    (f : ∀ i, A i ⟶ B i) (g : ∀ i, A' i ⟶ B' i)
    (hgen : IsCofibrantlyGenerated.{w} M (ofHoms f) (ofHoms g))
    [HasSmallObjectArgument.{w} (ofHoms (fun x : Σ _ : D, ι ↦
      (evaluationLeftAdjoint M x.1).map (f x.2)))]
    [HasSmallObjectArgument.{w} (ofHoms (fun x : Σ _ : D, κ ↦
      (evaluationLeftAdjoint M x.1).map (g x.2)))] :
    ∃ MC : ModelCategory (D ⥤ M),
      @IsCofibrantlyGenerated.{w} (D ⥤ M) _ MC
        (ofHoms (fun x : Σ _ : D, ι ↦ (evaluationLeftAdjoint M x.1).map (f x.2)))
        (ofHoms (fun x : Σ _ : D, κ ↦ (evaluationLeftAdjoint M x.1).map (g x.2)))
        (isSmall_ofHoms _) (isSmall_ofHoms _) ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
        (weakEquivalences M).functorCategory D ∧
      @fibrations _ _ MC.categoryWithFibrations = (fibrations M).functorCategory D ∧
      @cofibrations _ _ MC.categoryWithCofibrations =
        (ofHoms (fun x : Σ _ : D, ι ↦ (evaluationLeftAdjoint M x.1).map (f x.2))).rlp.llp ∧
      @trivialCofibrations _ _ MC.categoryWithCofibrations MC.categoryWithWeakEquivalences =
        (ofHoms (fun x : Σ _ : D, κ ↦ (evaluationLeftAdjoint M x.1).map (g x.2))).rlp.llp ∧
      @trivialFibrations _ _ MC.categoryWithFibrations MC.categoryWithWeakEquivalences =
        (ofHoms (fun x : Σ _ : D, ι ↦ (evaluationLeftAdjoint M x.1).map (f x.2))).rlp := by
  let _ : HasSmallObjectArgument.{w} (projectiveGenerators D (ofHoms f)) := by
    rw [projectiveGenerators_ofHoms]
    infer_instance
  let _ : HasSmallObjectArgument.{w} (projectiveGenerators D (ofHoms g)) := by
    rw [projectiveGenerators_ofHoms]
    infer_instance
  simpa only [projectiveGenerators_ofHoms] using
    exists_cofibrantlyGenerated_projective (D := D) hgen

/-- The combinatorial projective model for explicit generating families. -/
theorem exists_combinatorialModel_projective_ofHoms [ModelCategory M]
    [Small.{w} D] [LocallySmall.{w} D]
    {ι κ : Type w} {A B : ι → M} {A' B' : κ → M}
    (f : ∀ i, A i ⟶ B i) (g : ∀ i, A' i ⟶ B' i)
    (hcomb : IsCombinatorialModel.{w} M (ofHoms f) (ofHoms g)) :
    let _ : IsLocallyPresentable.{w} M := hcomb.isLocallyPresentable
    ∃ MC : ModelCategory (D ⥤ M),
      @IsCombinatorialModel.{w} (D ⥤ M) _ MC
        (ofHoms (fun x : Σ _ : D, ι ↦ (evaluationLeftAdjoint M x.1).map (f x.2)))
        (ofHoms (fun x : Σ _ : D, κ ↦ (evaluationLeftAdjoint M x.1).map (g x.2)))
        (isSmall_ofHoms _) (isSmall_ofHoms _) ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
        (weakEquivalences M).functorCategory D ∧
      @fibrations _ _ MC.categoryWithFibrations = (fibrations M).functorCategory D ∧
      @cofibrations _ _ MC.categoryWithCofibrations =
        (ofHoms (fun x : Σ _ : D, ι ↦ (evaluationLeftAdjoint M x.1).map (f x.2))).rlp.llp ∧
      @trivialCofibrations _ _ MC.categoryWithCofibrations MC.categoryWithWeakEquivalences =
        (ofHoms (fun x : Σ _ : D, κ ↦ (evaluationLeftAdjoint M x.1).map (g x.2))).rlp.llp ∧
      @trivialFibrations _ _ MC.categoryWithFibrations MC.categoryWithWeakEquivalences =
        (ofHoms (fun x : Σ _ : D, ι ↦ (evaluationLeftAdjoint M x.1).map (f x.2))).rlp := by
  let _ : IsCombinatorialModel.{w} M (ofHoms f) (ofHoms g) := hcomb
  simpa only [projectiveGenerators_ofHoms] using
    (exists_combinatorialModel_projective (D := D) (I := ofHoms f) (J := ofHoms g))

end HomotopicalAlgebra.Projective
