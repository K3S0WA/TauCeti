/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Proper
public import TauCeti.AlgebraicTopology.ModelCategory.Smith
public import TauCeti.CategoryTheory.MorphismProperty.CobaseChangeStabilizer
public import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# The left proper form of Smith's recognition theorem

The strong cobase-change stabilizer is saturated. Consequently, the vertical two-pushout
hypothesis on a small generating class extends to its whole lifting saturation. We use this to
prove pushout and transfinite-composition stability of the weak cofibrations and to assemble a
left proper model structure with the classes prescribed by Smith's theorem.

The theorem taking a solution-set condition is independent of accessibility. A second theorem
uses the accessible formulation of that condition; small filtered-colimit generation supplies
these accessibility hypotheses elsewhere.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- Intersections preserve stability under transfinite composition. -/
lemma isStableUnderTransfiniteComposition_inf {P Q : MorphismProperty C}
    [P.IsStableUnderTransfiniteComposition.{w}]
    [Q.IsStableUnderTransfiniteComposition.{w}] :
    (P ⊓ Q).IsStableUnderTransfiniteComposition.{w} where
  isStableUnderTransfiniteCompositionOfShape J _ _ _ _ :=
    ⟨fun _ _ _ ⟨h⟩ ↦
      ⟨P.transfiniteCompositionsOfShape_le J _ (h.ofLE inf_le_left).mem,
        Q.transfiniteCompositionsOfShape_le J _ (h.ofLE inf_le_right).mem⟩⟩

/-- The lifting saturation of a small class contained in the strong stabilizer is contained in
it as well. -/
lemma llp_rlp_le_verticalPushoutStabilizer {W I : MorphismProperty C}
    [HasSmallObjectArgument.{w} I] [HasPushouts C] [HasCoproducts.{w} C]
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [W.IsStableUnderFilteredColimits.{w, w}]
    (hW : isomorphisms C ≤ W) (hI : I ≤ verticalPushoutStabilizer W) :
    I.rlp.llp ≤ verticalPushoutStabilizer W := by
  let _ := verticalPushoutStabilizer_isStableUnderRetracts (W := W)
  let _ := verticalPushoutStabilizer_isStableUnderCobaseChange W
  let _ := verticalPushoutStabilizer_isStableUnderCoproducts hW
  let _ := verticalPushoutStabilizer_isStableUnderTransfiniteComposition hW
  exact llp_rlp_le_of_le_of_isStable I _ hI

/-- Weak cofibrations are stable under pushouts when all cofibrations belong to the one-square
stabilizer of `W`. -/
lemma isStableUnderCobaseChange_inf_llp_rlp {W I : MorphismProperty C}
    [HasSmallObjectArgument.{w} I] [HasPushouts C] [W.HasTwoOutOfThreeProperty]
    (hI : I.rlp ≤ W) (hP : I.rlp.llp ≤ cobaseChangeStabilizer W) :
    (I.rlp.llp ⊓ W).IsStableUnderCobaseChange := by
  constructor
  intro A A' B B' f a f' b sq hf
  let d := factorizationData I.rlp.llp I.rlp a
  have s : IsPushout (d.i ≫ d.p) f f' b := by rwa [d.fac]
  let t := IsPushout.of_hasPushout d.i f
  let q := t.desc (d.p ≫ f') b (by rw [← Category.assoc, s.w])
  let u : IsPushout d.p (pushout.inl d.i f) f' q := IsPushout.of_left' s t
  have h₁cof : I.rlp.llp (pushout.inl d.i f) :=
    IsStableUnderCobaseChange.of_isPushout t hf.1
  have h₁W : W (pushout.inl d.i f) := (hP _ d.hi).of_isPushout t hf.2
  have hpW : W d.p := hI _ d.hp
  have h₂W : W q := (hP _ h₁cof).of_isPushout u.flip hpW
  have hcomp : W (d.p ≫ f') := by
    rw [u.w]
    exact W.comp_mem _ _ h₁W h₂W
  exact ⟨IsStableUnderCobaseChange.of_isPushout u h₁cof, W.of_precomp _ _ hpW hcomp⟩

/-- The lifting saturation of the strong stabilizer hypothesis gives left properness for the
corresponding classes. -/
lemma isStableUnderCobaseChangeAgainst_of_llp_rlp_le
    {W I : MorphismProperty C} (hP : I.rlp.llp ≤ cobaseChangeStabilizer W) :
    W.IsStableUnderCobaseChangeAgainst I.rlp.llp :=
  (isStableUnderCobaseChangeAgainst_iff _ _).2 fun _ _ _ _ _ _ _ _ sq hl ht ↦
    (hP _ hl).of_isPushout sq.flip ht

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

open CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- Smith's left proper recognition theorem with a solution-set condition. The weak
equivalences contain isomorphisms, have two out of three, are retract-stable and are stable
under filtered colimits. The small class `I` satisfies the vertical two-pushout condition. -/
theorem exists_leftProperModelCategory_of_solutionSetCondition
    [IsLocallyPresentable.{w} C] (W I : MorphismProperty C) [I.IsSmall.{w}]
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [W.IsStableUnderFilteredColimits.{w, w}]
    (hW : isomorphisms C ≤ W) (hI : I.rlp ≤ W)
    (hP : I ≤ verticalPushoutStabilizer W)
    (hS : SolutionSetConditionAt.{w} W I) :
    ∃ MC : ModelCategory C,
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences = W ∧
      @cofibrations _ _ MC.categoryWithCofibrations = I.rlp.llp ∧
      @fibrations _ _ MC.categoryWithFibrations = (I.rlp.llp ⊓ W).rlp ∧
      (∃ J : MorphismProperty C, J.IsSmall.{w} ∧ J.rlp.llp = I.rlp.llp ⊓ W) ∧
      @IsLeftProper C _ MC.categoryWithWeakEquivalences MC.categoryWithCofibrations := by
  let _ : W.IsMultiplicative :=
    { id_mem X := hW _ (isomorphisms.infer_property _)
      comp_mem f g := W.comp_mem f g }
  let _ : W.RespectsIso := respectsIso_of_isStableUnderComposition hW
  let _ : HasSmallObjectArgument.{w} I := hasSmallObjectArgument_of_isLocallyPresentable I
  have hP' : I.rlp.llp ≤ verticalPushoutStabilizer W :=
    llp_rlp_le_verticalPushoutStabilizer hW hP
  have hP'' : I.rlp.llp ≤ cobaseChangeStabilizer W :=
    hP'.trans (verticalPushoutStabilizer_le_cobaseChangeStabilizer W)
  let _ : (I.rlp.llp ⊓ W).IsStableUnderCobaseChange :=
    isStableUnderCobaseChange_inf_llp_rlp hI hP''
  let _ : W.IsStableUnderTransfiniteComposition.{w} := inferInstance
  let _ : (I.rlp.llp ⊓ W).IsStableUnderTransfiniteComposition.{w} :=
    isStableUnderTransfiniteComposition_inf
  obtain ⟨J, hJsmall, hJ, hd⟩ := exists_isSmall_isDenseBetween W I hI hS
  let _ : J.IsSmall.{w} := hJsmall
  let M := smithModelCategory W I J hI hJ hd
  refine ⟨M, weakEquivalences_smithModelCategory W I J hI hJ hd,
    cofibrations_smithModelCategory W I J hI hJ hd,
    fibrations_smithModelCategory W I J hI hJ hd,
    ⟨J, hJsmall, llp_rlp_eq_inf_of_isDenseBetween W I J hJ hd⟩, ?_⟩
  rw [IsLeftProper, weakEquivalences_smithModelCategory, cofibrations_smithModelCategory]
  exact isStableUnderCobaseChangeAgainst_of_llp_rlp_le hP''

/-- The left proper Smith theorem with small filtered-colimit generation. No accessibility or
retract-closure hypothesis is needed: these follow from filtered generation and stability. -/
theorem exists_leftProperModelCategory_of_hasSmallFilteredGenerator
    [IsLocallyPresentable.{w} C] (W I : MorphismProperty C) [I.IsSmall.{w}]
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderFilteredColimits.{w, w}]
    (hgen : W.objectPropertyArrow.HasSmallFilteredGenerator.{w})
    (hW : isomorphisms C ≤ W) (hI : I.rlp ≤ W)
    (hP : I ≤ verticalPushoutStabilizer W) :
    ∃ MC : ModelCategory C,
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences = W ∧
      @cofibrations _ _ MC.categoryWithCofibrations = I.rlp.llp ∧
      @fibrations _ _ MC.categoryWithFibrations = (I.rlp.llp ⊓ W).rlp ∧
      (∃ J : MorphismProperty C, J.IsSmall.{w} ∧ J.rlp.llp = I.rlp.llp ⊓ W) ∧
      @IsLeftProper C _ MC.categoryWithWeakEquivalences MC.categoryWithCofibrations := by
  let _ : W.IsStableUnderRetracts := isStableUnderRetracts_of_isStableUnderFilteredColimits W
  exact exists_leftProperModelCategory_of_solutionSetCondition W I hW hI hP
    (solutionSetConditionAt_of_isStableUnderFilteredColimits W I hgen)

/-- Accessibility supplies the solution-set condition for the left proper Smith theorem. -/
theorem exists_leftProperModelCategory_of_isAccessible
    [IsLocallyPresentable.{w} C] (W I : MorphismProperty C) [I.IsSmall.{w}]
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [W.IsStableUnderFilteredColimits.{w, w}]
    [IsAccessibleCategory.{w}
      (ObjectProperty.FullSubcategory (fun f : Arrow C ↦ W f.hom))]
    [IsAccessibleCategory.{w} (Arrow C)]
    [(ObjectProperty.ι (fun f : Arrow C ↦ W f.hom)).IsAccessible.{w}]
    (hW : isomorphisms C ≤ W) (hI : I.rlp ≤ W)
    (hP : I ≤ verticalPushoutStabilizer W) :
    ∃ MC : ModelCategory C,
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences = W ∧
      @cofibrations _ _ MC.categoryWithCofibrations = I.rlp.llp ∧
      @fibrations _ _ MC.categoryWithFibrations = (I.rlp.llp ⊓ W).rlp ∧
      (∃ J : MorphismProperty C, J.IsSmall.{w} ∧ J.rlp.llp = I.rlp.llp ⊓ W) ∧
      @IsLeftProper C _ MC.categoryWithWeakEquivalences MC.categoryWithCofibrations :=
  exists_leftProperModelCategory_of_solutionSetCondition W I hW hI hP
    (solutionSetConditionAt_of_isAccessible W I)

/-- On types, taking every map to be a weak equivalence satisfies the left proper Smith
hypotheses for the usual singleton generating class. -/
example : ∃ MC : ModelCategory (Type u),
    @weakEquivalences _ _ MC.categoryWithWeakEquivalences = ⊤ ∧
    @IsLeftProper _ _ MC.categoryWithWeakEquivalences MC.categoryWithCofibrations := by
  let W : MorphismProperty (Type u) := ⊤
  let i : PEmpty.{u + 1} ⟶ PUnit.{u + 1} :=
    ConcreteCategory.ofHom (TypeCat.Fun.mk (fun (x : PEmpty.{u + 1}) ↦ PEmpty.elim x))
  let I : MorphismProperty (Type u) := ofHoms (fun _ : PUnit.{u + 1} ↦ i)
  let _ : I.IsSmall.{u} := inferInstance
  let _ : W.HasTwoOutOfThreeProperty := by dsimp only [W]; infer_instance
  let _ : W.IsStableUnderRetracts := ⟨fun _ _ ↦ trivial⟩
  let _ : W.IsStableUnderFilteredColimits.{u, u} := by
    constructor
    intro J _ _
    constructor
    intros
    trivial
  have hP : I ≤ verticalPushoutStabilizer W := by
    intro A B j _
    rw [mem_verticalPushoutStabilizer_iff]
    intros
    trivial
  have hS : SolutionSetConditionAt.{u} W I := .of (by
    intro A B j _
    refine ⟨ofHoms (fun _ : PUnit.{u + 1} ↦ j), inferInstance, le_top, ?_⟩
    intro X Y f _ sq
    exact ⟨A, B, j, .mk PUnit.unit, 𝟙 _, sq, Category.id_comp _⟩)
  obtain ⟨MC, hMW, _, _, _, hproper⟩ :=
    exists_leftProperModelCategory_of_solutionSetCondition W I le_top le_top hP hS
  exact ⟨MC, by simpa only [W] using hMW, hproper⟩

end HomotopicalAlgebra
