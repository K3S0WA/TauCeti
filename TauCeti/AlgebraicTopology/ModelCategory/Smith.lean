/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Presentable.Type
public import TauCeti.AlgebraicTopology.ModelCategory.Accessible
public import TauCeti.AlgebraicTopology.ModelCategory.Recognition
public import TauCeti.AlgebraicTopology.ModelCategory.SolutionSetCondition
public import TauCeti.CategoryTheory.MorphismProperty.CoproductSaturation
public import TauCeti.CategoryTheory.Presentable.LocallyPresentable
public import TauCeti.CategoryTheory.Presentable.SmallObjectArgument

/-!
# Smith's recognition theorem

This file contains an alternate decomposition of Beke's proof. The construction starts with
a small dense set of weak cofibrations supplied by the solution-set condition. Density
compares right-lifting classes, the ordinary retract argument compares their left-lifting
classes, and saturation under coproducts follows from transfinite composition. The resulting
named model structure has the weak equivalences, cofibrations, and fibrations specified by
Smith's theorem.

## References

* T. Beke, *Sheafifiable homotopy model categories*, 2000, Theorem 1.7 and Lemmas 1.8–1.9.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

universe w v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- `J` is dense between `I` and `W` when every square from a map in `I` to a map in `W`
factors through a map in `J`. -/
def IsDenseBetween (J I W : MorphismProperty C) : Prop :=
  ∀ ⦃A B : C⦄ (i : A ⟶ B), I i →
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      ∀ sq : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f,
        ∃ (P Q : C) (j : P ⟶ Q), J j ∧
          ∃ (a : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk j)
            (b : CategoryTheory.Arrow.mk j ⟶ CategoryTheory.Arrow.mk f), a ≫ b = sq

namespace IsDenseBetween

variable {J I W : MorphismProperty C}

/-- Introduce density from its per-square factorization property. -/
lemma of (h : ∀ ⦃A B : C⦄ (i : A ⟶ B), I i →
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      ∀ sq : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f,
        ∃ (P Q : C) (j : P ⟶ Q), J j ∧
          ∃ (a : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk j)
            (b : CategoryTheory.Arrow.mk j ⟶ CategoryTheory.Arrow.mk f), a ≫ b = sq) :
    IsDenseBetween J I W := h

/-- Extract the intermediate map and the two factorization squares supplied by density. -/
lemma exists_factorization (h : IsDenseBetween J I W) {A B : C} (i : A ⟶ B) (hi : I i)
    {X Y : C} (f : X ⟶ Y) (hf : W f) (sq : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f) :
    ∃ (P Q : C) (j : P ⟶ Q), J j ∧
      ∃ (a : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk j)
        (b : CategoryTheory.Arrow.mk j ⟶ CategoryTheory.Arrow.mk f), a ≫ b = sq :=
  h i hi f hf sq

end IsDenseBetween

/-- A nonvacuous density example: every square factors through its own left map. -/
example : IsDenseBetween
    (ofHoms (fun f : CategoryTheory.Arrow (Discrete (Fin 2)) ↦ f.hom))
    (⊤ : MorphismProperty (Discrete (Fin 2))) (⊤ : MorphismProperty (Discrete (Fin 2))) :=
  .of (by
    intro A B i _ X Y f _ sq
    exact ⟨A, B, i, .mk (CategoryTheory.Arrow.mk i), 𝟙 _, sq, Category.id_comp _⟩)

/-- Density between `I` and `W` directly identifies the `I`-injective maps among the
`J`-injective weak equivalences. -/
lemma inf_rlp_le_rlp_of_isDenseBetween {W I J : MorphismProperty C}
    (h : IsDenseBetween J I W) : W ⊓ J.rlp ≤ I.rlp := by
  intro X Y p hp A B i hi
  rw [CategoryTheory.Arrow.hasLiftingProperty_iff]
  intro sq
  obtain ⟨P, Q, j, hj, a, b, hab⟩ := h.exists_factorization i hi p hp.1 sq
  have hjp : HasLiftingProperty j p := hp.2 j hj
  obtain ⟨l⟩ := (CategoryTheory.Arrow.hasLiftingProperty_iff j p).1 hjp b
  exact ⟨{
    l := a.right ≫ l.l
    fac_left := by
      rw [← Category.assoc, ← a.w, Category.assoc, l.fac_left,
        ← CategoryTheory.Arrow.comp_left, hab]
    fac_right := by rw [Category.assoc, l.fac_right, ← CategoryTheory.Arrow.comp_right, hab] }⟩

section SmithConstruction

/-- A chosen solution set at each member of `I`. -/
private noncomputable def smithSolutionSet (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (i : I.toSet) : MorphismProperty C :=
  (hW.exists_solutionSet i.val.hom i.property).choose

private instance smithSolutionSet_isSmall (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (i : I.toSet) :
    (smithSolutionSet W I hW i).IsSmall.{w} :=
  (hW.exists_solutionSet i.val.hom i.property).choose_spec.1

private lemma smithSolutionSet_le (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (i : I.toSet) : smithSolutionSet W I hW i ≤ W :=
  (hW.exists_solutionSet i.val.hom i.property).choose_spec.2.1

private lemma smithSolutionSet_factors (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (i : I.toSet) {X Y : C} (f : X ⟶ Y)
    (hf : W f) (sq : CategoryTheory.Arrow.mk i.val.hom ⟶ CategoryTheory.Arrow.mk f) :
    ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : smithSolutionSet W I hW i f')
      (a : CategoryTheory.Arrow.mk i.val.hom ⟶ CategoryTheory.Arrow.mk f')
      (b : CategoryTheory.Arrow.mk f' ⟶ CategoryTheory.Arrow.mk f), a ≫ b = sq :=
  (hW.exists_solutionSet i.val.hom i.property).choose_spec.2.2 f hf sq

/-- The small type indexing all squares from `I` to their chosen solution sets. -/
private noncomputable def SmithIndex (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) : Type (max u v) :=
  Σ (i : I.toSet) (f : (smithSolutionSet W I hW i).toSet),
    CategoryTheory.Arrow.mk i.val.hom ⟶ CategoryTheory.Arrow.mk f.val.hom

private instance smithIndex_small (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [I.IsSmall.{w}] [LocallySmall.{w} C] :
    Small.{w} (SmithIndex W I hW) := by
  let _ : LocallySmall.{w} (CategoryTheory.Arrow C) :=
    inferInstanceAs (LocallySmall.{w} (Comma (𝟭 C) (𝟭 C)))
  unfold SmithIndex
  infer_instance

/-- The map supplied by Beke's pushout-and-factorization construction, together with the
characterizations used below. -/
private structure BekeInterpolationData (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (s : SmithIndex W I hW) where
  Q : C
  j : s.2.1.val.left ⟶ Q
  q : Q ⟶ s.2.1.val.right
  hi : I.rlp.llp j
  hp : I.rlp q
  fac : j ≫ q = s.2.1.val.hom
  l : s.1.val.right ⟶ Q
  hl : s.2.2.left ≫ j = s.1.val.hom ≫ l
  lq : l ≫ q = s.2.2.right

/-- Beke's construction: push out `i` along the left side of the square, factor the
resulting corner map by the ordinary small object argument, and compose with the pushout
coprojection. -/
private noncomputable def bekeInterpolationData (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] (s : SmithIndex W I hW) :
    BekeInterpolationData W I hW s := by
  let c := pushout.desc s.2.2.right s.2.1.val.hom s.2.2.w.symm
  let d := factorizationData I.rlp.llp I.rlp c
  exact {
    Q := d.Z
    j := pushout.inr s.1.val.hom s.2.2.left ≫ d.i
    q := d.p
    hi := (I.rlp.llp).comp_mem _ _
      (IsStableUnderCobaseChange.of_isPushout
        (IsPushout.of_hasPushout s.1.val.hom s.2.2.left).flip
        (I.le_llp_rlp _ s.1.property)) d.hi
    hp := d.hp
    fac := by
      dsimp
      rw [Category.assoc, d.fac]
      exact pushout.inr_desc _ _ _
    l := pushout.inl s.1.val.hom s.2.2.left ≫ d.i
    hl := by simp only [← Category.assoc, pushout.condition]
    lq := by
      dsimp
      rw [Category.assoc, d.fac]
      exact pushout.inl_desc _ _ _ }

/-- The square from the original map in `I` to Beke's interpolant. -/
private noncomputable def bekeFirst (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] (s : SmithIndex W I hW) :
    CategoryTheory.Arrow.mk s.1.val.hom ⟶
      CategoryTheory.Arrow.mk (bekeInterpolationData W I hW s).j :=
  CategoryTheory.Arrow.homMk' s.2.2.left (bekeInterpolationData W I hW s).l
    (bekeInterpolationData W I hW s).hl

/-- The square from Beke's interpolant to any target of the solution-set square. -/
private noncomputable def bekeSecond (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] (s : SmithIndex W I hW) {X Y : C} (f : X ⟶ Y)
    (b : CategoryTheory.Arrow.mk s.2.1.val.hom ⟶ CategoryTheory.Arrow.mk f) :
    CategoryTheory.Arrow.mk (bekeInterpolationData W I hW s).j ⟶ CategoryTheory.Arrow.mk f := by
  let d := bekeInterpolationData W I hW s
  exact CategoryTheory.Arrow.homMk' b.left (d.q ≫ b.right) (by
    rw [← Category.assoc, d.fac]
    exact b.w)

/-- The two squares produced by Beke's construction interpolate the original solution-set
square. -/
private lemma bekeFirst_comp_bekeSecond (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] (s : SmithIndex W I hW) {X Y : C} (f : X ⟶ Y)
    (b : CategoryTheory.Arrow.mk s.2.1.val.hom ⟶ CategoryTheory.Arrow.mk f) :
    bekeFirst W I hW s ≫ bekeSecond W I hW s f b = s.2.2 ≫ b := by
  let d := bekeInterpolationData W I hW s
  apply CategoryTheory.Arrow.hom_ext
  · rfl
  · simp only [bekeFirst, bekeSecond, CategoryTheory.Arrow.comp_right,
      CategoryTheory.Arrow.homMk'_right]
    rw [← Category.assoc, d.lq]

private lemma bekeInterpolationData_mem (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] [W.HasTwoOutOfThreeProperty]
    (hI : I.rlp ≤ W) (s : SmithIndex W I hW) :
    (I.rlp.llp ⊓ W) (bekeInterpolationData W I hW s).j := by
  let d := bekeInterpolationData W I hW s
  refine ⟨d.hi, ?_⟩
  apply W.of_postcomp d.j d.q (hI _ d.hp)
  rw [d.fac]
  exact smithSolutionSet_le W I hW _ _ s.2.1.property

/-- Beke's Lemma 1.9: the solution-set condition supplies a small family of weak
cofibrations which is dense between `I` and `W`. -/
theorem exists_isSmall_isDenseBetween [IsLocallyPresentable.{w} C]
    (W I : MorphismProperty C) [I.IsSmall.{w}] [W.HasTwoOutOfThreeProperty]
    (hI : I.rlp ≤ W) (hW : SolutionSetConditionAt.{w} W I) :
    ∃ J : MorphismProperty C, J.IsSmall.{w} ∧
      J ≤ I.rlp.llp ⊓ W ∧ IsDenseBetween J I W := by
  let _ : HasSmallObjectArgument.{w} I := hasSmallObjectArgument_of_isLocallyPresentable I
  refine ⟨ofHoms (fun s : SmithIndex W I hW ↦ (bekeInterpolationData W I hW s).j),
    inferInstance, ?_, ?_⟩
  · rintro A B j ⟨s⟩
    exact bekeInterpolationData_mem W I hW hI s
  · intro A B i hi X Y f hf sq
    let ii : I.toSet := ⟨CategoryTheory.Arrow.mk i, hi⟩
    obtain ⟨P, Q, g, hg, a, b, hab⟩ := smithSolutionSet_factors W I hW ii f hf sq
    let s : SmithIndex W I hW := ⟨ii, ⟨CategoryTheory.Arrow.mk g, hg⟩, a⟩
    refine ⟨_, _, (bekeInterpolationData W I hW s).j, .mk s,
      bekeFirst W I hW s, bekeSecond W I hW s f b, ?_⟩
    exact (bekeFirst_comp_bekeSecond W I hW s f b).trans hab

end SmithConstruction

section NamedSmithConstruction

variable [IsLocallyPresentable.{w} C] (W I : MorphismProperty C)
variable [I.IsSmall.{w}] [W.HasTwoOutOfThreeProperty]
variable (hI : I.rlp ≤ W) (hW : SolutionSetConditionAt.{w} W I)

/-- The small weak-cofibration generator chosen by Smith's solution-set construction. -/
noncomputable def smithGenerator : MorphismProperty C :=
  (exists_isSmall_isDenseBetween W I hI hW).choose

/-- Smith's chosen generator is small. -/
lemma smithGenerator_isSmall : (smithGenerator W I hI hW).IsSmall.{w} :=
  (exists_isSmall_isDenseBetween W I hI hW).choose_spec.1

/-- Every chosen Smith generator is a weak cofibration. -/
lemma smithGenerator_le : smithGenerator W I hI hW ≤ I.rlp.llp ⊓ W :=
  (exists_isSmall_isDenseBetween W I hI hW).choose_spec.2.1

/-- The chosen Smith generator is dense between `I` and `W`. -/
lemma isDenseBetween_smithGenerator : IsDenseBetween (smithGenerator W I hI hW) I W :=
  (exists_isSmall_isDenseBetween W I hI hW).choose_spec.2.2

end NamedSmithConstruction

/-- The lifting closure of a small class is contained in any class which is closed under
retracts, pushouts, coproducts, and transfinite compositions. -/
lemma llp_rlp_le_of_le_of_isStable (J K : MorphismProperty C)
    [HasSmallObjectArgument.{w} J] [K.IsStableUnderRetracts]
    [K.IsStableUnderCobaseChange] [IsStableUnderCoproducts.{w} K]
    [K.IsStableUnderTransfiniteComposition.{w}] (h : J ≤ K) : J.rlp.llp ≤ K := by
  rw [J.llp_rlp_of_hasSmallObjectArgument, retracts_le_iff,
    transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
  exact h

/-- A small dense family contained in `I.rlp.llp ⊓ W` generates exactly that class. The
small object argument supplies saturation by coproducts, pushouts, transfinite compositions,
and retracts; density and the retract argument supply the reverse inclusion. -/
lemma llp_rlp_eq_inf_of_isDenseBetween [HasCoproducts.{w} C]
    (W I J : MorphismProperty C) [HasSmallObjectArgument.{w} J]
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [(I.rlp.llp ⊓ W).IsStableUnderCobaseChange]
    [(I.rlp.llp ⊓ W).IsStableUnderTransfiniteComposition.{w}]
    (hJ : J ≤ I.rlp.llp ⊓ W) (hd : IsDenseBetween J I W) :
    J.rlp.llp = I.rlp.llp ⊓ W := by
  let _ : IsStableUnderCoproducts.{w} (I.rlp.llp ⊓ W) :=
    isStableUnderCoproducts_of_isStableUnderTransfiniteComposition (I.rlp.llp ⊓ W)
  have hJsat : J.rlp.llp ≤ I.rlp.llp ⊓ W := llp_rlp_le_of_le_of_isStable J _ hJ
  have hd' : W ⊓ J.rlp ≤ I.rlp := inf_rlp_le_rlp_of_isDenseBetween hd
  have hJsat' : J.rlp.llp ≤ W ⊓ I.rlp.llp := by simpa only [inf_comm] using hJsat
  have hrev : W ⊓ I.rlp.llp ≤ J.rlp.llp :=
    inf_llp_rlp_le_llp_rlp_of_inf_rlp_le_rlp W I J (hJsat'.trans inf_le_left) hd'
  exact le_antisymm hJsat ((inf_comm I.rlp.llp W).le.trans hrev)

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

open CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

section SmithModelCategory

variable [IsLocallyPresentable.{w} C] (W I J : MorphismProperty C)
variable [I.IsSmall.{w}] [J.IsSmall.{w}]
variable [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
variable [(I.rlp.llp ⊓ W).IsStableUnderCobaseChange]
variable [(I.rlp.llp ⊓ W).IsStableUnderTransfiniteComposition.{w}]
variable (hI : I.rlp ≤ W) (hJ : J ≤ I.rlp.llp ⊓ W)
variable (hd : IsDenseBetween J I W)

include hI hJ hd

private theorem exists_smithModelCategory :
    ∃ M : ModelCategory C,
      @weakEquivalences _ _ M.categoryWithWeakEquivalences = W ∧
      @cofibrations _ _ M.categoryWithCofibrations = I.rlp.llp ∧
      @fibrations _ _ M.categoryWithFibrations = J.rlp ∧
      @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences =
        J.rlp.llp ∧
      @trivialFibrations _ _ M.categoryWithFibrations M.categoryWithWeakEquivalences = I.rlp := by
  let _ : HasSmallObjectArgument.{w} I := hasSmallObjectArgument_of_isLocallyPresentable I
  let _ : HasSmallObjectArgument.{w} J := hasSmallObjectArgument_of_isLocallyPresentable J
  let _ : IsStableUnderCoproducts.{w} (I.rlp.llp ⊓ W) :=
    isStableUnderCoproducts_of_isStableUnderTransfiniteComposition (I.rlp.llp ⊓ W)
  have hJsat : J.rlp.llp ≤ I.rlp.llp ⊓ W := llp_rlp_le_of_le_of_isStable J _ hJ
  have hJsat' : J.rlp.llp ≤ W ⊓ I.rlp.llp := by simpa only [inf_comm] using hJsat
  exact exists_modelCategory_of_generators W I J hJsat' hI
    (.inr (inf_rlp_le_rlp_of_isDenseBetween hd))

/-- Smith's model structure determined by a small dense family `J`. The category is locally
presentable; `I` and `J` are small; `W` has two out of three and is retract-stable; `I.rlp`
is contained in `W`; `I.rlp.llp ⊓ W` is stable under pushouts and transfinite composition;
and `J` is contained in that class and dense between `I` and `W`. -/
@[instance_reducible]
noncomputable def smithModelCategory : ModelCategory C :=
  (exists_smithModelCategory W I J hI hJ hd).choose

/-- The weak equivalences of Smith's model structure are `W`. -/
lemma weakEquivalences_smithModelCategory :
    @weakEquivalences _ _ (smithModelCategory W I J hI hJ hd).categoryWithWeakEquivalences =
      W :=
  (exists_smithModelCategory W I J hI hJ hd).choose_spec.1

/-- The cofibrations of Smith's model structure are `I.rlp.llp`. -/
lemma cofibrations_smithModelCategory :
    @cofibrations _ _ (smithModelCategory W I J hI hJ hd).categoryWithCofibrations =
      I.rlp.llp :=
  (exists_smithModelCategory W I J hI hJ hd).choose_spec.2.1

/-- The fibrations of Smith's model structure are `(I.rlp.llp ⊓ W).rlp`. -/
lemma fibrations_smithModelCategory :
    @fibrations _ _ (smithModelCategory W I J hI hJ hd).categoryWithFibrations =
      (I.rlp.llp ⊓ W).rlp := by
  let _ : HasSmallObjectArgument.{w} J := hasSmallObjectArgument_of_isLocallyPresentable J
  calc
    _ = J.rlp := (exists_smithModelCategory W I J hI hJ hd).choose_spec.2.2.1
    _ = J.rlp.llp.rlp := (rlp_llp_rlp J).symm
    _ = (I.rlp.llp ⊓ W).rlp :=
      congrArg (fun T : MorphismProperty C ↦ T.rlp)
        (llp_rlp_eq_inf_of_isDenseBetween W I J hJ hd)

/-- The trivial cofibrations of Smith's model structure are `I.rlp.llp ⊓ W`. -/
lemma trivialCofibrations_smithModelCategory :
    @trivialCofibrations _ _ (smithModelCategory W I J hI hJ hd).categoryWithCofibrations
      (smithModelCategory W I J hI hJ hd).categoryWithWeakEquivalences =
        I.rlp.llp ⊓ W := by
  let _ : HasSmallObjectArgument.{w} J := hasSmallObjectArgument_of_isLocallyPresentable J
  exact (exists_smithModelCategory W I J hI hJ hd).choose_spec.2.2.2.1.trans
    (llp_rlp_eq_inf_of_isDenseBetween W I J hJ hd)

/-- The trivial fibrations of Smith's model structure are `I.rlp`. -/
lemma trivialFibrations_smithModelCategory :
    @trivialFibrations _ _ (smithModelCategory W I J hI hJ hd).categoryWithFibrations
      (smithModelCategory W I J hI hJ hd).categoryWithWeakEquivalences = I.rlp :=
  (exists_smithModelCategory W I J hI hJ hd).choose_spec.2.2.2.2

end SmithModelCategory

section NamedSmithModelCategory

variable [IsLocallyPresentable.{w} C] (W I : MorphismProperty C)
variable [I.IsSmall.{w}] [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
variable [(I.rlp.llp ⊓ W).IsStableUnderCobaseChange]
variable [(I.rlp.llp ⊓ W).IsStableUnderTransfiniteComposition.{w}]
variable (hI : I.rlp ≤ W) (hW : SolutionSetConditionAt.{w} W I)

/-- The model structure chosen by Smith's recognition theorem, with its canonical small
generator. -/
@[instance_reducible]
noncomputable def smithRecognizedModel : ModelCategory C := by
  let _ : (smithGenerator W I hI hW).IsSmall.{w} := smithGenerator_isSmall W I hI hW
  exact smithModelCategory W I (smithGenerator W I hI hW) hI
    (smithGenerator_le W I hI hW) (isDenseBetween_smithGenerator W I hI hW)

/-- The weak equivalences of the named Smith model are `W`. -/
lemma weakEquivalences_smithRecognizedModel :
    @weakEquivalences _ _ (smithRecognizedModel W I hI hW).categoryWithWeakEquivalences = W := by
  let _ : (smithGenerator W I hI hW).IsSmall.{w} := smithGenerator_isSmall W I hI hW
  exact weakEquivalences_smithModelCategory W I (smithGenerator W I hI hW) hI
    (smithGenerator_le W I hI hW) (isDenseBetween_smithGenerator W I hI hW)

/-- The cofibrations of the named Smith model are generated by `I`. -/
lemma cofibrations_smithRecognizedModel :
    @cofibrations _ _ (smithRecognizedModel W I hI hW).categoryWithCofibrations = I.rlp.llp := by
  let _ : (smithGenerator W I hI hW).IsSmall.{w} := smithGenerator_isSmall W I hI hW
  exact cofibrations_smithModelCategory W I (smithGenerator W I hI hW) hI
    (smithGenerator_le W I hI hW) (isDenseBetween_smithGenerator W I hI hW)

/-- The fibrations of the named Smith model are right-orthogonal to its chosen generator. -/
lemma fibrations_smithRecognizedModel :
    @fibrations _ _ (smithRecognizedModel W I hI hW).categoryWithFibrations =
      (smithGenerator W I hI hW).rlp := by
  let _ : (smithGenerator W I hI hW).IsSmall.{w} := smithGenerator_isSmall W I hI hW
  let _ : HasSmallObjectArgument.{w} (smithGenerator W I hI hW) :=
    hasSmallObjectArgument_of_isLocallyPresentable _
  let hJ := smithGenerator_le W I hI hW
  let hd := isDenseBetween_smithGenerator W I hI hW
  calc
    _ = (I.rlp.llp ⊓ W).rlp := fibrations_smithModelCategory W I _ hI hJ hd
    _ = (smithGenerator W I hI hW).rlp.llp.rlp := by
      rw [llp_rlp_eq_inf_of_isDenseBetween W I _ hJ hd]
    _ = (smithGenerator W I hI hW).rlp := rlp_llp_rlp _

/-- The trivial cofibrations are generated by the chosen Smith generator. -/
lemma trivialCofibrations_smithRecognizedModel :
    @trivialCofibrations _ _ (smithRecognizedModel W I hI hW).categoryWithCofibrations
      (smithRecognizedModel W I hI hW).categoryWithWeakEquivalences =
        (smithGenerator W I hI hW).rlp.llp := by
  let _ : (smithGenerator W I hI hW).IsSmall.{w} := smithGenerator_isSmall W I hI hW
  let _ : HasSmallObjectArgument.{w} (smithGenerator W I hI hW) :=
    hasSmallObjectArgument_of_isLocallyPresentable _
  let hJ := smithGenerator_le W I hI hW
  let hd := isDenseBetween_smithGenerator W I hI hW
  exact (trivialCofibrations_smithModelCategory W I _ hI hJ hd).trans
    (llp_rlp_eq_inf_of_isDenseBetween W I _ hJ hd).symm

/-- The trivial cofibrations of the named Smith model are the weak cofibrations. -/
lemma trivialCofibrations_smithRecognizedModel_eq_inf :
    @trivialCofibrations _ _ (smithRecognizedModel W I hI hW).categoryWithCofibrations
      (smithRecognizedModel W I hI hW).categoryWithWeakEquivalences = I.rlp.llp ⊓ W := by
  let _ : (smithGenerator W I hI hW).IsSmall.{w} := smithGenerator_isSmall W I hI hW
  exact trivialCofibrations_smithModelCategory W I (smithGenerator W I hI hW) hI
    (smithGenerator_le W I hI hW) (isDenseBetween_smithGenerator W I hI hW)

/-- The trivial fibrations of the named Smith model are `I.rlp`. -/
lemma trivialFibrations_smithRecognizedModel :
    @trivialFibrations _ _ (smithRecognizedModel W I hI hW).categoryWithFibrations
      (smithRecognizedModel W I hI hW).categoryWithWeakEquivalences = I.rlp := by
  let _ : (smithGenerator W I hI hW).IsSmall.{w} := smithGenerator_isSmall W I hI hW
  exact trivialFibrations_smithModelCategory W I (smithGenerator W I hI hW) hI
    (smithGenerator_le W I hI hW) (isDenseBetween_smithGenerator W I hI hW)

/-- The named Smith model is combinatorial with its displayed generators. -/
lemma isCombinatorialModel_smithRecognizedModel :
    @IsCombinatorialModel.{w} C _ (smithRecognizedModel W I hI hW) I
      (smithGenerator W I hI hW) inferInstance (smithGenerator_isSmall W I hI hW) := by
  let _ : ModelCategory C := smithRecognizedModel W I hI hW
  let _ : (smithGenerator W I hI hW).IsSmall.{w} := smithGenerator_isSmall W I hI hW
  refine { isLocallyPresentable := inferInstance, isCofibrantlyGenerated := ?_ }
  exact {
    hasSmallObjectArgument_I := hasSmallObjectArgument_of_isLocallyPresentable I
    hasSmallObjectArgument_J := hasSmallObjectArgument_of_isLocallyPresentable _
    cofibrations_eq := cofibrations_smithRecognizedModel W I hI hW
    trivialCofibrations_eq := trivialCofibrations_smithRecognizedModel W I hI hW }

end NamedSmithModelCategory

/-- Smith's recognition theorem. For a locally presentable category, a retract-stable class
`W` with two out of three, a small `I` with `I.rlp ≤ W`, stability of `I.rlp.llp ⊓ W` under
pushouts and transfinite composition, and the solution-set condition at `I`, this constructs
a model structure with weak equivalences `W`, cofibrations `I.rlp.llp`, and a small generating
class for the trivial cofibrations. -/
theorem exists_modelCategory_of_smith [IsLocallyPresentable.{w} C] (W I : MorphismProperty C)
    [I.IsSmall.{w}] [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts] (hI : I.rlp ≤ W)
    [(I.rlp.llp ⊓ W).IsStableUnderCobaseChange]
    [(I.rlp.llp ⊓ W).IsStableUnderTransfiniteComposition.{w}]
    (hW : SolutionSetConditionAt.{w} W I) :
    ∃ M : ModelCategory C,
      @weakEquivalences _ _ M.categoryWithWeakEquivalences = W ∧
        @cofibrations _ _ M.categoryWithCofibrations = I.rlp.llp ∧
        ∃ J : MorphismProperty C, J.IsSmall.{w} ∧ J.rlp.llp = I.rlp.llp ⊓ W := by
  obtain ⟨J, hJsmall, hJ, hd⟩ := exists_isSmall_isDenseBetween W I hI hW
  let _ : J.IsSmall.{w} := hJsmall
  let _ : HasSmallObjectArgument.{w} J := hasSmallObjectArgument_of_isLocallyPresentable J
  exact ⟨smithModelCategory W I J hI hJ hd, weakEquivalences_smithModelCategory W I J hI hJ hd,
    cofibrations_smithModelCategory W I J hI hJ hd, J, inferInstance,
    llp_rlp_eq_inf_of_isDenseBetween W I J hJ hd⟩

/-- A concrete Smith example on sets: all maps are weak equivalences, and the singleton map
from the empty type to the point generates the cofibrations. -/
example : ∃ M : ModelCategory (Type u),
    @weakEquivalences _ _ M.categoryWithWeakEquivalences = ⊤ := by
  let W : MorphismProperty (Type u) := ⊤
  let i : PEmpty.{u + 1} ⟶ PUnit.{u + 1} :=
    ConcreteCategory.ofHom (TypeCat.Fun.mk (fun (x : PEmpty.{u + 1}) ↦ PEmpty.elim x))
  let I : MorphismProperty (Type u) := ofHoms (fun _ : PUnit.{u + 1} ↦ i)
  let _ : I.IsSmall.{u} := inferInstance
  let _ : W.HasTwoOutOfThreeProperty := by dsimp only [W]; infer_instance
  let _ : W.IsStableUnderRetracts := ⟨fun _ _ ↦ trivial⟩
  let _ : (I.rlp.llp ⊓ W).IsStableUnderCobaseChange := by
    simpa only [W, inf_top_eq] using (inferInstance : I.rlp.llp.IsStableUnderCobaseChange)
  let _ : (I.rlp.llp ⊓ W).IsStableUnderTransfiniteComposition.{u} := by
    simpa only [W, inf_top_eq] using
      (inferInstance : I.rlp.llp.IsStableUnderTransfiniteComposition.{u})
  have hW : SolutionSetConditionAt.{u} W I := .of (by
    intro A B j _
    refine ⟨ofHoms (fun _ : PUnit.{u + 1} ↦ j), inferInstance, le_top, ?_⟩
    intro X Y f _ sq
    exact ⟨A, B, j, .mk PUnit.unit, 𝟙 _, sq, Category.id_comp _⟩)
  obtain ⟨M, hM, _⟩ := exists_modelCategory_of_smith W I le_top hW
  exact ⟨M, by simpa only [W] using hM⟩

end HomotopicalAlgebra
