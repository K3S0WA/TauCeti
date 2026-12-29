/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Quillen
public import TauCeti.AlgebraicTopology.ModelCategory.TwoVariable
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Left Quillen bifunctors

A left Quillen bifunctor preserves initial objects in each variable. Its pushout-product of two
cofibrations is a cofibration, which is trivial as soon as either input is trivial. Fixing a
cofibrant object in either variable therefore gives a left Quillen functor. In particular, a left
Quillen bifunctor satisfies Brown's hypothesis in each variable and has a left derived bifunctor
after localization of its target.

The initial-object fields are equivalent to preservation of colimits of the empty diagram. The
derived preservation instances put Mathlib's `Functor.PushoutObjObj.ofIsInitialLeft` and
`ofIsInitialRight` at the disposal of the fixed-variable proofs.

## References

* M. Hovey, *Model categories*, Definition 4.2.1 and Proposition 4.3.1.
-/

public section

open CategoryTheory Limits MorphismProperty CategoryTheory.Functor

namespace HomotopicalAlgebra

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {C₁ : Type u₁} [Category.{v₁} C₁] [ModelCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [ModelCategory C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [ModelCategory C₃]

/-- A bifunctor between model categories is left Quillen when it preserves initial objects in each
variable and its pushout-products satisfy the cofibration and trivial-cofibration axioms. -/
class IsLeftQuillenBifunctor (F : C₁ ⥤ C₂ ⥤ C₃) : Prop where
  isInitial_left (Y : C₂) : Nonempty (IsInitial ((F.flip.obj Y).obj (⊥_ C₁)))
  isInitial_right (X : C₁) : Nonempty (IsInitial ((F.obj X).obj (⊥_ C₂)))
  cofibration_pushoutObjObjι {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁) {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂)
    (hf₁ : cofibrations C₁ f₁) (hf₂ : cofibrations C₂ f₂)
    (sq : F.PushoutObjObj f₁ f₂) : cofibrations C₃ sq.ι
  trivialCofibration_pushoutObjObjι_of_left {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) (hf₁ : trivialCofibrations C₁ f₁)
    (hf₂ : cofibrations C₂ f₂) (sq : F.PushoutObjObj f₁ f₂) : trivialCofibrations C₃ sq.ι
  trivialCofibration_pushoutObjObjι_of_right {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) (hf₁ : cofibrations C₁ f₁)
    (hf₂ : trivialCofibrations C₂ f₂) (sq : F.PushoutObjObj f₁ f₂) : trivialCofibrations C₃ sq.ι

namespace IsLeftQuillenBifunctor

variable (F : C₁ ⥤ C₂ ⥤ C₃) [IsLeftQuillenBifunctor F]

/-- The flipped bifunctor is left Quillen. This is a theorem rather than a global instance so
that instance search does not repeatedly flip the bifunctor. -/
theorem flip : IsLeftQuillenBifunctor F.flip where
  isInitial_left X := IsLeftQuillenBifunctor.isInitial_right (F := F) X
  isInitial_right Y := IsLeftQuillenBifunctor.isInitial_left (F := F) Y
  cofibration_pushoutObjObjι {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) {X₁ Y₁ : C₁}
      (f₁ : X₁ ⟶ Y₁) (hf₂ : cofibrations C₂ f₂) (hf₁ : cofibrations C₁ f₁)
      (sq : F.flip.PushoutObjObj f₂ f₁) :=
    IsLeftQuillenBifunctor.cofibration_pushoutObjObjι (F := F) f₁ f₂ hf₁ hf₂ sq.flip
  trivialCofibration_pushoutObjObjι_of_left {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂)
      {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁) (hf₂ : trivialCofibrations C₂ f₂)
      (hf₁ : cofibrations C₁ f₁) (sq : F.flip.PushoutObjObj f₂ f₁) :=
    IsLeftQuillenBifunctor.trivialCofibration_pushoutObjObjι_of_right (F := F)
      f₁ f₂ hf₁ hf₂ sq.flip
  trivialCofibration_pushoutObjObjι_of_right {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂)
      {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁) (hf₂ : cofibrations C₂ f₂)
      (hf₁ : trivialCofibrations C₁ f₁) (sq : F.flip.PushoutObjObj f₂ f₁) :=
    IsLeftQuillenBifunctor.trivialCofibration_pushoutObjObjι_of_left (F := F)
      f₁ f₂ hf₁ hf₂ sq.flip

/-- Preservation of the initial object in the first variable, in the form used by corner maps. -/
instance preservesInitial_left (Y : C₂) :
    PreservesColimit (Functor.empty.{0} C₁) (F.flip.obj Y) :=
  preservesInitial_of_iso _
    (IsInitial.uniqueUpToIso (IsLeftQuillenBifunctor.isInitial_left (F := F) Y).some
      initialIsInitial)

/-- Preservation of the initial object in the second variable, in the form used by corner maps. -/
instance preservesInitial_right (X : C₁) :
    PreservesColimit (Functor.empty.{0} C₂) (F.obj X) :=
  preservesInitial_of_iso _
    (IsInitial.uniqueUpToIso (IsLeftQuillenBifunctor.isInitial_right (F := F) X).some
      initialIsInitial)

/-- Empty colimits are preserved after fixing the second variable. -/
instance preservesColimitsOfShape_left (Y : C₂) :
    PreservesColimitsOfShape (Discrete PEmpty.{1}) (F.flip.obj Y) :=
  preservesColimitsOfShape_pempty_of_preservesInitial _

/-- Empty colimits are preserved after fixing the first variable. -/
instance preservesColimitsOfShape_right (X : C₁) :
    PreservesColimitsOfShape (Discrete PEmpty.{1}) (F.obj X) :=
  preservesColimitsOfShape_pempty_of_preservesInitial _

/-- Fixing a cofibrant object in the first variable gives a left Quillen functor. -/
instance isLeftQuillen_obj (X : C₁) [IsCofibrant X] : IsLeftQuillen (F.obj X) := by
  constructor
  · intro K L j hj
    have h := IsLeftQuillenBifunctor.cofibration_pushoutObjObjι (F := F) (initial.to X) j
      (mem_cofibrations _) hj
      (Functor.PushoutObjObj.ofIsInitialLeft F (initial.to X) j initialIsInitial)
    -- `ofIsInitialLeft` has source `F(X, K)` and corner map `F(X, j)` by construction.
    change cofibrations C₃ ((F.obj X).map j) at h
    exact h
  · intro K L j hj
    have h := IsLeftQuillenBifunctor.trivialCofibration_pushoutObjObjι_of_right (F := F)
      (initial.to X) j (mem_cofibrations _) hj
      (Functor.PushoutObjObj.ofIsInitialLeft F (initial.to X) j initialIsInitial)
    -- The same definitional computation identifies the trivial-cofibration corner map.
    change trivialCofibrations C₃ ((F.obj X).map j) at h
    exact h

/-- Fixing a cofibrant object in the second variable gives a left Quillen functor. -/
instance isLeftQuillen_flip_obj (Y : C₂) [IsCofibrant Y] : IsLeftQuillen (F.flip.obj Y) := by
  constructor
  · intro K L i hi
    have h := IsLeftQuillenBifunctor.cofibration_pushoutObjObjι (F := F) i (initial.to Y) hi
      (mem_cofibrations _)
      (Functor.PushoutObjObj.ofIsInitialRight F i (initial.to Y) initialIsInitial)
    -- `ofIsInitialRight` has source `F(K, Y)` and corner map `F(i, Y)` by construction.
    change cofibrations C₃ ((F.flip.obj Y).map i) at h
    exact h
  · intro K L i hi
    have h := IsLeftQuillenBifunctor.trivialCofibration_pushoutObjObjι_of_left (F := F)
      i (initial.to Y) hi (mem_cofibrations _)
      (Functor.PushoutObjObj.ofIsInitialRight F i (initial.to Y) initialIsInitial)
    -- The same definitional computation identifies the trivial-cofibration corner map.
    change trivialCofibrations C₃ ((F.flip.obj Y).map i) at h
    exact h

/-- A left Quillen bifunctor satisfies the exact two Brown hypotheses of the cofibrant
TwoVariable derivability theorem. -/
theorem brown_hypotheses :
    (∀ (X : C₁), IsCofibrant X → ∀ ⦃K L : C₂⦄ (j : K ⟶ L),
      IsCofibrant K → IsCofibrant L → Cofibration j → WeakEquivalence j →
        weakEquivalences C₃ ((F.obj X).map j)) ∧
    (∀ (Y : C₂), IsCofibrant Y → ∀ ⦃K L : C₁⦄ (i : K ⟶ L),
      IsCofibrant K → IsCofibrant L → Cofibration i → WeakEquivalence i →
        weakEquivalences C₃ ((F.flip.obj Y).map i)) := by
  constructor
  · intro X hX K L j _ _ hj hw
    let _ : IsCofibrant X := hX
    exact (IsLeftQuillen.trivialCofibrations_le (F := F.obj X) j
      ((mem_trivialCofibrations_iff j).2 ⟨hj, hw⟩)).2
  · intro Y hY K L i _ _ hi hw
    let _ : IsCofibrant Y := hY
    exact (IsLeftQuillen.trivialCofibrations_le (F := F.flip.obj Y) i
      ((mem_trivialCofibrations_iff i).2 ⟨hi, hw⟩)).2

section

variable {F} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}

/-- A parametrized right adjoint of a left Quillen bifunctor sends a cofibration and a fibration
to a fibration on the pullback-hom corner. -/
lemma fibrations_pullbackObjObjπ (adj₂ : F ⊣₂ G)
    {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁) {X₃ Y₃ : C₃} (f₃ : X₃ ⟶ Y₃)
    (hf₁ : cofibrations C₁ f₁) (hf₃ : fibrations C₃ f₃)
    (sq : G.PullbackObjObj f₁ f₃) : fibrations C₂ sq.π := by
  rw [← trivialCofibrations_rlp C₂]
  intro A B i hi
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout F f₁ i
  have h := IsLeftQuillenBifunctor.trivialCofibration_pushoutObjObjι_of_right
    f₁ i hf₁ hi sq₁₂
  rw [← fibrations_llp C₃] at h
  exact (adj₂.hasLiftingProperty_iff sq₁₂ sq).1 (h f₃ hf₃)

/-- A parametrized right adjoint of a left Quillen bifunctor sends a cofibration and a trivial
fibration to a trivial fibration on the pullback-hom corner. -/
lemma trivialFibrations_pullbackObjObjπ_of_trivialFibrations (adj₂ : F ⊣₂ G)
    {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁) {X₃ Y₃ : C₃} (f₃ : X₃ ⟶ Y₃)
    (hf₁ : cofibrations C₁ f₁) (hf₃ : trivialFibrations C₃ f₃)
    (sq : G.PullbackObjObj f₁ f₃) : trivialFibrations C₂ sq.π := by
  rw [← cofibrations_rlp C₂]
  intro A B i hi
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout F f₁ i
  have h := IsLeftQuillenBifunctor.cofibration_pushoutObjObjι f₁ i hf₁ hi sq₁₂
  rw [← trivialFibrations_llp C₃] at h
  exact (adj₂.hasLiftingProperty_iff sq₁₂ sq).1 (h f₃ hf₃)

/-- A parametrized right adjoint of a left Quillen bifunctor sends a trivial cofibration and a
fibration to a trivial fibration on the pullback-hom corner. -/
lemma trivialFibrations_pullbackObjObjπ_of_trivialCofibrations (adj₂ : F ⊣₂ G)
    {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁) {X₃ Y₃ : C₃} (f₃ : X₃ ⟶ Y₃)
    (hf₁ : trivialCofibrations C₁ f₁) (hf₃ : fibrations C₃ f₃)
    (sq : G.PullbackObjObj f₁ f₃) : trivialFibrations C₂ sq.π := by
  rw [← cofibrations_rlp C₂]
  intro A B i hi
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout F f₁ i
  have h := IsLeftQuillenBifunctor.trivialCofibration_pushoutObjObjι_of_left
    f₁ i hf₁ hi sq₁₂
  rw [← fibrations_llp C₃] at h
  exact (adj₂.hasLiftingProperty_iff sq₁₂ sq).1 (h f₃ hf₃)

end

noncomputable section

/-- The canonical total left derived bifunctor of a left Quillen bifunctor. -/
noncomputable def totalLeftDerived₂ {H : Type u₄} [Category.{v₄} H]
    (L : C₃ ⥤ H) [L.IsLocalization (weakEquivalences C₃)]
    {D₁ : Type u₅} [Category.{v₅} D₁] (L₁ : C₁ ⥤ D₁)
    [L₁.IsLocalization (weakEquivalences C₁)]
    {D₂ : Type u₆} [Category.{v₆} D₂] (L₂ : C₂ ⥤ D₂)
    [L₂.IsLocalization (weakEquivalences C₂)] : D₁ ⥤ D₂ ⥤ H :=
  let _ := hasLeftDerivedFunctor₂_of_cofibrant F (weakEquivalences C₃) L
    (brown_hypotheses F).1 (brown_hypotheses F).2
  Functor.leftDerived₂ (F ⋙ (Functor.whiskeringRight C₂ C₃ H).obj L)
    L₁ L₂ (weakEquivalences C₁) (weakEquivalences C₂)

/-- The canonical counit of `totalLeftDerived₂`. -/
noncomputable def totalLeftDerivedCounit₂ {H : Type u₄} [Category.{v₄} H]
    (L : C₃ ⥤ H) [L.IsLocalization (weakEquivalences C₃)]
    {D₁ : Type u₅} [Category.{v₅} D₁] (L₁ : C₁ ⥤ D₁)
    [L₁.IsLocalization (weakEquivalences C₁)]
    {D₂ : Type u₆} [Category.{v₆} D₂] (L₂ : C₂ ⥤ D₂)
    [L₂.IsLocalization (weakEquivalences C₂)] :
    (((Functor.whiskeringLeft₂ H).obj L₁).obj L₂).obj (totalLeftDerived₂ F L L₁ L₂) ⟶
      F ⋙ (Functor.whiskeringRight C₂ C₃ H).obj L :=
  let _ := hasLeftDerivedFunctor₂_of_cofibrant F (weakEquivalences C₃) L
    (brown_hypotheses F).1 (brown_hypotheses F).2
  Functor.leftDerivedCounit₂ (F ⋙ (Functor.whiskeringRight C₂ C₃ H).obj L)
    L₁ L₂ (weakEquivalences C₁) (weakEquivalences C₂)

/-- The canonical total left derived pair is a left derived bifunctor. -/
theorem isLeftDerivedFunctor₂_totalLeftDerived₂ {H : Type u₄} [Category.{v₄} H]
    (L : C₃ ⥤ H) [L.IsLocalization (weakEquivalences C₃)]
    {D₁ : Type u₅} [Category.{v₅} D₁] (L₁ : C₁ ⥤ D₁)
    [L₁.IsLocalization (weakEquivalences C₁)]
    {D₂ : Type u₆} [Category.{v₆} D₂] (L₂ : C₂ ⥤ D₂)
    [L₂.IsLocalization (weakEquivalences C₂)] :
    (totalLeftDerived₂ F L L₁ L₂).IsLeftDerivedFunctor₂
      (totalLeftDerivedCounit₂ F L L₁ L₂) (weakEquivalences C₁) (weakEquivalences C₂) := by
  let _ := hasLeftDerivedFunctor₂_of_cofibrant F (weakEquivalences C₃) L
    (brown_hypotheses F).1 (brown_hypotheses F).2
  -- Expose the canonical Mathlib pair after installing its Quillen existence witness.
  dsimp only [totalLeftDerived₂, totalLeftDerivedCounit₂]
  infer_instance

end

/-- After localization at the target weak equivalences, a left Quillen bifunctor has a left
derived bifunctor with respect to the source weak equivalences. -/
theorem hasLeftDerivedFunctor₂ {H : Type u₄} [Category.{v₄} H]
    (L : C₃ ⥤ H) [L.IsLocalization (weakEquivalences C₃)] :
    (F ⋙ (Functor.whiskeringRight C₂ C₃ H).obj L).HasLeftDerivedFunctor₂
      (weakEquivalences C₁) (weakEquivalences C₂) :=
  hasLeftDerivedFunctor₂_of_cofibrant F (weakEquivalences C₃) L
    (brown_hypotheses F).1 (brown_hypotheses F).2

end IsLeftQuillenBifunctor

end HomotopicalAlgebra
