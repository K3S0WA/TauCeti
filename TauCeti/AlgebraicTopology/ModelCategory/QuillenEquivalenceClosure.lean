/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.QuillenEquivalence
public import TauCeti.AlgebraicTopology.ModelCategory.DerivedComposition

/-!
# Closure properties of Quillen equivalences

The canonical total left derived functor of a composite of two Quillen adjunctions is naturally
isomorphic to the composite of their canonical total left derived functors. Derived-functor
uniqueness supplies a counit-compatible comparison. Two out of three for equivalences of
categories then gives composition and both cancellation statements for Quillen equivalences.

The identity adjunction between two model structures with the same weak equivalences is also a
Quillen equivalence whenever it is Quillen. The proof uses the direct adjunct criterion: the
identity adjunction sends every morphism to itself.

## References

* M. Hovey, *Model categories*, Corollary 1.3.15.
-/

public section

open CategoryTheory MorphismProperty

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

universe v v₁ v₂ v₃ v₄ v₅ w₁ w₂ w₃ u u₁ u₂ u₃ u₄ u₅ z₁ z₂ z₃

variable {C₁ : Type u₁} [Category.{v₁} C₁] [ModelCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [ModelCategory C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [ModelCategory C₃]
  {H₁ : Type z₁} [Category.{w₁} H₁]
  {H₂ : Type z₂} [Category.{w₂} H₂]
  {H₃ : Type z₃} [Category.{w₃} H₃]

noncomputable section

/-- A left Quillen left adjoint preserves cofibrant objects. This supplies the object-preservation
input needed by the derived-composition theorem. -/
private lemma isCofibrant_obj_aux {A : Type u₄} [Category.{v₄} A] [ModelCategory A]
    {B : Type u₅} [Category.{v₅} B] [ModelCategory B]
    {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G) [IsLeftQuillen F]
    (X : A) (hX : IsCofibrant X) : IsCofibrant (F.obj X) := by
  let _ : Limits.PreservesColimitsOfSize F := adj.leftAdjoint_preservesColimits
  rw [isCofibrant_iff_of_isInitial (F.map (Limits.initial.to X))
    (Limits.isColimitOfHasInitialOfPreservesColimit F)]
  let _ : Cofibration (Limits.initial.to X) := hX
  exact IsLeftQuillen.map_cofibration F (Limits.initial.to X)

variable {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} {H : C₂ ⥤ C₃} {I : C₃ ⥤ C₂}

/-- The counit-compatible natural isomorphism from the canonical total left derived functor of
`F ⋙ H` to the composite of the canonical total left derived functors of `F` and `H`. -/
noncomputable def totalLeftDerivedCompIso (adj₁ : F ⊣ G) (adj₂ : H ⊣ I)
    [IsLeftQuillen F] [IsLeftQuillen H]
    (L₁ : C₁ ⥤ H₁) [L₁.IsLocalization (weakEquivalences C₁)]
    (L₂ : C₂ ⥤ H₂) [L₂.IsLocalization (weakEquivalences C₂)]
    (L₃ : C₃ ⥤ H₃) [L₃.IsLocalization (weakEquivalences C₃)] :
    Quillen.totalLeftDerived L₁ L₃ (F ⋙ H) ≅
      Quillen.totalLeftDerived L₁ L₂ F ⋙ Quillen.totalLeftDerived L₂ L₃ H := by
  let _ : (Quillen.totalLeftDerived L₁ L₂ F).IsLeftDerivedFunctor
      (Quillen.totalLeftDerivedCounit L₁ L₂ F) (weakEquivalences C₁) :=
    Quillen.isLeftDerivedFunctor_totalLeftDerived L₁ L₂ F
  let _ : (Quillen.totalLeftDerived L₂ L₃ H).IsLeftDerivedFunctor
      (Quillen.totalLeftDerivedCounit L₂ L₃ H) (weakEquivalences C₂) :=
    Quillen.isLeftDerivedFunctor_totalLeftDerived L₂ L₃ H
  let hcomp := isLeftDerivedFunctor_comp_of_preserves F H
    (fun X hX ↦ isCofibrant_obj_aux adj₁ X hX)
    (fun {_ _} f _ _ hf hwe ↦
      (IsLeftQuillen.map_trivialCofibration F f
        ((mem_trivialCofibrations_iff f).2 ⟨hf, hwe⟩)).2)
    (fun X hX ↦ isCofibrant_obj_aux adj₂ X hX)
    (fun {_ _} f _ _ hf hwe ↦
      (IsLeftQuillen.map_trivialCofibration H f
        ((mem_trivialCofibrations_iff f).2 ⟨hf, hwe⟩)).2) L₁ L₂ L₃
    (Quillen.totalLeftDerived L₁ L₂ F) (Quillen.totalLeftDerived L₂ L₃ H)
    (Quillen.totalLeftDerivedCounit L₁ L₂ F)
    (Quillen.totalLeftDerivedCounit L₂ L₃ H)
  let _ : (Quillen.totalLeftDerived L₁ L₂ F ⋙
      Quillen.totalLeftDerived L₂ L₃ H).IsLeftDerivedFunctor
      (leftDerivedCompCounit L₁ F H L₂ L₃ _ _
        (Quillen.totalLeftDerivedCounit L₁ L₂ F)
        (Quillen.totalLeftDerivedCounit L₂ L₃ H)) (weakEquivalences C₁) := hcomp
  let _ : (Quillen.totalLeftDerived L₁ L₃ (F ⋙ H)).IsLeftDerivedFunctor
      (Quillen.totalLeftDerivedCounit L₁ L₃ (F ⋙ H)) (weakEquivalences C₁) :=
    Quillen.isLeftDerivedFunctor_totalLeftDerived L₁ L₃ (F ⋙ H)
  exact Functor.leftDerivedUnique _ _
    (Quillen.totalLeftDerivedCounit L₁ L₃ (F ⋙ H))
    (leftDerivedCompCounit L₁ F H L₂ L₃ _ _
      (Quillen.totalLeftDerivedCounit L₁ L₂ F)
      (Quillen.totalLeftDerivedCounit L₂ L₃ H)) (weakEquivalences C₁)

/-- The comparison `totalLeftDerivedCompIso` is compatible with the two derived counits. -/
theorem totalLeftDerivedCompIso_hom_fac (adj₁ : F ⊣ G) (adj₂ : H ⊣ I)
    [IsLeftQuillen F] [IsLeftQuillen H]
    (L₁ : C₁ ⥤ H₁) [L₁.IsLocalization (weakEquivalences C₁)]
    (L₂ : C₂ ⥤ H₂) [L₂.IsLocalization (weakEquivalences C₂)]
    (L₃ : C₃ ⥤ H₃) [L₃.IsLocalization (weakEquivalences C₃)] :
    Functor.whiskerLeft L₁ (totalLeftDerivedCompIso adj₁ adj₂ L₁ L₂ L₃).hom ≫
      leftDerivedCompCounit L₁ F H L₂ L₃ _ _
        (Quillen.totalLeftDerivedCounit L₁ L₂ F)
        (Quillen.totalLeftDerivedCounit L₂ L₃ H) =
      Quillen.totalLeftDerivedCounit L₁ L₃ (F ⋙ H) := by
  let _ : (Quillen.totalLeftDerived L₁ L₂ F).IsLeftDerivedFunctor
      (Quillen.totalLeftDerivedCounit L₁ L₂ F) (weakEquivalences C₁) :=
    Quillen.isLeftDerivedFunctor_totalLeftDerived L₁ L₂ F
  let _ : (Quillen.totalLeftDerived L₂ L₃ H).IsLeftDerivedFunctor
      (Quillen.totalLeftDerivedCounit L₂ L₃ H) (weakEquivalences C₂) :=
    Quillen.isLeftDerivedFunctor_totalLeftDerived L₂ L₃ H
  let hcomp := isLeftDerivedFunctor_comp_of_preserves F H
    (fun X hX ↦ isCofibrant_obj_aux adj₁ X hX)
    (fun {_ _} f _ _ hf hwe ↦
      (IsLeftQuillen.map_trivialCofibration F f
        ((mem_trivialCofibrations_iff f).2 ⟨hf, hwe⟩)).2)
    (fun X hX ↦ isCofibrant_obj_aux adj₂ X hX)
    (fun {_ _} f _ _ hf hwe ↦
      (IsLeftQuillen.map_trivialCofibration H f
        ((mem_trivialCofibrations_iff f).2 ⟨hf, hwe⟩)).2) L₁ L₂ L₃
    (Quillen.totalLeftDerived L₁ L₂ F) (Quillen.totalLeftDerived L₂ L₃ H)
    (Quillen.totalLeftDerivedCounit L₁ L₂ F)
    (Quillen.totalLeftDerivedCounit L₂ L₃ H)
  let _ : (Quillen.totalLeftDerived L₁ L₂ F ⋙
      Quillen.totalLeftDerived L₂ L₃ H).IsLeftDerivedFunctor
      (leftDerivedCompCounit L₁ F H L₂ L₃ _ _
        (Quillen.totalLeftDerivedCounit L₁ L₂ F)
        (Quillen.totalLeftDerivedCounit L₂ L₃ H)) (weakEquivalences C₁) := hcomp
  let _ : (Quillen.totalLeftDerived L₁ L₃ (F ⋙ H)).IsLeftDerivedFunctor
      (Quillen.totalLeftDerivedCounit L₁ L₃ (F ⋙ H)) (weakEquivalences C₁) :=
    Quillen.isLeftDerivedFunctor_totalLeftDerived L₁ L₃ (F ⋙ H)
  simpa only [totalLeftDerivedCompIso, Functor.leftDerivedUnique,
    Functor.leftDerivedNatIso, Iso.refl_hom, Category.comp_id] using
    (Functor.leftDerivedNatTrans_fac (Quillen.totalLeftDerived L₁ L₃ (F ⋙ H))
      (Quillen.totalLeftDerived L₁ L₂ F ⋙ Quillen.totalLeftDerived L₂ L₃ H)
      (Quillen.totalLeftDerivedCounit L₁ L₃ (F ⋙ H))
      (leftDerivedCompCounit L₁ F H L₂ L₃ _ _
        (Quillen.totalLeftDerivedCounit L₁ L₂ F)
        (Quillen.totalLeftDerivedCounit L₂ L₃ H)) (weakEquivalences C₁)
      (Iso.refl ((F ⋙ H) ⋙ L₃)).hom)

/-- Quillen equivalences are closed under composition of Quillen adjunctions. -/
theorem isQuillenEquivalence_comp (adj₁ : F ⊣ G) (adj₂ : H ⊣ I)
    [IsLeftQuillen F] [IsLeftQuillen H]
    (h₁ : adj₁.IsQuillenEquivalence) (h₂ : adj₂.IsQuillenEquivalence) :
    (adj₁.comp adj₂).IsQuillenEquivalence := by
  let W₁ := weakEquivalences C₁
  let W₂ := weakEquivalences C₂
  let W₃ := weakEquivalences C₃
  apply ((adj₁.comp adj₂).isQuillenEquivalence_iff_totalLeftDerived_isEquivalence
    W₁.Q W₃.Q).2
  let _ : (Quillen.totalLeftDerived W₁.Q W₂.Q F).IsEquivalence :=
    (adj₁.isQuillenEquivalence_iff_totalLeftDerived_isEquivalence W₁.Q W₂.Q).1 h₁
  let _ : (Quillen.totalLeftDerived W₂.Q W₃.Q H).IsEquivalence :=
    (adj₂.isQuillenEquivalence_iff_totalLeftDerived_isEquivalence W₂.Q W₃.Q).1 h₂
  exact Functor.isEquivalence_of_iso
    (totalLeftDerivedCompIso adj₁ adj₂ W₁.Q W₂.Q W₃.Q).symm

/-- If the left factor and the composite are Quillen equivalences, so is the right factor. -/
theorem isQuillenEquivalence_of_comp_left (adj₁ : F ⊣ G) (adj₂ : H ⊣ I)
    [IsLeftQuillen F] [IsLeftQuillen H]
    (h₁ : adj₁.IsQuillenEquivalence) (hcomp : (adj₁.comp adj₂).IsQuillenEquivalence) :
    adj₂.IsQuillenEquivalence := by
  let W₁ := weakEquivalences C₁
  let W₂ := weakEquivalences C₂
  let W₃ := weakEquivalences C₃
  let _ : (Quillen.totalLeftDerived W₁.Q W₂.Q F).IsEquivalence :=
    (adj₁.isQuillenEquivalence_iff_totalLeftDerived_isEquivalence W₁.Q W₂.Q).1 h₁
  let _ : (Quillen.totalLeftDerived W₁.Q W₃.Q (F ⋙ H)).IsEquivalence :=
    ((adj₁.comp adj₂).isQuillenEquivalence_iff_totalLeftDerived_isEquivalence
      W₁.Q W₃.Q).1 hcomp
  let _ : (Quillen.totalLeftDerived W₁.Q W₂.Q F ⋙
      Quillen.totalLeftDerived W₂.Q W₃.Q H).IsEquivalence :=
    Functor.isEquivalence_of_iso (totalLeftDerivedCompIso adj₁ adj₂ W₁.Q W₂.Q W₃.Q)
  apply (adj₂.isQuillenEquivalence_iff_totalLeftDerived_isEquivalence W₂.Q W₃.Q).2
  exact Functor.isEquivalence_of_comp_left (Quillen.totalLeftDerived W₁.Q W₂.Q F)
    (Quillen.totalLeftDerived W₂.Q W₃.Q H)

/-- If the right factor and the composite are Quillen equivalences, so is the left factor. -/
theorem isQuillenEquivalence_of_comp_right (adj₁ : F ⊣ G) (adj₂ : H ⊣ I)
    [IsLeftQuillen F] [IsLeftQuillen H]
    (h₂ : adj₂.IsQuillenEquivalence) (hcomp : (adj₁.comp adj₂).IsQuillenEquivalence) :
    adj₁.IsQuillenEquivalence := by
  let W₁ := weakEquivalences C₁
  let W₂ := weakEquivalences C₂
  let W₃ := weakEquivalences C₃
  let _ : (Quillen.totalLeftDerived W₂.Q W₃.Q H).IsEquivalence :=
    (adj₂.isQuillenEquivalence_iff_totalLeftDerived_isEquivalence W₂.Q W₃.Q).1 h₂
  let _ : (Quillen.totalLeftDerived W₁.Q W₃.Q (F ⋙ H)).IsEquivalence :=
    ((adj₁.comp adj₂).isQuillenEquivalence_iff_totalLeftDerived_isEquivalence
      W₁.Q W₃.Q).1 hcomp
  let _ : (Quillen.totalLeftDerived W₁.Q W₂.Q F ⋙
      Quillen.totalLeftDerived W₂.Q W₃.Q H).IsEquivalence :=
    Functor.isEquivalence_of_iso (totalLeftDerivedCompIso adj₁ adj₂ W₁.Q W₂.Q W₃.Q)
  apply (adj₁.isQuillenEquivalence_iff_totalLeftDerived_isEquivalence W₁.Q W₂.Q).2
  exact Functor.isEquivalence_of_comp_right (Quillen.totalLeftDerived W₁.Q W₂.Q F)
    (Quillen.totalLeftDerived W₂.Q W₃.Q H)

/-- The identity adjunction from `MC` to `MC'`, when it is Quillen, is a Quillen equivalence if
the two explicit model structures have exactly the same weak-equivalence property. -/
theorem isQuillenEquivalence_id_of_weakEquivalences_eq
    {C : Type u} [Category.{v} C] (MC MC' : ModelCategory C)
    (hW : (letI := MC; weakEquivalences C) = (letI := MC'; weakEquivalences C))
    (hQ : @Adjunction.IsQuillen C _ MC C _ MC' (𝟭 C) (𝟭 C) Adjunction.id) :
    @Adjunction.IsQuillenEquivalence C _ MC C _ MC' (𝟭 C) (𝟭 C)
      Adjunction.id hQ.isLeftQuillen := by
  apply (@Adjunction.isQuillenEquivalence_iff_weakEquivalence_homEquiv
    C _ MC C _ MC' (𝟭 C) (𝟭 C) Adjunction.id hQ.isLeftQuillen).2
  intro X Y _hX _hY f
  have hf : (Adjunction.id.homEquiv X Y) f = f := by
    rw [Adjunction.homEquiv_apply]
    simp
  rw [hf]
  rw [weakEquivalence_iff, weakEquivalence_iff]
  -- The two sides now use the target and source weak-equivalence properties, respectively.
  change (letI := MC'; weakEquivalences C) f ↔ (letI := MC; weakEquivalences C) f
  rw [hW]

end

end CategoryTheory.Adjunction
