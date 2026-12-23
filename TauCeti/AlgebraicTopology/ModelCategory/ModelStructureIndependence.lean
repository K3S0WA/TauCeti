/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Brown

import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant

/-!
# Independence of the model structure

Left derived functors depend only on the weak equivalences, not on the choice of model structure
with those weak equivalences. After transporting along equality of the weak-equivalence
properties, two left derived pairs have a named natural isomorphism compatible with their
counits, and this isomorphism is unique. If Brown's restricted preservation hypothesis holds for
both model structures, both counits are isomorphisms at every object cofibrant for either one.

## References

* TauCetiRoadmap, `ModelCategoryTheory/ModelCategories`, §1.2.1.
-/

public section

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra

universe v vE vHC vHE u uE uHC uHE

variable {C : Type u} [Category.{v} C]
  {E : Type uE} [Category.{vE} E]
  {HC : Type uHC} [Category.{vHC} HC]
  {HE : Type uHE} [Category.{vHE} HE]

/-- Equality of weak-equivalence properties transports a left derived pair. The localization
instance for the target property is transported along the same equality. -/
lemma isLeftDerivedFunctor_of_weakEquivalences_eq
    {W W' : MorphismProperty C} (hW : W = W')
    (LC : C ⥤ HC) [hLC : LC.IsLocalization W]
    {G : C ⥤ HE} (LF : HC ⥤ HE) (α : LC ⋙ LF ⟶ G)
    (hLF : LF.IsLeftDerivedFunctor α W) :
    letI : LC.IsLocalization W' := hW ▸ hLC
    LF.IsLeftDerivedFunctor α W' := by
  subst W'
  exact hLF

/-- A left derived pair computed with `MC` is a left derived pair for `MC'` whenever the two
model structures have exactly the same weak-equivalence property. No Brown hypothesis is needed:
`IsLeftDerivedFunctor` mentions only the weak equivalences. -/
theorem isLeftDerivedFunctor_of_modelStructure_weakEquivalences_eq
    (MC MC' : ModelCategory C)
    (hW : (letI := MC; weakEquivalences C) = (letI := MC'; weakEquivalences C))
    (LC : C ⥤ HC) [hLC : LC.IsLocalization (letI := MC; weakEquivalences C)]
    (F : C ⥤ E) (L_E : E ⥤ HE)
    (LF : HC ⥤ HE) (α : LC ⋙ LF ⟶ F ⋙ L_E)
    (hLF : letI := MC; LF.IsLeftDerivedFunctor α (weakEquivalences C)) :
    letI : LC.IsLocalization (letI := MC'; weakEquivalences C) := hW ▸ hLC
    letI := MC'
    LF.IsLeftDerivedFunctor α (weakEquivalences C) :=
  isLeftDerivedFunctor_of_weakEquivalences_eq hW LC LF α hLF

section Comparison

variable (MC MC' : ModelCategory C)
  (hW : (letI := MC; weakEquivalences C) = (letI := MC'; weakEquivalences C))
  (LC : C ⥤ HC) [hLC : LC.IsLocalization (letI := MC; weakEquivalences C)]
  (F : C ⥤ E) (L_E : E ⥤ HE) (LF LF' : HC ⥤ HE)
  (α : LC ⋙ LF ⟶ F ⋙ L_E) (α' : LC ⋙ LF' ⟶ F ⋙ L_E)
  (hLF : letI := MC; LF.IsLeftDerivedFunctor α (weakEquivalences C))
  (hLF' : letI : LC.IsLocalization (letI := MC'; weakEquivalences C) := hW ▸ hLC
    letI := MC'
    LF'.IsLeftDerivedFunctor α' (weakEquivalences C))

/-- The canonical counit-compatible natural isomorphism between left derived functors computed
with two model structures having the same weak equivalences. -/
noncomputable def modelStructureLeftDerivedUnique : LF ≅ LF' := by
  let _ : LC.IsLocalization (letI := MC'; weakEquivalences C) := hW ▸ hLC
  have hLF'_MC : letI := MC; LF'.IsLeftDerivedFunctor α' (weakEquivalences C) :=
    isLeftDerivedFunctor_of_weakEquivalences_eq hW.symm LC LF' α' hLF'
  let _ : ModelCategory C := MC
  let _ : LF.IsLeftDerivedFunctor α (weakEquivalences C) := hLF
  let _ : LF'.IsLeftDerivedFunctor α' (weakEquivalences C) := hLF'_MC
  exact Functor.leftDerivedUnique (LF := LF) (LF' := LF') α α' (weakEquivalences C)

/-- The named comparison of left derived functors is compatible with their counits. -/
lemma modelStructureLeftDerivedUnique_hom_fac :
    Functor.whiskerLeft LC (modelStructureLeftDerivedUnique (MC := MC) (MC' := MC')
      (hW := hW) (LC := LC) (LF := LF) (LF' := LF') (α := α) (α' := α')
      (hLF := hLF) (hLF' := hLF')).hom ≫ α' = α := by
  let _ : LC.IsLocalization (letI := MC'; weakEquivalences C) := hW ▸ hLC
  have hLF'_MC : letI := MC; LF'.IsLeftDerivedFunctor α' (weakEquivalences C) :=
    isLeftDerivedFunctor_of_weakEquivalences_eq hW.symm LC LF' α' hLF'
  let _ : ModelCategory C := MC
  let _ : LF.IsLeftDerivedFunctor α (weakEquivalences C) := hLF
  let _ : LF'.IsLeftDerivedFunctor α' (weakEquivalences C) := hLF'_MC
  simp [modelStructureLeftDerivedUnique]

/-- A counit-compatible natural isomorphism is the named comparison
`modelStructureLeftDerivedUnique`. -/
lemma modelStructureLeftDerivedUnique_unique (e : LF ≅ LF')
    (he : Functor.whiskerLeft LC e.hom ≫ α' = α) :
    e = modelStructureLeftDerivedUnique (MC := MC) (MC' := MC') (hW := hW)
      (LC := LC) (LF := LF) (LF' := LF') (α := α) (α' := α') (hLF := hLF) (hLF' := hLF') := by
  let _ : LC.IsLocalization (letI := MC'; weakEquivalences C) := hW ▸ hLC
  have hLF'_MC : letI := MC; LF'.IsLeftDerivedFunctor α' (weakEquivalences C) :=
    isLeftDerivedFunctor_of_weakEquivalences_eq hW.symm LC LF' α' hLF'
  let _ : ModelCategory C := MC
  let _ : LF.IsLeftDerivedFunctor α (weakEquivalences C) := hLF
  let _ : LF'.IsLeftDerivedFunctor α' (weakEquivalences C) := hLF'_MC
  apply Iso.ext
  apply Functor.leftDerived_ext LF' α' (weakEquivalences C) LF
  rw [he, modelStructureLeftDerivedUnique_hom_fac]

include hW hLF hLF' in
/-- There is a unique natural isomorphism between the two left derived functors compatible
with their counits. -/
theorem existsUnique_modelStructureLeftDerived :
    ∃! e : LF ≅ LF', Functor.whiskerLeft LC e.hom ≫ α' = α := by
  refine ⟨modelStructureLeftDerivedUnique (MC := MC) (MC' := MC') (hW := hW)
    (LC := LC) (LF := LF) (LF' := LF') (α := α) (α' := α') (hLF := hLF) (hLF' := hLF'),
    modelStructureLeftDerivedUnique_hom_fac (MC := MC) (MC' := MC') (hW := hW)
      (LC := LC) (LF := LF) (LF' := LF') (α := α) (α' := α') (hLF := hLF) (hLF' := hLF'),
    ?_⟩
  intro e he
  exact modelStructureLeftDerivedUnique_unique MC MC' hW LC F L_E LF LF' α α' hLF hLF' e he

end Comparison

/-- Brown's hypothesis and the cofibrant derivability structure make a derived counit
invertible at a cofibrant object. -/
private lemma isIso_app_of_isCofibrant_aux
    (MC : ModelCategory C) (W_E : MorphismProperty E)
    [W_E.HasTwoOutOfThreeProperty] [W_E.ContainsIdentities]
    (L_E : E ⥤ HE) [L_E.IsLocalization W_E] (F : C ⥤ E)
    (hF : letI := MC; ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → W_E (F.map f))
    (LC : C ⥤ HC) [LC.IsLocalization (letI := MC; weakEquivalences C)]
    (LF : HC ⥤ HE) (α : LC ⋙ LF ⟶ F ⋙ L_E)
    (hLF : letI := MC; LF.IsLeftDerivedFunctor α (weakEquivalences C))
    (X : C) (hX : letI := MC; IsCofibrant X) : IsIso (α.app X) := by
  let _ : ModelCategory C := MC
  let _ : IsCofibrant X := hX
  let _ : LF.IsLeftDerivedFunctor α (weakEquivalences C) := hLF
  have h := CofibrantObject.localizerMorphism_derives_comp F W_E L_E hF
  -- The cofibrant localizer includes the full subcategory, so `mk X` evaluates to `X`.
  change IsIso (α.app ((CofibrantObject.localizerMorphism C).functor.obj
    (CofibrantObject.mk X)))
  exact h.isIso' α (CofibrantObject.mk X)

/-- Under Brown's restricted preservation hypothesis for both model structures, each of the
two derived counits is an isomorphism at every object cofibrant under either structure. -/
theorem isIso_counits_of_isCofibrant_either
    (MC MC' : ModelCategory C)
    (hW : (letI := MC; weakEquivalences C) = (letI := MC'; weakEquivalences C))
    (W_E : MorphismProperty E) [W_E.HasTwoOutOfThreeProperty] [W_E.ContainsIdentities]
    (L_E : E ⥤ HE) [L_E.IsLocalization W_E] (F : C ⥤ E)
    (hF : letI := MC; ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → W_E (F.map f))
    (hF' : letI := MC'; ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → W_E (F.map f))
    (LC : C ⥤ HC) [hLC : LC.IsLocalization (letI := MC; weakEquivalences C)]
    (LF LF' : HC ⥤ HE) (α : LC ⋙ LF ⟶ F ⋙ L_E) (α' : LC ⋙ LF' ⟶ F ⋙ L_E)
    (hLF : letI := MC; LF.IsLeftDerivedFunctor α (weakEquivalences C))
    (hLF' : letI : LC.IsLocalization (letI := MC'; weakEquivalences C) := hW ▸ hLC
      letI := MC'
      LF'.IsLeftDerivedFunctor α' (weakEquivalences C))
    (X : C) (hX : (letI := MC; IsCofibrant X) ∨ (letI := MC'; IsCofibrant X)) :
    IsIso (α.app X) ∧ IsIso (α'.app X) := by
  let _ : LC.IsLocalization (letI := MC'; weakEquivalences C) := hW ▸ hLC
  have hLF_MC' : letI := MC'; LF.IsLeftDerivedFunctor α (weakEquivalences C) :=
    isLeftDerivedFunctor_of_weakEquivalences_eq hW LC LF α hLF
  have hLF'_MC : letI := MC; LF'.IsLeftDerivedFunctor α' (weakEquivalences C) :=
    isLeftDerivedFunctor_of_weakEquivalences_eq hW.symm LC LF' α' hLF'
  rcases hX with hX | hX
  · exact ⟨isIso_app_of_isCofibrant_aux MC W_E L_E F hF LC LF α hLF X hX,
      isIso_app_of_isCofibrant_aux MC W_E L_E F hF LC LF' α' hLF'_MC X hX⟩
  · exact ⟨isIso_app_of_isCofibrant_aux MC' W_E L_E F hF' LC LF α hLF_MC' X hX,
      isIso_app_of_isCofibrant_aux MC' W_E L_E F hF' LC LF' α' hLF' X hX⟩

end HomotopicalAlgebra
