/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.ModelStructureUniqueness
public import TauCeti.AlgebraicTopology.ModelCategory.ModelStructureIndependenceConsumer

/-!
# Consumer of model-structure uniqueness

The general consumer applies both uniqueness conclusions to two explicit model structures: it
identifies the structures and transports an actual left derived pair along their equality of weak
equivalences. The concrete consumer uses the canonical Quillen structure on bounded-below cochain
complexes of abelian groups twice.
-/

public section

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra.ModelStructureUniquenessConsumer

universe v vE vHC vHE u uE uHC uHE

variable {C : Type u} [Category.{v} C]
  {E : Type uE} [Category.{vE} E]
  {HC : Type uHC} [Category.{vHC} HC]
  {HE : Type uHE} [Category.{vHE} HE]

/-- The two uniqueness conclusions applied to an actual left derived pair. -/
theorem modelCategory_eq_and_isLeftDerivedFunctor
    (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fun X : C ↦ IsFibrant X) =
      (letI := M₂; fun X : C ↦ IsFibrant X))
    (LC : C ⥤ HC) [hLC : LC.IsLocalization (letI := M₁; weakEquivalences C)]
    (F : C ⥤ E) (L_E : E ⥤ HE) (LF : HC ⥤ HE) (α : LC ⋙ LF ⟶ F ⋙ L_E)
    (hLF : letI := M₁; LF.IsLeftDerivedFunctor α (weakEquivalences C)) :
    M₁ = M₂ ∧
      (let _ : LC.IsLocalization (letI := M₂; weakEquivalences C) :=
          (weakEquivalences_eq_of_cofibrations_eq_of_isFibrant_eq M₁ M₂ hcof hfib) ▸ hLC
        let _ := M₂
        LF.IsLeftDerivedFunctor α (weakEquivalences C)) := by
  have hW := weakEquivalences_eq_of_cofibrations_eq_of_isFibrant_eq M₁ M₂ hcof hfib
  refine ⟨modelCategory_eq_of_cofibrations_eq_of_isFibrant_eq M₁ M₂ hcof hfib, ?_⟩
  exact isLeftDerivedFunctor_of_modelStructure_weakEquivalences_eq
    M₁ M₂ hW LC F L_E LF α hLF

noncomputable section

open ModelStructureIndependenceConsumer

/-- Both weak-equivalence properties in the concrete two-structure application coincide. -/
theorem canonical_weakEquivalences_eq :
    (letI := canonicalModelCategory; weakEquivalences ConsumerC) =
      (letI := canonicalModelCategory; weakEquivalences ConsumerC) :=
  weakEquivalences_eq_of_cofibrations_eq_of_isFibrant_eq
    canonicalModelCategory canonicalModelCategory rfl rfl

/-- The concrete application identifies the structure and transports its canonical left derived
pair. Both explicit model-structure arguments are the canonical Quillen structure. -/
theorem canonical_modelCategory_eq_and_isLeftDerivedFunctor :
    let _ := canonicalModelCategory
    canonicalModelCategory = canonicalModelCategory ∧
      ModelStructureIndependenceConsumer.leftDerived.IsLeftDerivedFunctor
        ModelStructureIndependenceConsumer.counit (weakEquivalences ConsumerC) := by
  let _ := canonicalModelCategory
  exact modelCategory_eq_and_isLeftDerivedFunctor
    canonicalModelCategory canonicalModelCategory rfl rfl
    (weakEquivalences ConsumerC).Q (𝟭 ConsumerC) (weakEquivalences ConsumerC).Q
    ModelStructureIndependenceConsumer.leftDerived
    ModelStructureIndependenceConsumer.counit
    ModelStructureIndependenceConsumer.leftDerived_isLeftDerivedFunctor

end

end HomotopicalAlgebra.ModelStructureUniquenessConsumer
