import TauCeti.AlgebraicTopology.ModelCategory.SolutionSetCondition

open CategoryTheory CategoryTheory.MorphismProperty

example {C : Type} [Category C] (W I : MorphismProperty C) [W.IsSmall.{0}]
    {A B : C} (i : A ⟶ B) (hi : I i) : ∃ W₀ : MorphismProperty C,
      W₀.IsSmall.{0} ∧ W₀ ≤ W ∧
        ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
          ∀ sq : Arrow.mk i ⟶ Arrow.mk f,
            ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : W₀ f')
              (a : Arrow.mk i ⟶ Arrow.mk f')
              (b : Arrow.mk f' ⟶ Arrow.mk f), a ≫ b = sq :=
  (solutionSetConditionAt_of_isSmall W I).exists_solutionSet i hi

example : SolutionSetConditionAt.{0}
    (ofHoms (fun x : Fin 2 ↦ 𝟙 (Discrete.mk x))) (⊤ : MorphismProperty (Discrete (Fin 2))) := by
  apply SolutionSetConditionAt.of
  intro A B i _
  refine ⟨ofHoms (fun x : Fin 2 ↦ 𝟙 (Discrete.mk x)), inferInstance, le_refl _, ?_⟩
  intro X Y f hf sq
  exact ⟨X, Y, f, hf, sq, 𝟙 _, Category.comp_id _⟩
