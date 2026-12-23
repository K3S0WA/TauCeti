module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.AccessibleLimits

public section

namespace CategoricalPullbackCoordinatorConsumer

open CategoryTheory Limits
open CategoryTheory.Limits.CategoricalPullback

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  (F : A ⥤ B) (G : C ⥤ B)

/-- The actual inverse-pair/categorical-pullback equivalence is publicly exported. -/
noncomputable def equivalence_check : InversePair F G ≌ CategoricalPullback F G :=
  inversePairEquivalence F G

/-- Both explicit comparison functors are publicly exported. -/
def comparisons_check :
    (InversePair F G ⥤ CategoricalPullback F G) × (CategoricalPullback F G ⥤ InversePair F G) :=
  (inversePairToPullback F G, pullbackToInversePair F G)

/-- The comparison is full, faithful and essentially surjective. -/
theorem comparison_properties_check :
    (inversePairToPullback F G).Full ∧ (inversePairToPullback F G).Faithful ∧
      (inversePairToPullback F G).EssSurj :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The equivalence has both stated projection compatibilities. -/
noncomputable def projection_compatibilities_check :
    ((inversePairEquivalence F G).functor ⋙ CategoricalPullback.π₁ F G ≅
      (InversePairProperty F G).ι ⋙ inserterFst F G) ×
    ((inversePairEquivalence F G).functor ⋙ CategoricalPullback.π₂ F G ≅
      (InversePairProperty F G).ι ⋙ inserterSnd F G) :=
  (inversePairEquivalenceFunctorCompπ₁ F G, inversePairEquivalenceFunctorCompπ₂ F G)

/-- Accessibility of the categorical pullback with both preservation hypotheses. -/
theorem accessibility_check (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    IsCardinalAccessibleCategory (CategoricalPullback F G) κ :=
  isCardinalAccessibleCategory_categoricalPullback F G κ lam hlam₀ hlamκ

/-- The exact componentwise characterization of presentable pullback objects. -/
theorem presentability_check (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    (X : CategoricalPullback F G) :
    IsCardinalPresentable X κ ↔
      IsCardinalPresentable X.fst κ ∧ IsCardinalPresentable X.snd κ :=
  isCardinalPresentable_categoricalPullback_iff F G κ lam hlam₀ hlamκ X

/-- Both projections preserve filtered colimits. -/
theorem projections_filtered_check (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (CategoricalPullback.π₁ F G).IsCardinalAccessible κ ∧
      (CategoricalPullback.π₂ F G).IsCardinalAccessible κ :=
  ⟨π₁_isCardinalAccessible F G κ lam hlam₀ hlamκ,
    π₂_isCardinalAccessible F G κ lam hlam₀ hlamκ⟩

/-- Both projections preserve ordinal-chain colimits. -/
theorem projections_chain_check (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    PreservesColimitsOfShape lam.ord.ToType (CategoricalPullback.π₁ F G) ∧
      PreservesColimitsOfShape lam.ord.ToType (CategoricalPullback.π₂ F G) :=
  ⟨π₁_preservesColimitsOfShape_ord F G lam, π₂_preservesColimitsOfShape_ord F G lam⟩

/-- Both projections preserve presentable objects. -/
theorem projections_presentable_check (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (CategoricalPullback.π₁ F G).PreservesCardinalPresentable κ ∧
      (CategoricalPullback.π₂ F G).PreservesCardinalPresentable κ :=
  ⟨π₁_preservesCardinalPresentable F G κ lam hlam₀ hlamκ,
    π₂_preservesCardinalPresentable F G κ lam hlam₀ hlamκ⟩

/-- A concrete non-vacuity triple for the identity-functor categorical pullback. -/
def nonVacuityTriple : CategoricalPullback (𝟭 (Type 0)) (𝟭 (Type 0)) where
  fst := PUnit
  snd := PUnit
  iso := Iso.refl _

attribute [local instance] TauCeti.fact_isRegular_aleph_one

/-- The concrete triple is `ℵ₁`-presentable, as both finite components are. -/
theorem nonVacuityTriple_presentable :
    IsCardinalPresentable nonVacuityTriple (Cardinal.aleph.{0} 1) := by
  apply (isCardinalPresentable_categoricalPullback_iff (𝟭 (Type 0)) (𝟭 (Type 0))
    (Cardinal.aleph.{0} 1) Cardinal.aleph0 le_rfl Cardinal.aleph0_lt_aleph_one
    nonVacuityTriple).2
  constructor <;> rw [Types.isCardinalPresentable_iff] <;>
    change HasCardinalLT PUnit.{1} (Cardinal.aleph.{0} 1) <;>
    exact hasCardinalLT_of_finite _ _ (Cardinal.aleph0_le_aleph 1)

/-- Expanding and forgetting this triple gives the original inverse equations. -/
theorem nonVacuityTriple_inverse_equations :
    ((pullbackToInversePair (𝟭 (Type 0)) (𝟭 (Type 0))).obj nonVacuityTriple).obj.hom.1 ≫
      ((pullbackToInversePair (𝟭 (Type 0)) (𝟭 (Type 0))).obj nonVacuityTriple).obj.hom.2 = 𝟙 _ ∧
    ((pullbackToInversePair (𝟭 (Type 0)) (𝟭 (Type 0))).obj nonVacuityTriple).obj.hom.2 ≫
      ((pullbackToInversePair (𝟭 (Type 0)) (𝟭 (Type 0))).obj nonVacuityTriple).obj.hom.1 = 𝟙 _ :=
  ⟨inversePair_hom_inv_left _ _ _, inversePair_hom_inv_right _ _ _⟩

end CategoricalPullbackCoordinatorConsumer
