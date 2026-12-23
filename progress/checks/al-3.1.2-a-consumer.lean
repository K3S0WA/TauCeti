module

public import TauCeti.CategoryTheory.Inserter.Iso.AccessibleLimits

public section

namespace IsoInserterConsumer

open CategoryTheory Limits
open CategoryTheory.IsoInserterAccessible

universe w v₁ v₂ u₁ u₂

variable {H : Type u₁} {G : Type u₂} [Category.{v₁} H] [Category.{v₂} G]
  (P Q : H ⥤ G)

/-- The actual inverse-pair/joint-equifier equivalence is publicly exported. -/
def equivalence_check : InversePairModel P Q ≌ IsoInserter P Q :=
  isoInserterEquivalence P Q

/-- Both projection compatibilities are definitional equalities. -/
theorem projection_compatibilities_check :
    toIsoInserter P Q ⋙ IsoInserter.proj P Q = inversePairProj P Q ∧
      ofIsoInserter P Q ⋙ inversePairProj P Q = IsoInserter.proj P Q :=
  ⟨toIsoInserter_comp_proj P Q, ofIsoInserter_comp_inversePairProj P Q⟩

/-- Accessibility with exactly the standing `(κ, lam)` hypotheses. -/
theorem accessibility_check (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    IsCardinalAccessibleCategory (IsoInserter P Q) κ :=
  isCardinalAccessibleCategory_isoInserter P Q κ lam hlam₀ hlamκ

/-- Presentability is detected by the unique underlying object, not by two pullback components. -/
theorem presentability_check (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q]
    (X : IsoInserter P Q) : IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ :=
  isCardinalPresentable_isoInserter_iff P Q κ lam hlam₀ hlamκ X

/-- The projection preserves filtered colimits. -/
theorem projection_filtered_check (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    (IsoInserter.proj P Q).IsCardinalAccessible κ :=
  proj_isCardinalAccessible P Q κ lam hlam₀ hlamκ

/-- The projection preserves ordinal-chain colimits. -/
theorem projection_chain_check (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType H] [PreservesColimitsOfShape lam.ord.ToType P]
    [PreservesColimitsOfShape lam.ord.ToType Q] :
    PreservesColimitsOfShape lam.ord.ToType (IsoInserter.proj P Q) :=
  proj_preservesColimitsOfShape_ord P Q lam

/-- The projection preserves presentable objects. -/
theorem projection_presentable_check (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    (IsoInserter.proj P Q).PreservesCardinalPresentable κ :=
  proj_preservesCardinalPresentable P Q κ lam hlam₀ hlamκ

/-- A concrete object of the identity iso-inserter on `Type 0`. -/
def nonVacuityObject : IsoInserter (𝟭 (Type 0)) (𝟭 (Type 0)) :=
  IsoInserter.idObj PUnit

attribute [local instance] TauCeti.fact_isRegular_aleph_one

/-- The concrete `PUnit` object is `ℵ₁`-presentable. -/
theorem nonVacuityObject_presentable :
    IsCardinalPresentable nonVacuityObject (Cardinal.aleph.{0} 1) := by
  apply (isCardinalPresentable_isoInserter_iff (𝟭 (Type 0)) (𝟭 (Type 0))
    (Cardinal.aleph.{0} 1) Cardinal.aleph0 le_rfl Cardinal.aleph0_lt_aleph_one
    nonVacuityObject).2
  rw [Types.isCardinalPresentable_iff]
  change HasCardinalLT PUnit.{1} (Cardinal.aleph.{0} 1)
  exact hasCardinalLT_of_finite _ _ (Cardinal.aleph0_le_aleph 1)

/-- The concrete object expands to a genuine inverse pair in the joint-equifier model. -/
theorem nonVacuityObject_inverse_equations :
    (((ofIsoInserter (𝟭 (Type 0)) (𝟭 (Type 0))).obj nonVacuityObject).obj.hom.1 ≫
      ((ofIsoInserter (𝟭 (Type 0)) (𝟭 (Type 0))).obj nonVacuityObject).obj.hom.2 = 𝟙 _) ∧
    (((ofIsoInserter (𝟭 (Type 0)) (𝟭 (Type 0))).obj nonVacuityObject).obj.hom.2 ≫
      ((ofIsoInserter (𝟭 (Type 0)) (𝟭 (Type 0))).obj nonVacuityObject).obj.hom.1 = 𝟙 _) :=
  (mem_inversePairProperty_iff (𝟭 (Type 0)) (𝟭 (Type 0))).1
    ((ofIsoInserter (𝟭 (Type 0)) (𝟭 (Type 0))).obj nonVacuityObject).property

end IsoInserterConsumer
