import TauCeti.CategoryTheory.SmallObject.AccessibleFactorization
import Mathlib.CategoryTheory.Presentable.Finite

universe w v u

namespace CategoryTheory.MorphismProperty

open CategoryTheory Limits SmallObject

variable {C : Type u} [Category.{v} C]

/-- Draft target: cardinal accessibility of the existing small-object middle functor. -/
lemma draft_llp_rlpFactorizationData_Z_isCardinalAccessible (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ f : I.toSet, IsCardinalPresentable f.val.left κ]
    [∀ f : I.toSet, IsCardinalPresentable f.val.right κ] :
    (llpRlpFactorizationData I).Z.IsCardinalAccessible κ := by
  sorry

/-- Draft target: the named data gives the requested existential factorization. -/
lemma draft_exists_llp_rlpFactorizationData_isCardinalAccessibleZ (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ f : I.toSet, IsCardinalPresentable f.val.left κ]
    [∀ f : I.toSet, IsCardinalPresentable f.val.right κ] :
    ∃ F : FunctorialFactorizationData I.rlp.llp I.rlp, F.Z.IsCardinalAccessible κ := by
  sorry

/-- Draft target: ordinary filtered-colimit preservation in the finite case. -/
lemma draft_llp_rlpFactorizationData_Z_preservesFilteredColimitsOfSize
    (I : MorphismProperty C) [IsLocallyPresentable.{w} C] [I.IsSmall.{w}]
    [∀ f : I.toSet, IsCardinalPresentable f.val.left Cardinal.aleph0]
    [∀ f : I.toSet, IsCardinalPresentable f.val.right Cardinal.aleph0] :
    PreservesFilteredColimitsOfSize.{w, w} (llpRlpFactorizationData I).Z := by
  sorry

local instance emptyToUnit_isSmall_draft :
    emptyToUnitMorphismProperty.{w}.IsSmall.{w} := by
  unfold emptyToUnitMorphismProperty
  infer_instance

/-- Draft non-vacuity check for the existing empty-to-singleton generator. -/
example : (llpRlpFactorizationData.{w} emptyToUnitMorphismProperty.{w}).Z.IsFinitelyAccessible := by
  sorry

end CategoryTheory.MorphismProperty
