/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# The small object argument in locally presentable categories

Every small family of morphisms in a locally presentable category permits the small object
argument. A regular cardinal for which all sources of the family are presentable is suitable:
its ordinal index type is filtered at that cardinal, so the representable functors at the sources
preserve the transfinite compositions used by the construction.
-/

public section

universe w v u

namespace CategoryTheory.MorphismProperty

open CategoryTheory

variable {C : Type u} [Category.{v} C]

/- Local dependency-test duplicate; not for submission. -/
/-- In a locally presentable category every small set of morphisms permits the small object
argument. (WeakFactorizationSystems README §2.1.1; HTT, Prop. A.1.2.5.) -/
theorem hasSmallObjectArgument_of_isLocallyPresentable [IsLocallyPresentable.{w} C]
    (I : MorphismProperty C) [I.IsSmall.{w}] : HasSmallObjectArgument.{w} I := by
  choose κ hκ hA using fun f : I.toSet ↦
    Functor.IsAccessible.exists_cardinal (coyoneda.obj (Opposite.op f.val.left))
  obtain ⟨κ', hκ', hκκ'⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w}
    (fun f : I.toSet ↦ (κ f).ord.ToType)
  let _ : Fact κ'.IsRegular := ⟨hκ'⟩
  have _ : Nonempty κ'.ord.ToType := by simpa using hκ'.ne_zero
  let _ := WellFoundedLT.toOrderBot κ'.ord.ToType
  refine ⟨κ', inferInstance, inferInstance, { preservesColimit := ?_ }⟩
  intro A B X Y i hi f hf
  let f' : I.toSet := ⟨Arrow.mk i, hi⟩
  let _ : Fact (κ f').IsRegular := hκ f'
  let _ : IsCardinalPresentable A (κ f') := hA f'
  have hlt := hκκ' f'
  simp only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType,
    Cardinal.card_ord] at hlt
  let _ : IsCardinalPresentable A κ' := isCardinalPresentable_of_le A hlt.le
  have := preservesColimitsOfShape_of_isCardinalPresentable A κ' κ'.ord.ToType
  infer_instance

end CategoryTheory.MorphismProperty
