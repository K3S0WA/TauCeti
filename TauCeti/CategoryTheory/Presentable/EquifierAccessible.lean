/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.EquifierPresentable
public import TauCeti.CategoryTheory.Presentable.FullyFaithful
public import TauCeti.CategoryTheory.ObjectProperty.Small
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits
public import Mathlib.CategoryTheory.Presentable.Retracts

/-!
# Accessibility of equifiers

For a regular `κ` and an arbitrary infinite `lam < κ`, the equifier of two natural transformations
between `κ`-accessible functors is `κ`-accessible. Its `κ`-presentable objects are detected in the
ambient category, and its inclusion preserves `κ`-filtered colimits and `lam`-chain colimits.

The proof directly restricts the canonical costructured-arrow presentation. The selected
presentable-factorization theorem shows that the equifier objects form a final full subcategory of
this diagram. Reindexing along that final inclusion and then along a small-model equivalence gives
the required filtered generator; no `cardinalInd` identification is used.

Only the source functor is assumed to preserve `κ`-presentable objects.

## References

* L. Positselski, *Notes on limits of accessible categories*, Theorem 3.1, p. 7.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe w

variable {K L : Type*} [Category* K] [Category* L] {F G : K ⥤ L}

/-- The equifier is closed under small `κ`-filtered colimits when `F` is `κ`-accessible. -/
instance equifier_isClosedUnderCardinalFilteredColimits
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [F.IsCardinalAccessible κ] (φ ψ : F ⟶ G) :
    (equifier φ ψ).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- The equifier inclusion is `κ`-accessible when `F` is. -/
instance equifier_ι_isCardinalAccessible
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasCardinalFilteredColimits K κ]
    [F.IsCardinalAccessible κ] (φ ψ : F ⟶ G) :
    (equifier φ ψ).ι.IsCardinalAccessible κ := inferInstance

/-- The equifier inclusion preserves every ambiently existing colimit preserved by `F`. -/
instance equifier_ι_preservesColimitsOfShape
    (J : Type w) [SmallCategory J] [HasColimitsOfShape J K]
    [PreservesColimitsOfShape J F] (φ ψ : F ⟶ G) :
    PreservesColimitsOfShape J (equifier φ ψ).ι := inferInstance

/-- In particular, the equifier inclusion preserves colimits of `lam`-chains. -/
instance equifier_ι_preservesColimitsOfShape_ord_toType
    (lam : Cardinal.{w}) [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType F] (φ ψ : F ⟶ G) :
    PreservesColimitsOfShape lam.ord.ToType (equifier φ ψ).ι := inferInstance

namespace EquifierAccessible

variable (κ : Cardinal.{w}) [Fact κ.IsRegular] (φ ψ : F ⟶ G)

/-- The equifier objects which are `κ`-presentable in the ambient category. -/
def presentable : ObjectProperty (equifier φ ψ).FullSubcategory :=
  (isCardinalPresentable K κ).inverseImage (equifier φ ψ).ι

/-- Membership in `presentable` is ambient `κ`-presentability. -/
@[simp]
lemma mem_presentable_iff (X : (equifier φ ψ).FullSubcategory) :
    presentable κ φ ψ X ↔ IsCardinalPresentable X.obj κ := Iff.rfl

/-- The equifier stages of the canonical presentable costructured-arrow category. -/
def OverProperty (X : K) : ObjectProperty (EquifierPresentable.Over κ X) :=
  fun T ↦ equifier φ ψ T.left.obj

/-- Membership in `OverProperty` is precisely the equifier equation at the stage. -/
@[simp]
lemma mem_overProperty_iff (X : K) (T : EquifierPresentable.Over κ X) :
    OverProperty κ φ ψ X T ↔ equifier φ ψ T.left.obj := Iff.rfl

section Factorization

variable (lam : Cardinal.{w}) (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
  [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
  [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
  [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
  [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]

include lam hlam₀ hlamκ in
/-- Equifier stages are final in the canonical presentable costructured-arrow category. -/
lemma final_overProperty_ι (X : (equifier φ ψ).FullSubcategory) :
    (OverProperty κ φ ψ X.obj).ι.Final := by
  let A := isCardinalPresentable K κ
  have : IsFiltered (CostructuredArrow A.ι X.obj) := isFiltered_of_isCardinalFiltered _ κ
  apply (ObjectProperty.final_ι_iff_of_isFilteredOrEmpty _).2
  intro T
  have : IsCardinalPresentable T.left.obj κ := T.left.property
  let d := EquifierPresentable.factorization κ φ ψ lam hlam₀ hlamκ T.left.obj X.obj T.hom X.property
  exact ⟨CostructuredArrow.mk (Y := ObjectProperty.FullSubcategory.mk d.Y d.presentable) d.h,
    d.mem_equifier, ⟨CostructuredArrow.homMk (ObjectProperty.homMk d.g) d.factor.symm⟩⟩

include lam hlam₀ hlamκ in
/-- The canonical presentation restricted to its final equifier stages. -/
noncomputable def restrictedColimitOfShape (X : (equifier φ ψ).FullSubcategory) :
    (presentable κ φ ψ).ColimitOfShape (OverProperty κ φ ψ X.obj).FullSubcategory X := by
  let A := isCardinalPresentable K κ
  let S := OverProperty κ φ ψ X.obj
  have : S.ι.Final := final_overProperty_ι κ φ ψ lam hlam₀ hlamκ X
  let p : ColimitPresentation (CostructuredArrow A.ι X.obj) X.obj := ⟨_, _, A.ι.denseAt X.obj⟩
  let q := p.reindex S.ι
  let Q := equifier φ ψ
  let D := Q.lift q.diag (fun j ↦ j.property)
  let ι : D ⟶ (Functor.const S.FullSubcategory).obj X :=
    { app j := ObjectProperty.homMk (q.ι.app j)
      naturality _ _ f := ObjectProperty.hom_ext _ (q.ι.naturality f) }
  exact
    { diag := D
      ι := ι
      isColimit := isColimitOfReflects Q.ι q.isColimit
      prop_diag_obj j := (S.ι.obj j).left.property }

include lam hlam₀ hlamκ in
/-- The restricted canonical presentation, reindexed to a small category. -/
noncomputable def smallColimitOfShape (X : (equifier φ ψ).FullSubcategory) :
    (presentable κ φ ψ).ColimitOfShape
      (SmallModel.{w} (OverProperty κ φ ψ X.obj).FullSubcategory) X :=
  (restrictedColimitOfShape κ φ ψ lam hlam₀ hlamκ X).reindex
    (equivSmallModel.{w} (OverProperty κ φ ψ X.obj).FullSubcategory).inverse

include lam hlam₀ hlamκ in
/-- Ambiently presentable equifier objects form a `κ`-filtered generator. -/
theorem isCardinalFilteredGenerator :
    (presentable κ φ ψ).IsCardinalFilteredGenerator κ where
  le_isCardinalPresentable X hX :=
    (equifier φ ψ).fullyFaithfulι.isCardinalPresentable_of_obj hX
  exists_colimitsOfShape X := by
    let S := OverProperty κ φ ψ X.obj
    have : S.ι.Final := final_overProperty_ι κ φ ψ lam hlam₀ hlamκ X
    have : IsCardinalFiltered S.FullSubcategory κ := S.isCardinalFiltered κ
    exact ⟨_, inferInstance,
      IsCardinalFiltered.of_equivalence κ (equivSmallModel.{w} S.FullSubcategory),
      (smallColimitOfShape κ φ ψ lam hlam₀ hlamκ X).colimitsOfShape⟩

end Factorization

/-- The generating property is essentially small. -/
lemma essentiallySmall_presentable [IsCardinalAccessibleCategory K κ] :
    ObjectProperty.EssentiallySmall.{w} (presentable κ φ ψ) := by
  let Q := equifier φ ψ
  let P₀ := isCardinalPresentable K κ ⊓ Q
  let f := ObjectProperty.ιOfLE (P := P₀) inf_le_right
  have : ObjectProperty.EssentiallySmall.{w} P₀ := .of_le inf_le_left
  apply ObjectProperty.EssentiallySmall.of_le (Q := f.essImage)
  intro X hX
  exact ⟨⟨X.obj, hX, X.property⟩, ⟨Iso.refl _⟩⟩

section Main

variable (lam : Cardinal.{w}) (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
  [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
  [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
  [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
  [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]

include lam hlam₀ hlamκ in
/-- The equifier is `κ`-accessible. -/
theorem isCardinalAccessibleCategory :
    IsCardinalAccessibleCategory (equifier φ ψ).FullSubcategory κ := by
  have := essentiallySmall_presentable κ φ ψ
  exact { toHasCardinalFilteredGenerator :=
    (isCardinalFilteredGenerator κ φ ψ lam hlam₀ hlamκ).hasCardinalFilteredGenerator }

include lam hlam₀ hlamκ in
/-- `κ`-presentability in the equifier is detected in the ambient category. -/
theorem isCardinalPresentable_iff (X : (equifier φ ψ).FullSubcategory) :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  constructor
  · intro hX
    have h : (presentable κ φ ψ).retractClosure X := by
      rw [← (isCardinalFilteredGenerator κ φ ψ lam hlam₀ hlamκ).isPresentable_eq_retractClosure]
      exact hX
    obtain ⟨Y, hY, ⟨r⟩⟩ := h
    exact (isCardinalPresentable K κ).prop_of_retract (r.map (equifier φ ψ).ι) hY
  · intro hX
    exact (equifier φ ψ).fullyFaithfulι.isCardinalPresentable_of_obj hX

end Main

end EquifierAccessible

/-- AccessibleLimits §1.2.4, accessibility and the presentability characterization. -/
theorem isCardinalAccessibleCategory_equifier
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    [F.PreservesCardinalPresentable κ] (φ ψ : F ⟶ G) :
    IsCardinalAccessibleCategory (equifier φ ψ).FullSubcategory κ ∧
      ∀ X : (equifier φ ψ).FullSubcategory,
        IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ :=
  ⟨EquifierAccessible.isCardinalAccessibleCategory κ φ ψ lam hlam₀ hlamκ,
    EquifierAccessible.isCardinalPresentable_iff κ φ ψ lam hlam₀ hlamκ⟩

end CategoryTheory
