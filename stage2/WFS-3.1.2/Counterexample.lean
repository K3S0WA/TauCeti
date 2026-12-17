/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Realization

/-!
# A check of the literal WFS realization statement

The identity-left factorization shows why the enclosing morphism properties cannot be arbitrary.
-/

public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}

/-- The factorization `f = 𝟙 ≫ f`, with both enclosing properties taken to be all maps. -/
@[expose]
def topIdentityLeft : FunctorialFactorizationData (⊤ : MorphismProperty C) ⊤ where
  Z := Arrow.leftFunc
  i := 𝟙 Arrow.leftFunc
  p := Arrow.leftToRight
  fac := by simp
  hi _ := trivial
  hp _ := trivial

/-- The identity-left factorization has all first-factor coalgebra structures. -/
theorem hasFirstFactorCoalgebra_topIdentityLeft :
    HasFirstFactorCoalgebra (topIdentityLeft (C := C)) := by
  intro f
  refine ⟨{ obj := (topIdentityLeft (C := C)).lFun.obj f
            str := 𝟙 _
            counit := ?_ }, rfl⟩
  ext <;> dsimp [copoint] <;> exact Category.comp_id _

/-- The identity-left factorization has all second-factor algebra structures. -/
theorem hasSecondFactorAlgebra_topIdentityLeft :
    HasSecondFactorAlgebra (topIdentityLeft (C := C)) := by
  intro f
  refine ⟨{ obj := (topIdentityLeft (C := C)).rFun.obj f
            str := 𝟙 _
            unit := ?_ }, rfl⟩
  ext <;> dsimp [point] <;> exact Category.comp_id _

/-- If every map has the right lifting property against every map, every map is an isomorphism. -/
theorem isIso_of_top_rlp {X Y : C} (f : X ⟶ Y) (hf : (⊤ : MorphismProperty C).rlp f) :
    IsIso f := by
  have := hf f trivial
  let sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
  exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

/-- The pair of all maps is not a weak factorization system on types. -/
theorem not_isWeakFactorizationSystem_top_top_type :
    ¬ IsWeakFactorizationSystem (⊤ : MorphismProperty (Type 0)) ⊤ := by
  intro h
  let f : (Empty : Type 0) ⟶ PUnit := ↾fun x => x.elim
  have hf : (⊤ : MorphismProperty (Type 0)).rlp f := by
    rw [IsWeakFactorizationSystem.rlp (W₁ := ⊤) (W₂ := ⊤)]
    trivial
  let _ := isIso_of_top_rlp f hf
  exact (asIso f).toEquiv.symm PUnit.unit |>.elim

/-- The literal arbitrary-enclosing-class equivalence is false already on types. -/
theorem not_literal_equivalence_topIdentityLeft_type :
    ¬ (IsWeakFactorizationSystem (⊤ : MorphismProperty (Type 0)) ⊤ ↔
      HasFirstFactorCoalgebra (topIdentityLeft (C := Type 0)) ∧
        HasSecondFactorAlgebra (topIdentityLeft (C := Type 0))) := by
  intro h
  exact not_isWeakFactorizationSystem_top_top_type
    (h.mpr ⟨hasFirstFactorCoalgebra_topIdentityLeft,
      hasSecondFactorAlgebra_topIdentityLeft⟩)

/-- The literal counterexample packages both structures and failure of the claimed WFS. -/
theorem literal_equivalence_counterexample :
    HasFirstFactorCoalgebra (topIdentityLeft (C := Type 0)) ∧
      HasSecondFactorAlgebra (topIdentityLeft (C := Type 0)) ∧
      ¬ IsWeakFactorizationSystem (⊤ : MorphismProperty (Type 0)) ⊤ :=
  ⟨hasFirstFactorCoalgebra_topIdentityLeft,
    hasSecondFactorAlgebra_topIdentityLeft,
    not_isWeakFactorizationSystem_top_top_type⟩

end CategoryTheory.MorphismProperty.FunctorialFactorizationData
