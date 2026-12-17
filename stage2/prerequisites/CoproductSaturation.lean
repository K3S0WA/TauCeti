/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Coproduct closure from transfinite-composition closure

A morphism property closed under pushouts and transfinite composition is also closed under
coproducts. A chain indexed by `WithTop α` changes one summand at each successor stage. The
individual summand chains are eventually constant at limit stages, so their continuity follows
from Mathlib's eventually-constant-functor theorem. The composite from the first to the last
stage is therefore a transfinite composite of pushouts and identifies with `Sigma.map`.
-/

public section

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- Step 1: changing one summand is a pushout. -/
lemma colimMap_mem_of_isIso_of_ne (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
    {α : Type w} {X Y : Discrete α ⥤ C} [HasColimit X] [HasColimit Y] (τ : X ⟶ Y) (i : α)
    (hi : K (τ.app ⟨i⟩)) (h : ∀ k, k ≠ i → IsIso (τ.app ⟨k⟩)) :
    K (colimMap τ) := by
  classical
  have sq : IsPushout (colimit.ι X ⟨i⟩) (τ.app ⟨i⟩) (colimMap τ)
      (colimit.ι Y ⟨i⟩) := by
    refine ⟨⟨by simp⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun s ↦ colimit.desc Y ⟨s.pt, Discrete.natTrans fun ⟨k⟩ ↦
        if hk : k = i then Y.map (eqToHom (by rw [hk])) ≫ s.inr
        else
          have := h k hk
          inv (τ.app ⟨k⟩) ≫ colimit.ι X ⟨k⟩ ≫ s.inl⟩) ?_ ?_ ?_⟩⟩
    · intro s
      ext ⟨k⟩
      by_cases hk : k = i
      · subst hk
        simp [s.condition]
      · simp [hk]
    · intro s
      simp
    · intro s m h₁ h₂
      ext ⟨k⟩
      by_cases hk : k = i
      · subst hk
        simp [h₂]
      · have := h k hk
        simp [hk, ← h₁]
  exact K.of_isPushout sq hi

namespace CoproductChain

variable {α : Type w} [LinearOrder α] {A B : α → C} (f : ∀ i, A i ⟶ B i)

/-- The monotone map which is `0` up to `i` and `1` after `i`. -/
def step (i : α) : WithTop α →o Fin 2 where
  toFun j := if (i : WithTop α) < j then 1 else 0
  monotone' j k h := by
    dsimp only
    split_ifs with h₁ h₂
    · rfl
    · exact (h₂ (h₁.trans_le h)).elim
    · exact Fin.zero_le _
    · rfl

lemma step_of_lt {i : α} {j : WithTop α} (h : (i : WithTop α) < j) :
    step i j = 1 := ite_eq_left h

lemma step_of_not_lt {i : α} {j : WithTop α} (h : ¬ (i : WithTop α) < j) :
    step i j = 0 := ite_eq_right h

/-- Step 2: the chain of the `i`-th summand. -/
def summandChain (i : α) : WithTop α ⥤ C :=
  (step i).monotone.functor ⋙ ComposableArrows.mk₁ (f i)

lemma isIso_map_of_eq {P : Type*} [PartialOrder P] (F : P ⥤ C) {a b : P}
    (φ : a ⟶ b) (h : a = b) :
    IsIso (F.map φ) := by
  subst h
  rw [Subsingleton.elim φ (𝟙 _)]
  infer_instance

lemma isIso_summandChain_map (i : α) {j k : WithTop α} (φ : j ⟶ k) (h : step i j = step i k) :
    IsIso ((summandChain f i).map φ) :=
  isIso_map_of_eq (ComposableArrows.mk₁ (f i)) ((step i).monotone.functor.map φ) h

lemma mem_mk₁_map (K : MorphismProperty C) {X Y : C} {g : X ⟶ Y} (hg : K g) {a b : Fin 2}
    (φ : a ⟶ b) (ha : a = 0) (hb : b = 1) : K ((ComposableArrows.mk₁ g).map φ) := by
  subst ha hb
  exact hg

/-- The chain of all summands. -/
def family : WithTop α ⥤ Discrete α ⥤ C := (Discrete.functor (summandChain f)).flip

variable [SuccOrder (WithTop α)] [OrderBot (WithTop α)] [WellFoundedLT α]

/-- Step 3: continuity, since each chain is eventually constant below a limit element. -/
instance (i : α) : (summandChain f i).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    have : Nonempty (Set.Iio m) := ⟨⟨⊥, Order.IsSuccLimit.bot_lt hm⟩⟩
    by_cases h : (i : WithTop α) < m
    · let j₀ : Set.Iio m :=
        ⟨Order.succ (i : WithTop α), (Order.IsSuccLimit.succ_lt_iff hm).2 h⟩
      have h₀ : (i : WithTop α) < Order.succ (i : WithTop α) :=
        Order.lt_succ_of_not_isMax (by simp)
      have hc :
          ((Set.principalSegIio m).monotone.functor ⋙ summandChain f i).IsEventuallyConstantFrom
          j₀ := fun j φ ↦ isIso_summandChain_map f i
          (homOfLE (leOfHom φ) : (j₀ : WithTop α) ⟶ j) (by
        have : (i : WithTop α) < j.val := h₀.trans_le (leOfHom φ)
        exact (step_of_lt h₀).trans (step_of_lt this).symm)
      have : IsIso (((Set.principalSegIio m).cocone (summandChain f i)).ι.app j₀) :=
        isIso_summandChain_map f i (homOfLE j₀.property.le : (j₀ : WithTop α) ⟶ m)
          ((step_of_lt h₀).trans (step_of_lt h).symm)
      exact ⟨hc.isColimitOfIsIso _⟩
    · let j₀ : Set.Iio m := ⟨⊥, Order.IsSuccLimit.bot_lt hm⟩
      have hc :
          ((Set.principalSegIio m).monotone.functor ⋙ summandChain f i).IsEventuallyConstantFrom
          j₀ := fun j φ ↦ isIso_summandChain_map f i
          (homOfLE (leOfHom φ) : (j₀ : WithTop α) ⟶ j) (by
        have : ¬ (i : WithTop α) < j.val := fun h' ↦ h (h'.trans j.property)
        exact (step_of_not_lt not_lt_bot).trans (step_of_not_lt this).symm)
      have : IsIso (((Set.principalSegIio m).cocone (summandChain f i)).ι.app j₀) :=
        isIso_summandChain_map f i (homOfLE j₀.property.le : (j₀ : WithTop α) ⟶ m)
          ((step_of_not_lt not_lt_bot).trans (step_of_not_lt h).symm)
      exact ⟨hc.isColimitOfIsIso _⟩

instance : (family f).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨evaluationJointlyReflectsColimits _ fun ⟨i⟩ ↦
    (summandChain f i).isColimitOfIsWellOrderContinuous m hm⟩

variable [HasCoproducts.{w} C]

instance : (family f ⋙ colim).IsWellOrderContinuous where
  nonempty_isColimit m hm :=
    ⟨isColimitOfPreserves colim ((family f).isColimitOfIsWellOrderContinuous m hm)⟩

/-- Step 4: the map from the first to the last stage lies in `K`. -/
lemma chain_mem (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} K] (hf : ∀ i, K (f i)) :
    K ((family f ⋙ colim).map (homOfLE bot_le : (⊥ : WithTop α) ⟶ ⊤)) := by
  refine K.transfiniteCompositionsOfShape_le (WithTop α) _ ⟨{
    F := family f ⋙ colim
    isoBot := Iso.refl _
    incl := (coconeOfDiagramTerminal isTerminalTop (family f ⋙ colim)).ι
    isColimit := colimitOfDiagramTerminal isTerminalTop _
    fac := by simp; rfl
    map_mem := ?_ }⟩
  intro j hj
  induction j using WithTop.recTopCoe with
  | top => exact (hj isMax_top).elim
  | coe i =>
    have h₀ : (i : WithTop α) < Order.succ (i : WithTop α) := Order.lt_succ_of_not_isMax hj
    refine colimMap_mem_of_isIso_of_ne K ((family f).map _) i ?_ ?_
    · have h₁ : step i (i : WithTop α) = 0 := step_of_not_lt (lt_irrefl _)
      have h₂ : step i (Order.succ (i : WithTop α)) = 1 := step_of_lt h₀
      exact mem_mk₁_map K (hf i)
        ((step i).monotone.functor.map (homOfLE (Order.le_succ (i : WithTop α)))) h₁ h₂
    · intro k hk
      refine isIso_summandChain_map f k (homOfLE (Order.le_succ (i : WithTop α))) ?_
      have : (k : WithTop α) < Order.succ (i : WithTop α) ↔ (k : WithTop α) < i := by
        rw [Order.lt_succ_iff_of_not_isMax hj, le_iff_lt_or_eq]
        simp [hk]
      by_cases hki : (k : WithTop α) < i
      · exact (step_of_lt hki).trans (step_of_lt (this.2 hki)).symm
      · exact (step_of_not_lt hki).trans (step_of_not_lt (mt this.1 hki)).symm

/-- Step 5: the first and the last stage are the two coproducts. -/
lemma sigmaMap_mem (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} K] (hf : ∀ i, K (f i)) :
    K (Limits.Sigma.map f) := by
  have h₀ (i : α) : step i ⊥ = 0 := step_of_not_lt not_lt_bot
  have h₁ (i : α) : step i ⊤ = 1 := step_of_lt (WithTop.coe_lt_top i)
  let e₀ : Discrete.functor A ≅ (family f).obj ⊥ := Discrete.natIso fun ⟨i⟩ ↦
    (ComposableArrows.mk₁ (f i)).mapIso (eqToIso (h₀ i).symm)
  let e₁ : Discrete.functor B ≅ (family f).obj ⊤ := Discrete.natIso fun ⟨i⟩ ↦
    (ComposableArrows.mk₁ (f i)).mapIso (eqToIso (h₁ i).symm)
  have w : e₀.hom ≫ (family f).map (homOfLE bot_le : (⊥ : WithTop α) ⟶ ⊤) =
      Discrete.natTrans (fun ⟨i⟩ ↦ f i) ≫ e₁.hom := by
    ext ⟨i⟩
    -- Expand the endpoint maps through `ComposableArrows.mk₁` before combining them.
    change (ComposableArrows.mk₁ (f i)).map (eqToHom (h₀ i).symm) ≫
      (ComposableArrows.mk₁ (f i)).map ((step i).monotone.functor.map (homOfLE bot_le)) =
        (ComposableArrows.mk₁ (f i)).map (homOfLE (Fin.zero_le 1)) ≫
          (ComposableArrows.mk₁ (f i)).map (eqToHom (h₁ i).symm)
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  refine (K.arrow_mk_iso_iff (Arrow.isoMk (colim.mapIso e₀) (colim.mapIso e₁) ?_)).2
    (chain_mem f K hf)
  -- Re-express the square of maps on colimits using `e₀`, `e₁` and the chain map.
  change colim.map _ ≫ colim.map _ = colim.map _ ≫ colim.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congr(colim.map $w)

end CoproductChain

/-- A class stable under pushouts and transfinite composition is stable under coproducts. -/
theorem isStableUnderCoproducts_of_isStableUnderTransfiniteComposition [HasCoproducts.{w} C]
    (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} K] : IsStableUnderCoproducts.{w} K where
  isStableUnderCoproductsOfShape α := by
    refine IsStableUnderCoproductsOfShape.mk _ _ fun X₁ X₂ _ _ f hf ↦ ?_
    obtain ⟨_, _⟩ := exists_wellFoundedLT α
    let _ : SuccOrder (WithTop α) := SuccOrder.ofLinearWellFoundedLT _
    let _ : OrderBot (WithTop α) := WellFoundedLT.toOrderBot _
    exact CoproductChain.sigmaMap_mem f K hf

end CategoryTheory.MorphismProperty
