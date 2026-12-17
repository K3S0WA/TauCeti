/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.LocallySmall
public import TauCeti.AlgebraicTopology.ModelCategory.Recognition
public import TauCeti.AlgebraicTopology.ModelCategory.SolutionSetCondition
import all TauCeti.AlgebraicTopology.ModelCategory.SolutionSetCondition  -- for eliminating `SolutionSetConditionAt`
public import TauCeti.CategoryTheory.Presentable.LocallyPresentable
public import TauCeti.CategoryTheory.Presentable.SmallObjectArgument
public import TauCeti.CategoryTheory.SmallObject.WeakFactorizationSystem

/-!
# Smith's recognition theorem

This file contains an alternate decomposition of Beke's proof.  The small dense set of
weak cofibrations is used directly to compare right-lifting classes.  The ordinary retract
argument then gives the reverse comparison of left-lifting classes, so no modified small
object argument is needed.

## References

* T. Beke, *Sheafifiable homotopy model categories*, 2000, Theorem 1.7 and Lemma 1.9.

## Current obstruction

`exists_isSmall_isDenseBetween` is complete.  `exists_smithModelData` additionally assumes
coproduct stability of `I.rlp.llp ⊓ W`.  Deriving that stability from pushout and transfinite
composition stability is still required before asserting Smith's full exact signature.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

universe w v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- `J` is dense between `I` and `W` when every square from a map in `I` to a map in `W`
factors through a map in `J`. -/
def IsDenseBetween (J I W : MorphismProperty C) : Prop :=
  ∀ ⦃A B : C⦄ (i : A ⟶ B), I i →
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      ∀ sq : Arrow.mk i ⟶ Arrow.mk f,
        ∃ (P Q : C) (j : P ⟶ Q), J j ∧
          ∃ (a : Arrow.mk i ⟶ Arrow.mk j) (b : Arrow.mk j ⟶ Arrow.mk f), a ≫ b = sq

/-- A nonvacuous density example: every square factors through its own left map. -/
example : IsDenseBetween
    (ofHoms (fun f : Arrow (Discrete (Fin 2)) ↦ f.hom)) (⊤ : MorphismProperty (Discrete (Fin 2)))
    (⊤ : MorphismProperty (Discrete (Fin 2))) := by
  intro A B i _ X Y f _ sq
  exact ⟨A, B, i, .mk (Arrow.mk i), 𝟙 _, sq, Category.id_comp _⟩

/-- Density between `I` and `W` directly identifies the `I`-injective maps among the
`J`-injective weak equivalences. -/
lemma inf_rlp_le_rlp_of_isDenseBetween {W I J : MorphismProperty C}
    (h : IsDenseBetween J I W) : W ⊓ J.rlp ≤ I.rlp := by
  intro X Y p hp A B i hi
  rw [Arrow.hasLiftingProperty_iff]
  intro sq
  obtain ⟨P, Q, j, hj, a, b, hab⟩ := h i hi p hp.1 sq
  have hjp : HasLiftingProperty j p := hp.2 j hj
  obtain ⟨l⟩ := (Arrow.hasLiftingProperty_iff j p).1 hjp b
  exact ⟨{
    l := a.right ≫ l.l
    fac_left := by
      rw [← Category.assoc, ← a.w, Category.assoc, l.fac_left, ← Arrow.comp_left, hab]
    fac_right := by rw [Category.assoc, l.fac_right, ← Arrow.comp_right, hab] }⟩

section SmithConstruction

/-- A chosen solution set at each member of `I`. -/
private noncomputable def smithSolutionSet (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (i : I.toSet) : MorphismProperty C :=
  (hW i.val.hom i.property).choose

private instance smithSolutionSet_isSmall (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (i : I.toSet) :
    (smithSolutionSet W I hW i).IsSmall.{w} :=
  (hW i.val.hom i.property).choose_spec.1

private lemma smithSolutionSet_le (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (i : I.toSet) : smithSolutionSet W I hW i ≤ W :=
  (hW i.val.hom i.property).choose_spec.2.1

private lemma smithSolutionSet_factors (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (i : I.toSet) {X Y : C} (f : X ⟶ Y)
    (hf : W f) (sq : Arrow.mk i.val.hom ⟶ Arrow.mk f) :
    ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : smithSolutionSet W I hW i f')
      (a : Arrow.mk i.val.hom ⟶ Arrow.mk f')
      (b : Arrow.mk f' ⟶ Arrow.mk f), a ≫ b = sq :=
  (hW i.val.hom i.property).choose_spec.2.2 f hf sq

/-- The small type indexing all squares from `I` to their chosen solution sets. -/
private noncomputable def SmithIndex (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) : Type (max u v) :=
  Σ (i : I.toSet) (f : (smithSolutionSet W I hW i).toSet),
    Arrow.mk i.val.hom ⟶ Arrow.mk f.val.hom

private instance smithIndex_small (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [I.IsSmall.{w}] [LocallySmall.{w} C] :
    Small.{w} (SmithIndex W I hW) := by
  let _ : LocallySmall.{w} (Arrow C) :=
    inferInstanceAs (LocallySmall.{w} (Comma (𝟭 C) (𝟭 C)))
  unfold SmithIndex
  infer_instance

/-- The map supplied by Beke's pushout-and-factorization construction, together with the
characterizations used below. -/
private structure BekeInterpolationData (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (s : SmithIndex W I hW) where
  Q : C
  j : s.2.1.val.left ⟶ Q
  q : Q ⟶ s.2.1.val.right
  hi : I.rlp.llp j
  hp : I.rlp q
  fac : j ≫ q = s.2.1.val.hom
  l : s.1.val.right ⟶ Q
  hl : s.2.2.left ≫ j = s.1.val.hom ≫ l
  lq : l ≫ q = s.2.2.right

/-- Beke's construction: push out `i` along the left side of the square, factor the
resulting corner map by the ordinary small object argument, and compose with the pushout
coprojection. -/
private noncomputable def bekeInterpolationData (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] (s : SmithIndex W I hW) :
    BekeInterpolationData W I hW s := by
  let c := pushout.desc s.2.2.right s.2.1.val.hom s.2.2.w.symm
  let d := factorizationData I.rlp.llp I.rlp c
  exact {
    Q := d.Z
    j := pushout.inr s.1.val.hom s.2.2.left ≫ d.i
    q := d.p
    hi := (I.rlp.llp).comp_mem _ _
      (IsStableUnderCobaseChange.of_isPushout
        (IsPushout.of_hasPushout s.1.val.hom s.2.2.left).flip
        (I.le_llp_rlp _ s.1.property)) d.hi
    hp := d.hp
    fac := by
      dsimp
      rw [Category.assoc, d.fac]
      exact pushout.inr_desc _ _ _
    l := pushout.inl s.1.val.hom s.2.2.left ≫ d.i
    hl := by simp only [← Category.assoc, pushout.condition]
    lq := by
      dsimp
      rw [Category.assoc, d.fac]
      exact pushout.inl_desc _ _ _ }

/-- The square from the original map in `I` to Beke's interpolant. -/
private noncomputable def bekeFirst (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] (s : SmithIndex W I hW) :
    Arrow.mk s.1.val.hom ⟶ Arrow.mk (bekeInterpolationData W I hW s).j :=
  Arrow.homMk' s.2.2.left (bekeInterpolationData W I hW s).l
    (bekeInterpolationData W I hW s).hl

/-- The square from Beke's interpolant to any target of the solution-set square. -/
private noncomputable def bekeSecond (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] (s : SmithIndex W I hW) {X Y : C} (f : X ⟶ Y)
    (b : Arrow.mk s.2.1.val.hom ⟶ Arrow.mk f) :
    Arrow.mk (bekeInterpolationData W I hW s).j ⟶ Arrow.mk f := by
  let d := bekeInterpolationData W I hW s
  exact Arrow.homMk' b.left (d.q ≫ b.right) (by
    rw [← Category.assoc, d.fac]
    exact b.w)

/-- The two squares produced by Beke's construction interpolate the original solution-set
square. -/
private lemma bekeFirst_comp_bekeSecond (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] (s : SmithIndex W I hW) {X Y : C} (f : X ⟶ Y)
    (b : Arrow.mk s.2.1.val.hom ⟶ Arrow.mk f) :
    bekeFirst W I hW s ≫ bekeSecond W I hW s f b = s.2.2 ≫ b := by
  let d := bekeInterpolationData W I hW s
  apply Arrow.hom_ext
  · rfl
  · simp only [bekeFirst, bekeSecond, Arrow.comp_right, Arrow.homMk'_right]
    rw [← Category.assoc, d.lq]

private lemma bekeInterpolationData_mem (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] [W.HasTwoOutOfThreeProperty]
    (hI : I.rlp ≤ W) (s : SmithIndex W I hW) :
    (I.rlp.llp ⊓ W) (bekeInterpolationData W I hW s).j := by
  let d := bekeInterpolationData W I hW s
  refine ⟨d.hi, ?_⟩
  apply W.of_postcomp d.j d.q (hI _ d.hp)
  rw [d.fac]
  exact smithSolutionSet_le W I hW _ _ s.2.1.property

/-- Beke's Lemma 1.9: the solution-set condition supplies a small family of weak
cofibrations which is dense between `I` and `W`. -/
theorem exists_isSmall_isDenseBetween [IsLocallyPresentable.{w} C]
    (W I : MorphismProperty C) [I.IsSmall.{w}] [W.HasTwoOutOfThreeProperty]
    (hI : I.rlp ≤ W) (hW : SolutionSetConditionAt.{w} W I) :
    ∃ J : MorphismProperty C, J.IsSmall.{w} ∧
      J ≤ I.rlp.llp ⊓ W ∧ IsDenseBetween J I W := by
  let _ : HasSmallObjectArgument.{w} I := hasSmallObjectArgument_of_isLocallyPresentable I
  refine ⟨ofHoms (fun s : SmithIndex W I hW ↦ (bekeInterpolationData W I hW s).j),
    inferInstance, ?_, ?_⟩
  · rintro A B j ⟨s⟩
    exact bekeInterpolationData_mem W I hW hI s
  · intro A B i hi X Y f hf sq
    let ii : I.toSet := ⟨Arrow.mk i, hi⟩
    obtain ⟨P, Q, g, hg, a, b, hab⟩ := smithSolutionSet_factors W I hW ii f hf sq
    let s : SmithIndex W I hW := ⟨ii, ⟨Arrow.mk g, hg⟩, a⟩
    refine ⟨_, _, (bekeInterpolationData W I hW s).j, .mk s,
      bekeFirst W I hW s, bekeSecond W I hW s f b, ?_⟩
    exact (bekeFirst_comp_bekeSecond W I hW s f b).trans hab

end SmithConstruction

namespace CoproductSaturation

variable {α : Type w} [LinearOrder α] [SuccOrder α] [WellFoundedLT α] [OrderBot α]
variable {A B : α → C} (f : ∀ i, A i ⟶ B i) [HasCoproducts.{w} C]

/-- The value of a single-transition chain on the `i`th factor. -/
@[expose] def singleObj (i : α) (j : WithTop α) : C := if (i : WithTop α) < j then B i else A i

lemma singleObjTop (i : α) : singleObj (A := A) (B := B) i ⊤ = B i := by
  simp [singleObj]

@[simp]
lemma singleObjBot (i : α) : singleObj (A := A) (B := B) i ⊥ = A i := by
  simp [singleObj, not_lt_of_ge bot_le]

lemma singleObj_succ_of_ne (i k : α) (h : k ≠ i) :
    singleObj (A := A) (B := B) k (Order.succ (i : WithTop α)) =
      singleObj (A := A) (B := B) k (i : WithTop α) := by
  by_cases hki : (k : WithTop α) < (i : WithTop α)
  · have hks : (k : WithTop α) < Order.succ (i : WithTop α) :=
      hki.trans_le (Order.le_succ _)
    simp [singleObj, hki, hks]
  · have hks : ¬(k : WithTop α) < Order.succ (i : WithTop α) := by
      intro hk
      have hle : (k : WithTop α) ≤ (i : WithTop α) :=
        (Order.lt_succ_iff_of_not_isMax (by simp)).1 hk
      exact hki (lt_of_le_of_ne hle (by exact_mod_cast h))
    simp [singleObj, hki, hks]

include f

/-- The transition map on the `i`th factor. -/
def singleMap (i : α) {j k : WithTop α} (h : j ≤ k) :
    singleObj (A := A) (B := B) i j ⟶ singleObj (A := A) (B := B) i k := by
  dsimp [singleObj]
  split_ifs with h₁ h₂
  · exact 𝟙 _
  · exact (h₂ (h₁.trans_le h)).elim
  · exact f i
  · exact 𝟙 _

lemma singleMap_of_lt {i : α} {j k : WithTop α} (h₁ : (i : WithTop α) < j)
    (h₂ : (i : WithTop α) < k) (h : j ≤ k) :
    singleMap (A := A) (f := f) i h = eqToHom (by simp [singleObj, h₁, h₂]) := by
  simp [singleMap, singleObj, h₁, h₂]

lemma singleMap_transition {i : α} {j k : WithTop α} (h₁ : ¬(i : WithTop α) < j)
    (h₂ : (i : WithTop α) < k) (h : j ≤ k) :
    singleMap (A := A) (f := f) i h =
      eqToHom (if_neg h₁) ≫ f i ≫ eqToHom (if_pos h₂).symm := by
  simp [singleMap, singleObj, h₁, h₂]

lemma singleMap_of_not_lt {i : α} {j k : WithTop α} (h₁ : ¬(i : WithTop α) < j)
    (h₂ : ¬(i : WithTop α) < k) (h : j ≤ k) :
    singleMap (A := A) (f := f) i h = eqToHom (by simp [singleObj, h₁, h₂]) := by
  simp [singleMap, singleObj, h₁, h₂]

/-- On the `i`th factor, replace `A i` by `B i` immediately after stage `i`. -/
@[expose] def single (i : α) : WithTop α ⥤ C where
  obj := singleObj (B := B) i
  map φ := singleMap (f := f) i (leOfHom φ)
  map_id j := by
    by_cases h : (i : WithTop α) < j
    · rw [singleMap_of_lt (f := f) h h]
      simp
    · rw [singleMap_of_not_lt (f := f) h h]
      simp
  map_comp {j k l} φ ψ := by
    have h₁ := leOfHom φ
    have h₂ := leOfHom ψ
    by_cases hij : (i : WithTop α) < j
    · have hik := hij.trans_le h₁
      have hil := hik.trans_le h₂
      simp [singleMap, singleObj, hij, hik, hil]
    · by_cases hik : (i : WithTop α) < k
      · have hil := hik.trans_le h₂
        simp [singleMap, singleObj, hij, hik, hil]
      · by_cases hil : (i : WithTop α) < l
        · simp [singleMap, singleObj, hij, hik, hil]
        · simp [singleMap, singleObj, hij, hik, hil]

/-- The coproduct of the single-transition chains. -/
@[expose] def family : WithTop α ⥤ Discrete α ⥤ C where
  obj j := Discrete.functor fun i ↦ (single (f := f) i).obj j
  map φ := Discrete.natTrans fun ⟨i⟩ ↦ (single (f := f) i).map φ
  map_id j := by ext ⟨i⟩; simp
  map_comp φ ψ := by ext ⟨i⟩; simp

noncomputable local instance hasColimitSingle (j : WithTop α) :
    HasColimit (Discrete.functor fun i ↦ (single (f := f) i).obj j) :=
  inferInstanceAs (HasColimit ((family (f := f)).obj j))

/-- The transfinite chain of partial coproducts. -/
@[expose] noncomputable def chain : WithTop α ⥤ C := family (f := f) ⋙ colim

lemma chain_obj (j : WithTop α) :
    (chain (f := f)).obj j = ∐ fun i ↦ (single (f := f) i).obj j := (rfl)

/-- A single-transition chain is continuous at a limit before its transition. -/
noncomputable def singleIsColimitOfNotLt (i : α) (m : WithTop α) (hm : Order.IsSuccLimit m)
    (h : ¬(i : WithTop α) < m) :
    IsColimit ((Set.principalSegIio m).cocone (single (f := f) i)) := by
  let j₀ : Set.Iio m := ⟨⊥, Order.IsSuccLimit.bot_lt hm⟩
  let c := (Set.principalSegIio m).cocone (single (f := f) i)
  have hi₀ : ¬(i : WithTop α) < (j₀ : WithTop α) := by simp [j₀]
  haveI : IsIso (c.ι.app j₀) := by
    change IsIso (singleMap (f := f) i (show (⊥ : WithTop α) ≤ m from bot_le))
    rw [singleMap_of_not_lt (f := f) hi₀ h]
    infer_instance
  let desc (s : Cocone ((Set.principalSegIio m).monotone.functor ⋙ single (f := f) i)) :=
    inv (c.ι.app j₀) ≫ s.ι.app j₀
  have fac : ∀ (s : Cocone ((Set.principalSegIio m).monotone.functor ⋙ single (f := f) i))
      (j : Set.Iio m), c.ι.app j ≫ desc s = s.ι.app j := by
    intro s j
    have hj : (j₀ : WithTop α) ≤ (j : WithTop α) := bot_le
    let φ : j₀ ⟶ j := homOfLE hj
    have hjm : ¬(i : WithTop α) < (j : WithTop α) :=
      fun hij ↦ h (hij.trans j.property)
    haveI : IsIso (((Set.principalSegIio m).monotone.functor ⋙
        single (f := f) i).map φ) := by
      change IsIso (singleMap (f := f) i hj)
      rw [singleMap_of_not_lt (f := f) hi₀ hjm]
      infer_instance
    haveI : IsIso (c.ι.app j) := by
      change IsIso (singleMap (f := f) i (le_of_lt j.property))
      rw [singleMap_of_not_lt (f := f) hjm h]
      infer_instance
    have hs := s.w φ
    have hc := c.w φ
    dsimp [desc]
    simp only [← hs, ← hc, IsIso.inv_comp, Category.assoc, IsIso.hom_inv_id_assoc,
      IsIso.inv_hom_id_assoc]
  refine ⟨desc, fac, ?_⟩
  intro s z hz
  rw [← cancel_epi (c.ι.app j₀)]
  exact (hz j₀).trans (fac s j₀).symm

/-- A single-transition chain is continuous at a limit after its transition. -/
noncomputable def singleIsColimitOfLt (i : α) (m : WithTop α) (hm : Order.IsSuccLimit m)
    (h : (i : WithTop α) < m) :
    IsColimit ((Set.principalSegIio m).cocone (single (f := f) i)) := by
  let j₀ : Set.Iio m := ⟨Order.succ i, (Order.IsSuccLimit.succ_lt_iff hm).2 h⟩
  let c := (Set.principalSegIio m).cocone (single (f := f) i)
  have hi₀ : (i : WithTop α) < (j₀ : WithTop α) :=
    Order.lt_succ_of_not_isMax (by simp)
  haveI : IsIso (c.ι.app j₀) := by
    change IsIso (singleMap (f := f) i (le_of_lt j₀.property))
    rw [singleMap_of_lt (f := f) hi₀ h]
    infer_instance
  let desc (s : Cocone ((Set.principalSegIio m).monotone.functor ⋙ single (f := f) i)) :=
    inv (c.ι.app j₀) ≫ s.ι.app j₀
  have fac : ∀ (s : Cocone ((Set.principalSegIio m).monotone.functor ⋙ single (f := f) i))
      (j : Set.Iio m), c.ι.app j ≫ desc s = s.ι.app j := by
    intro s j
    rcases le_total j j₀ with hj | hj
    · let φ : j ⟶ j₀ := homOfLE hj
      have hs := s.w φ
      have hc := c.w φ
      dsimp [desc]
      rw [← hc]
      simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      exact hs
    · have hji : (i : WithTop α) < (j : WithTop α) := hi₀.trans_le hj
      let φ : j₀ ⟶ j := homOfLE hj
      haveI : IsIso (((Set.principalSegIio m).monotone.functor ⋙
          single (f := f) i).map φ) := by
        change IsIso (singleMap (f := f) i hj)
        rw [singleMap_of_lt (f := f) hi₀ hji]
        infer_instance
      haveI : IsIso (c.ι.app j) := by
        change IsIso (singleMap (f := f) i (le_of_lt j.property))
        rw [singleMap_of_lt (f := f) hji h]
        infer_instance
      have hs := s.w φ
      have hc := c.w φ
      dsimp [desc]
      simp only [← hs, ← hc, IsIso.inv_comp, Category.assoc, IsIso.hom_inv_id_assoc,
        IsIso.inv_hom_id_assoc]
  refine ⟨desc, fac, ?_⟩
  intro s z hz
  rw [← cancel_epi (c.ι.app j₀)]
  exact (hz j₀).trans (fac s j₀).symm

noncomputable instance (i : α) : (single (f := f) i).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨by
    by_cases h : (i : WithTop α) < m
    · exact singleIsColimitOfLt (f := f) i m hm h
    · exact singleIsColimitOfNotLt (f := f) i m hm h⟩

noncomputable instance : (family (f := f)).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨by
    apply evaluationJointlyReflectsColimits
    rintro ⟨i⟩
    exact (single (f := f) i).isColimitOfIsWellOrderContinuous m hm⟩

section

variable [HasIterationOfShape (WithTop α) C]

noncomputable instance : (chain (f := f)).IsWellOrderContinuous where
  nonempty_isColimit m hm :=
    ⟨isColimitOfPreserves colim ((family (f := f)).isColimitOfIsWellOrderContinuous m hm)⟩

/-- The partial coproduct at the bottom is the coproduct of the sources. -/
noncomputable def chainObjBotIso : (chain (f := f)).obj ⊥ ≅ ∐ A :=
  Sigma.mapIso (fun i ↦ eqToIso (singleObjBot (A := A) (B := B) i))

/-- The partial coproduct at the top is the coproduct of the targets. -/
noncomputable def chainObjTopIso : (chain (f := f)).obj ⊤ ≅ ∐ B :=
  Sigma.mapIso (fun i ↦ eqToIso (singleObjTop (A := A) (B := B) i))

/-- Inclusion of a source summand at the stage before its transition. -/
noncomputable def chainSourceι (i : α) :
    A i ⟶ colimit ((family (f := f)).obj (i : WithTop α)) :=
  eqToHom (show A i = ((family (f := f)).obj (i : WithTop α)).obj ⟨i⟩ by
    simp [family, single, singleObj]) ≫ colimit.ι ((family (f := f)).obj (i : WithTop α)) ⟨i⟩

/-- Inclusion of a target summand at the stage after its transition. -/
noncomputable def chainTargetι (i : α) :
    B i ⟶ colimit ((family (f := f)).obj (Order.succ (i : WithTop α))) :=
  eqToHom (show B i = ((family (f := f)).obj (Order.succ (i : WithTop α))).obj ⟨i⟩ by
    simp [family, single, singleObj]) ≫
    colimit.ι ((family (f := f)).obj (Order.succ (i : WithTop α))) ⟨i⟩

@[reassoc]
lemma chain_map_ι (i : α) :
    colimit.ι ((family (f := f)).obj (i : WithTop α)) ⟨i⟩ ≫
        colimMap ((family (f := f)).map (homOfLE (Order.le_succ (i : WithTop α)))) =
      (single (f := f) i).map (homOfLE (Order.le_succ (i : WithTop α))) ≫
        colimit.ι ((family (f := f)).obj (Order.succ (i : WithTop α))) ⟨i⟩ := by
  exact ι_colimMap ((family (f := f)).map (homOfLE (Order.le_succ (i : WithTop α)))) ⟨i⟩

/-- The source inclusion followed by the source transport back to `A i` is the identity. -/
lemma chainSourceι_toHom (i : α) :
    eqToHom (show A i = ((family (f := f)).obj (i : WithTop α)).obj ⟨i⟩ by
        simp [family, single, singleObj]) ≫
      eqToHom (show ((family (f := f)).obj (i : WithTop α)).obj ⟨i⟩ = A i by
        simp [family, single, singleObj]) = 𝟙 (A i) := by
  simp only [eqToHom_trans, eqToHom_refl]

/-- The square presenting a single transition as a pushout commutes. -/
@[reassoc]
lemma chain_step_comm (i : α) :
    f i ≫ chainTargetι (f := f) i = chainSourceι (f := f) i ≫
      colimMap ((family (f := f)).map (homOfLE (Order.le_succ (i : WithTop α)))) := by
  dsimp [chainTargetι, chainSourceι]
  simp only [Category.assoc]
  erw [chain_map_ι]
  dsimp only [family]
  simp only [single]
  erw [singleMap_transition (f := f) (by simp) (by simp)]
  erw [← Category.assoc]
  erw [eqToHom_trans]
  erw [eqToHom_refl]
  rw [Category.id_comp]

/-- Descent for the pushout presentation of a single-transition step. -/
noncomputable def chainTargetDesc (i : α) {Z : C} (x : B i ⟶ Z)
    (y : colimit ((family (f := f)).obj (i : WithTop α)) ⟶ Z) :
    colimit ((family (f := f)).obj (Order.succ (i : WithTop α))) ⟶ Z := by
  classical
  refine colimit.desc _ (Cofan.mk _ fun k ↦ ?_)
  by_cases h : k = i
  · exact eqToHom (by subst k; simp [single, singleObj]) ≫ x
  · exact eqToHom (singleObj_succ_of_ne (A := A) (B := B) i k h) ≫
      colimit.ι ((family (f := f)).obj (i : WithTop α)) ⟨k⟩ ≫ y

/-- The canonical cocone from partial coproducts to the coproduct of the targets. -/
noncomputable def chainTerminalIncl : chain (f := f) ⟶ (Functor.const (WithTop α)).obj (∐ B) where
  app j := (chain (f := f)).map (homOfLE le_top) ≫ chainObjTopIso (f := f).hom
  naturality {j k} φ := by
    dsimp
    simp only [← Category.assoc, ← (chain (f := f)).map_comp, Category.comp_id]
    rfl

@[reassoc]
lemma chainObjBotIso_inv_ι (i : α) :
    Sigma.ι A i ≫ (chainObjBotIso (f := f)).inv =
      eqToHom (by simp [chain, family, single, singleObj]) ≫
        colimit.ι ((family (f := f)).obj ⊥) ⟨i⟩ := by
  dsimp [chainObjBotIso, family]
  exact Sigma.ι_mapIso_inv _ i

@[reassoc]
lemma chainObjTopIso_hom_ι (i : α) :
    colimit.ι ((family (f := f)).obj ⊤) ⟨i⟩ ≫ (chainObjTopIso (f := f)).hom =
      eqToHom (by simp [chain, family, single, singleObj]) ≫ Sigma.ι B i := by
  dsimp [chainObjTopIso, family]
  exact Sigma.ι_mapIso_hom _ i

end

end CoproductSaturation

/-- The lifting closure of a small class is contained in any class which is closed under
retracts, pushouts, coproducts, and transfinite compositions. -/
lemma llp_rlp_le_of_le_of_isStable (J K : MorphismProperty C)
    [HasSmallObjectArgument.{w} J] [K.IsStableUnderRetracts]
    [K.IsStableUnderCobaseChange] [IsStableUnderCoproducts.{w} K]
    [K.IsStableUnderTransfiniteComposition.{w}] (h : J ≤ K) : J.rlp.llp ≤ K := by
  rw [J.llp_rlp_of_hasSmallObjectArgument, retracts_le_iff,
    transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
  exact h

/-- Data produced by Smith's construction.  The fibration formula is retained here so that
both public forms of the recognition theorem can be obtained without rebuilding the model
structure.  Compared with Smith's theorem, this intermediate result explicitly assumes the
still-unproved coproduct-stability proposition; that assumption must be eliminated from the
final recognition theorem. -/
theorem exists_smithModelData [IsLocallyPresentable.{w} C]
    (W I J : MorphismProperty C) [I.IsSmall.{w}] [J.IsSmall.{w}]
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [IsStableUnderCobaseChange (I.rlp.llp ⊓ W)]
    [IsStableUnderCoproducts.{w} (I.rlp.llp ⊓ W)]
    [(I.rlp.llp ⊓ W).IsStableUnderTransfiniteComposition.{w}]
    (hI : I.rlp ≤ W) (hJ : J ≤ I.rlp.llp ⊓ W) (hd : IsDenseBetween J I W) :
    ∃ M : ModelCategory C,
      @weakEquivalences _ _ M.categoryWithWeakEquivalences = W ∧
      @cofibrations _ _ M.categoryWithCofibrations = I.rlp.llp ∧
      @fibrations _ _ M.categoryWithFibrations = J.rlp ∧
      J.rlp.llp = I.rlp.llp ⊓ W := by
  let _ : HasSmallObjectArgument.{w} I := hasSmallObjectArgument_of_isLocallyPresentable I
  let _ : HasSmallObjectArgument.{w} J := hasSmallObjectArgument_of_isLocallyPresentable J
  have hJsat : J.rlp.llp ≤ I.rlp.llp ⊓ W := llp_rlp_le_of_le_of_isStable J _ hJ
  have hIrlp : I.rlp ≤ J.rlp := by
    have h := antitone_rlp (hJ.trans inf_le_left)
    simpa only [rlp_llp_rlp] using (h : I.rlp.llp.rlp ≤ J.rlp)
  have hI' : I.rlp ≤ W ⊓ J.rlp := fun _ _ _ hp ↦ ⟨hI _ hp, hIrlp _ hp⟩
  have hd' : W ⊓ J.rlp ≤ I.rlp := inf_rlp_le_rlp_of_isDenseBetween hd
  have hJsat' : J.rlp.llp ≤ W ⊓ I.rlp.llp := by simpa only [inf_comm] using hJsat
  have hrev : W ⊓ I.rlp.llp ≤ J.rlp.llp :=
    inf_llp_le_llp_of_inf_rlp_le_rlp W I J hJsat' hd'
  have heq : J.rlp.llp = I.rlp.llp ⊓ W :=
    le_antisymm hJsat ((inf_comm I.rlp.llp W).le.trans hrev)
  obtain ⟨M, hW, hC, hF, _⟩ := exists_modelCategory_of_generators W I J hJsat' hI' (.inr hd')
  exact ⟨M, hW, hC, hF, heq⟩

end CategoryTheory.MorphismProperty

