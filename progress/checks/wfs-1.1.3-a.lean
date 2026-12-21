/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Weak factorization systems

For a class of morphisms `T`, if every morphism factors as a morphism in `T.rlp.llp` followed by
one in `T.rlp`, then these two classes form a weak factorization system
(`CategoryTheory.MorphismProperty.isWeakFactorizationSystem_llp_rlp`).

A weak factorization system induces weak factorization systems on the opposite category, on over
and under categories, and on binary products of categories. We also identify the two classes
determined by a functorial factorization with the retracts of its left and right factorization
maps, and deduce that a functorial factorization realizes at most one weak factorization system.
-/

public section

universe v v₁ v₂ u u₁ u₂

namespace CategoryTheory.MorphismProperty

open CategoryTheory Category

variable {C : Type u} [Category.{v} C]

/-- If every morphism factors as a morphism in `T.rlp.llp` followed by one in `T.rlp`, then these
two classes form a weak factorization system. -/
lemma isWeakFactorizationSystem_llp_rlp (T : MorphismProperty C)
    [HasFactorization T.rlp.llp T.rlp] : IsWeakFactorizationSystem T.rlp.llp T.rlp :=
  { rlp := rlp_llp_rlp T, llp := rfl }

/-- The left class of a weak factorization system is stable under retracts. -/
lemma isStableUnderRetracts_left_of_wfs (L R : MorphismProperty C)
    [IsWeakFactorizationSystem L R] : L.IsStableUnderRetracts := by
  rw [← llp_eq_of_wfs L R]
  infer_instance

/-- The right class of a weak factorization system is stable under retracts. -/
lemma isStableUnderRetracts_right_of_wfs (L R : MorphismProperty C)
    [IsWeakFactorizationSystem L R] : R.IsStableUnderRetracts := by
  rw [← rlp_eq_of_wfs L R]
  infer_instance

/-- Factorizations lift to an over category by using the second factor to define the structural
map of the intermediate object. -/
instance hasFactorization_over (L R : MorphismProperty C) (X : C) [HasFactorization L R] :
    HasFactorization (L.over (X := X)) (R.over (X := X)) where
  nonempty_mapFactorizationData {A B} f := by
    let h := factorizationData L R f.left
    exact ⟨{
      Z := CategoryTheory.Over.mk (h.p ≫ B.hom)
      i := CategoryTheory.Over.homMk h.i (by
        dsimp
        rw [← Category.assoc, h.fac, CategoryTheory.Over.w f])
      p := CategoryTheory.Over.homMk h.p
      fac := CategoryTheory.Over.OverMorphism.ext h.fac
      hi := h.hi
      hp := h.hp }⟩

/-- Factorizations lift to an under category by using the first factor to define the structural
map of the intermediate object. -/
instance hasFactorization_under (L R : MorphismProperty C) (X : C) [HasFactorization L R] :
    HasFactorization (L.under (X := X)) (R.under (X := X)) where
  nonempty_mapFactorizationData {A B} f := by
    let h := factorizationData L R f.right
    exact ⟨{
      Z := CategoryTheory.Under.mk (A.hom ≫ h.i)
      i := CategoryTheory.Under.homMk h.i
      p := CategoryTheory.Under.homMk h.p (by
        dsimp
        rw [Category.assoc, h.fac, CategoryTheory.Under.w f])
      fac := CategoryTheory.Under.UnderMorphism.ext h.fac
      hi := h.hi
      hp := h.hp }⟩

variable {D : Type u₁} [Category.{v₁} D]

/-- Factorizations in two categories give a componentwise factorization in their product. -/
instance hasFactorization_prod (L₁ R₁ : MorphismProperty C) (L₂ R₂ : MorphismProperty D)
    [HasFactorization L₁ R₁] [HasFactorization L₂ R₂] :
    HasFactorization (L₁.prod L₂) (R₁.prod R₂) where
  nonempty_mapFactorizationData {A B} f := by
    let h₁ := factorizationData L₁ R₁ f.1
    let h₂ := factorizationData L₂ R₂ f.2
    exact ⟨{
      Z := (h₁.Z, h₂.Z)
      i := (h₁.i, h₂.i)
      p := (h₁.p, h₂.p)
      fac := Prod.hom_ext h₁.fac h₂.fac
      hi := ⟨h₁.hi, h₂.hi⟩
      hp := ⟨h₁.hp, h₂.hp⟩ }⟩

/-- Componentwise morphism properties on a product are stable under retracts. -/
instance prod_isStableUnderRetracts (P₁ : MorphismProperty C) (P₂ : MorphismProperty D)
    [P₁.IsStableUnderRetracts] [P₂.IsStableUnderRetracts] :
    (P₁.prod P₂).IsStableUnderRetracts where
  of_retract h hg :=
    ⟨P₁.of_retract (h.map (Prod.fst C D)) hg.1,
      P₂.of_retract (h.map (Prod.snd C D)) hg.2⟩

/-- The property induced on an over category is stable under retracts. -/
instance over_isStableUnderRetracts (P : MorphismProperty C) (X : C)
    [P.IsStableUnderRetracts] : (P.over (X := X)).IsStableUnderRetracts := by
  rw [P.over_eq_inverseImage X]
  infer_instance

/-- The property induced on an under category is stable under retracts. -/
instance under_isStableUnderRetracts (P : MorphismProperty C) (X : C)
    [P.IsStableUnderRetracts] : (P.under (X := X)).IsStableUnderRetracts := by
  rw [P.under_eq_inverseImage X]
  infer_instance

/-- The lifting property in an over category is detected by the underlying square. -/
lemma hasLiftingProperty_over (L R : MorphismProperty C) [IsWeakFactorizationSystem L R]
    {Z : C} {A B X Y : CategoryTheory.Over Z} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : L i.left) (hp : R p.left) : HasLiftingProperty i p := by
  have := hasLiftingProperty_of_wfs (W₁ := L) (W₂ := R) i.left p.left hi hp
  refine ⟨fun {f g} sq => ?_⟩
  let sq' : CommSq f.left i.left p.left g.left :=
    ⟨congrArg (fun k : A ⟶ Y => k.left) sq.w⟩
  exact CommSq.HasLift.mk'
    { l := CategoryTheory.Over.homMk sq'.lift (by
        rw [← CategoryTheory.Over.w p, ← Category.assoc, sq'.fac_right,
          CategoryTheory.Over.w g])
      fac_left := CategoryTheory.Over.OverMorphism.ext sq'.fac_left
      fac_right := CategoryTheory.Over.OverMorphism.ext sq'.fac_right }

/-- The lifting property in an under category is detected by the underlying square. -/
lemma hasLiftingProperty_under (L R : MorphismProperty C) [IsWeakFactorizationSystem L R]
    {Z : C} {A B X Y : CategoryTheory.Under Z} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : L i.right) (hp : R p.right) : HasLiftingProperty i p := by
  have := hasLiftingProperty_of_wfs (W₁ := L) (W₂ := R) i.right p.right hi hp
  refine ⟨fun {f g} sq => ?_⟩
  let sq' : CommSq f.right i.right p.right g.right :=
    ⟨congrArg (fun k : A ⟶ Y => k.right) sq.w⟩
  exact CommSq.HasLift.mk'
    { l := CategoryTheory.Under.homMk sq'.lift (by
        rw [← CategoryTheory.Under.w i, Category.assoc, sq'.fac_left, CategoryTheory.Under.w f])
      fac_left := CategoryTheory.Under.UnderMorphism.ext sq'.fac_left
      fac_right := CategoryTheory.Under.UnderMorphism.ext sq'.fac_right }

/-- A pair of lifting problems in a product category is solved by the pair of component lifts. -/
lemma hasLiftingProperty_prod (L₁ R₁ : MorphismProperty C) (L₂ R₂ : MorphismProperty D)
    [IsWeakFactorizationSystem L₁ R₁] [IsWeakFactorizationSystem L₂ R₂]
    {A B X Y : C × D} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : (L₁.prod L₂) i) (hp : (R₁.prod R₂) p) : HasLiftingProperty i p := by
  have := hasLiftingProperty_of_wfs (W₁ := L₁) (W₂ := R₁) i.1 p.1 hi.1 hp.1
  have := hasLiftingProperty_of_wfs (W₁ := L₂) (W₂ := R₂) i.2 p.2 hi.2 hp.2
  refine ⟨fun {f g} sq => ?_⟩
  let sq₁ : CommSq f.1 i.1 p.1 g.1 := ⟨congrArg _root_.Prod.fst sq.w⟩
  let sq₂ : CommSq f.2 i.2 p.2 g.2 := ⟨congrArg _root_.Prod.snd sq.w⟩
  exact CommSq.HasLift.mk'
    { l := (sq₁.lift, sq₂.lift)
      fac_left := Prod.hom_ext sq₁.fac_left sq₂.fac_left
      fac_right := Prod.hom_ext sq₁.fac_right sq₂.fac_right }

/-- The opposite of a weak factorization system, with the two classes reversed. -/
lemma isWeakFactorizationSystem_op (L R : MorphismProperty C)
    [IsWeakFactorizationSystem L R] : IsWeakFactorizationSystem R.op L.op := by
  have := isStableUnderRetracts_left_of_wfs L R
  have := isStableUnderRetracts_right_of_wfs L R
  apply IsWeakFactorizationSystem.mk'
  intro A B X Y i p hi hp
  exact (hasLiftingProperty_of_wfs (W₁ := L) (W₂ := R) p.unop i.unop hp hi).op

/-- The weak factorization system induced on an over category. -/
lemma isWeakFactorizationSystem_over (L R : MorphismProperty C) (X : C)
    [IsWeakFactorizationSystem L R] :
    IsWeakFactorizationSystem (L.over (X := X)) (R.over (X := X)) := by
  have := isStableUnderRetracts_left_of_wfs L R
  have := isStableUnderRetracts_right_of_wfs L R
  apply IsWeakFactorizationSystem.mk'
  intro A B X' Y i p hi hp
  exact hasLiftingProperty_over L R i p hi hp

/-- The weak factorization system induced on an under category. -/
lemma isWeakFactorizationSystem_under (L R : MorphismProperty C) (X : C)
    [IsWeakFactorizationSystem L R] :
    IsWeakFactorizationSystem (L.under (X := X)) (R.under (X := X)) := by
  have := isStableUnderRetracts_left_of_wfs L R
  have := isStableUnderRetracts_right_of_wfs L R
  apply IsWeakFactorizationSystem.mk'
  intro A B X' Y i p hi hp
  exact hasLiftingProperty_under L R i p hi hp

/-- The componentwise weak factorization system on a binary product of categories. -/
lemma isWeakFactorizationSystem_prod (L₁ R₁ : MorphismProperty C)
    {D : Type u₂} [Category.{v₂} D] (L₂ R₂ : MorphismProperty D)
    [IsWeakFactorizationSystem L₁ R₁] [IsWeakFactorizationSystem L₂ R₂] :
    IsWeakFactorizationSystem (L₁.prod L₂) (R₁.prod R₂) := by
  have := isStableUnderRetracts_left_of_wfs L₁ R₁
  have := isStableUnderRetracts_right_of_wfs L₁ R₁
  have := isStableUnderRetracts_left_of_wfs L₂ R₂
  have := isStableUnderRetracts_right_of_wfs L₂ R₂
  apply IsWeakFactorizationSystem.mk'
  intro A B X Y i p hi hp
  exact hasLiftingProperty_prod L₁ R₁ L₂ R₂ i p hi hp

namespace FunctorialFactorizationData

variable {L R : MorphismProperty C}

/-- The strict range of the left maps of a functorial factorization. -/
def leftMaps (data : FunctorialFactorizationData L R) : MorphismProperty C :=
  ofHoms (fun f : CategoryTheory.Arrow C => data.i.app f)

/-- The strict range of the right maps of a functorial factorization. -/
def rightMaps (data : FunctorialFactorizationData L R) : MorphismProperty C :=
  ofHoms (fun f : CategoryTheory.Arrow C => data.p.app f)

/-- Every strict left factorization map lies in the left class. -/
lemma leftMaps_le (data : FunctorialFactorizationData L R) : data.leftMaps ≤ L := by
  rw [leftMaps, ofHoms_le_iff]
  exact data.hi

/-- Every strict right factorization map lies in the right class. -/
lemma rightMaps_le (data : FunctorialFactorizationData L R) : data.rightMaps ≤ R := by
  rw [rightMaps, ofHoms_le_iff]
  exact data.hp

/-- The left class of a weak factorization system realized by a functorial factorization is the
class of retracts of its left factorization maps. -/
lemma left_eq_retracts_leftMaps (data : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] : L = data.leftMaps.retracts := by
  have := isStableUnderRetracts_left_of_wfs L R
  apply le_antisymm
  · intro X Y f hf
    have : HasLiftingProperty f (data.p.app (CategoryTheory.Arrow.mk f)) :=
      hasLiftingProperty_of_wfs (W₁ := L) (W₂ := R) f _ hf (data.hp _)
    exact ⟨_, _, data.i.app (CategoryTheory.Arrow.mk f),
      RetractArrow.ofLeftLiftingProperty
        (data.fac_app (f := CategoryTheory.Arrow.mk f)), ofHoms.mk _⟩
  · exact retracts_le_iff.mpr data.leftMaps_le

/-- The right class of a weak factorization system realized by a functorial factorization is the
class of retracts of its right factorization maps. -/
lemma right_eq_retracts_rightMaps (data : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] : R = data.rightMaps.retracts := by
  have := isStableUnderRetracts_right_of_wfs L R
  apply le_antisymm
  · intro X Y f hf
    have : HasLiftingProperty (data.i.app (CategoryTheory.Arrow.mk f)) f :=
      hasLiftingProperty_of_wfs (W₁ := L) (W₂ := R) _ f (data.hi _) hf
    exact ⟨_, _, data.p.app (CategoryTheory.Arrow.mk f),
      RetractArrow.ofRightLiftingProperty
        (data.fac_app (f := CategoryTheory.Arrow.mk f)), ofHoms.mk _⟩
  · exact retracts_le_iff.mpr data.rightMaps_le

/-- A raw functorial factorization `data` realizes `(L, R)` when its left and right maps lie in
`L` and `R`, respectively. The raw data uses `⊤` only to leave these two membership conditions
unconstrained. -/
def Realizes (data : FunctorialFactorizationData (⊤ : MorphismProperty C) ⊤)
    (L R : MorphismProperty C) : Prop :=
  (∀ f, L (data.i.app f)) ∧ (∀ f, R (data.p.app f))

/-- Equip raw functorial factorization data with the classes that it realizes. -/
def toRealizedData (data : FunctorialFactorizationData (⊤ : MorphismProperty C) ⊤)
    {L R : MorphismProperty C} (h : data.Realizes L R) : FunctorialFactorizationData L R where
  Z := data.Z
  i := data.i
  p := data.p
  fac := data.fac
  hi := h.1
  hp := h.2

/-- The left class realized by raw functorial factorization data is the retract closure of
its strict left range. -/
lemma left_eq_retracts_leftMaps_of_realizes
    (data : FunctorialFactorizationData (⊤ : MorphismProperty C) ⊤) {L R : MorphismProperty C}
    [IsWeakFactorizationSystem L R] (h : data.Realizes L R) :
    L = (ofHoms (fun f : CategoryTheory.Arrow C => data.i.app f)).retracts :=
  (data.toRealizedData h).left_eq_retracts_leftMaps

/-- The right class realized by raw functorial factorization data is the retract closure of
its strict right range. -/
lemma right_eq_retracts_rightMaps_of_realizes
    (data : FunctorialFactorizationData (⊤ : MorphismProperty C) ⊤) {L R : MorphismProperty C}
    [IsWeakFactorizationSystem L R] (h : data.Realizes L R) :
    R = (ofHoms (fun f : CategoryTheory.Arrow C => data.p.app f)).retracts :=
  (data.toRealizedData h).right_eq_retracts_rightMaps

/-- A functorial factorization realizes at most one weak factorization system. -/
lemma realizes_unique (data : FunctorialFactorizationData (⊤ : MorphismProperty C) ⊤)
    {L R L' R' : MorphismProperty C}
    [IsWeakFactorizationSystem L R] [IsWeakFactorizationSystem L' R']
    (h : data.Realizes L R) (h' : data.Realizes L' R') : L = L' ∧ R = R' := by
  constructor
  · exact (left_eq_retracts_leftMaps_of_realizes data h).trans
      (left_eq_retracts_leftMaps_of_realizes data h').symm
  · exact (right_eq_retracts_rightMaps_of_realizes data h).trans
      (right_eq_retracts_rightMaps_of_realizes data h').symm

end FunctorialFactorizationData

end CategoryTheory.MorphismProperty
