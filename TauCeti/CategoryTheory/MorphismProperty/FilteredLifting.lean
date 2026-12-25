/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.FilteredSubsetPresentation
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Filtered exhaustion of right-lifting maps

A right-lifting map, presented by presentable arrows over a filtered poset, has a further
filtered presentation whose stages satisfy the same lifting property. The construction chooses
a common stage for all lifting problems against the small generating class, then restricts to
closed filtered subsets. This is Simpson's Lemma 9.9.1, with explicit cardinal and smallness
bounds for the lifting-square index types.
-/

public section

open CategoryTheory Limits Cardinal

universe w v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- A lifting problem from a member of `I` to an arrow `g`. -/
structure LiftingSquare (I : MorphismProperty C) (g : Arrow C) where
  /-- The generating arrow. -/
  i : I.toSet
  /-- The commutative square. -/
  square : Arrow.mk i.val.hom ⟶ g

namespace LiftingSquare

variable {I : MorphismProperty C} {g : Arrow C}

/-- The generating arrow underlying a lifting square. -/
abbrev generator (s : LiftingSquare I g) := s.i.val.hom

/-- Membership of the generating arrow in `I`. -/
lemma generator_mem (s : LiftingSquare I g) : I s.generator := s.i.property

end LiftingSquare

/-- Lifting squares inject into generator-indexed pairs of horizontal maps, so their cardinality
is bounded by the generator bound and the bounds for the two hom-types. -/
lemma hasCardinalLT_liftingSquare {I : MorphismProperty C} {g : Arrow C} {κ : Cardinal.{w}}
    [Fact κ.IsRegular] (hI : I.HasCardinalLT κ)
    (hHom : ∀ i : I.toSet,
      HasCardinalLT (i.val.left ⟶ g.left) κ ∧ HasCardinalLT (i.val.right ⟶ g.right) κ) :
    HasCardinalLT (LiftingSquare I g) κ := by
  refine (hasCardinalLT_sigma (fun i : I.toSet ↦
    (i.val.left ⟶ g.left) × (i.val.right ⟶ g.right)) κ hI
      (fun i ↦ hasCardinalLT_prod (Fact.out : κ.IsRegular).aleph0_le
        (hHom i).1 (hHom i).2)).of_injective
    (fun s ↦ ⟨s.i, s.square.left, s.square.right⟩) ?_
  rintro ⟨i, s⟩ ⟨i', s'⟩ h
  simp only [Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  have h' : (s.left, s.right) = (s'.left, s'.right) := eq_of_heq h
  have hl : s.left = s'.left := congrArg (fun q : (i.val.left ⟶ g.left) ×
    (i.val.right ⟶ g.right) ↦ q.1) h'
  have hr : s.right = s'.right := congrArg (fun q : (i.val.left ⟶ g.left) ×
    (i.val.right ⟶ g.right) ↦ q.2) h'
  have hs : s = s' := Arrow.hom_ext _ _ hl hr
  rw [hs]

/-- Simpson's exponential hom bound and generator bound imply the required smallness of the
lifting-square type. -/
lemma hasCardinalLT_liftingSquare_of_power_le {I : MorphismProperty C} {g : Arrow C}
    {κ₁ κ₂ : Cardinal.{w}} [Fact κ₂.IsRegular] (hI : I.HasCardinalLT κ₂)
    (hpow : κ₂ ^ κ₁ ≤ κ₂)
    (hHom : ∀ i : I.toSet, HasCardinalLT (i.val.left ⟶ g.left) (κ₂ ^ κ₁) ∧
      HasCardinalLT (i.val.right ⟶ g.right) (κ₂ ^ κ₁)) :
    HasCardinalLT (LiftingSquare I g) κ₂ := by
  apply hasCardinalLT_liftingSquare hI
  intro i
  exact ⟨(hHom i).1.of_le hpow, (hHom i).2.of_le hpow⟩

variable {I : MorphismProperty C} {J : Type w} [PartialOrder J]
variable {κ₁ κ₂ : Cardinal.{w}} [Fact κ₁.IsRegular] [Fact κ₂.IsRegular]
variable {X : Arrow C} (p : ColimitPresentation J X)

/-- A stage and diagonal solving a lifting square after refinement. -/
structure LiftRefinement (s : LiftingSquare I (p.diag.obj j)) where
  /-- The refined stage. -/
  stage : J
  /-- The map from the original stage. -/
  map : j ⟶ stage
  /-- The diagonal at the refined stage. -/
  lift : s.i.val.right ⟶ (p.diag.obj stage).left
  /-- The upper-left triangle commutes. -/
  fac_left : s.i.val.hom ≫ lift = s.square.left ≫
    (p.diag ⋙ Arrow.leftFunc).map map
  /-- The lower-right triangle commutes. -/
  fac_right : lift ≫ (p.diag.obj stage).hom = s.square.right ≫
    (p.diag ⋙ Arrow.rightFunc).map map

section

variable [IsCardinalFiltered J κ₂] [HasCardinalFilteredColimits C κ₂]
variable [∀ i : I.toSet, IsCardinalPresentable i.val.left κ₁]
variable [∀ i : I.toSet, IsCardinalPresentable i.val.right κ₁]
variable (h : SharplyLT κ₁ κ₂) (hf : I.rlp X.hom)

include h in
/-- A lift which already factors through a stage can be refined to a coherent diagonal. -/
lemma exists_liftRefinement_of_lift_above (s : LiftingSquare I (p.diag.obj j))
    (l : Arrow.LiftStruct (s.square ≫ p.ι.app j)) {k₀ : J}
    (d : s.i.val.right ⟶ (p.diag.obj k₀).left)
    (hd : d ≫ (p.ι.app k₀).left = l.l) : Nonempty (LiftRefinement p s) := by
  let _ (i : I.toSet) : IsCardinalPresentable i.val.left κ₂ := isCardinalPresentable_of_le _ h.le
  let _ (i : I.toSet) : IsCardinalPresentable i.val.right κ₂ := isCardinalPresentable_of_le _ h.le
  let _ : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ₂ J
  let X' : ColimitPresentation J (Arrow.leftFunc.obj X) :=
    { diag := p.diag ⋙ Arrow.leftFunc
      ι :=
        { app j := (p.ι.app j).left
          naturality _ _ f := congrArg (fun q ↦ q.left) (p.ι.naturality f) }
      isColimit := (isColimitOfPreserves Arrow.leftFunc p.isColimit).ofIsoColimit
        (Cocone.ext (Iso.refl _) (fun j => by dsimp; apply Category.comp_id)) }
  let Y' : ColimitPresentation J (Arrow.rightFunc.obj X) :=
    { diag := p.diag ⋙ Arrow.rightFunc
      ι :=
        { app j := (p.ι.app j).right
          naturality _ _ f := congrArg (fun q ↦ q.right) (p.ι.naturality f) }
      isColimit := (isColimitOfPreserves Arrow.rightFunc p.isColimit).ofIsoColimit
        (Cocone.ext (Iso.refl _) (fun j => by dsimp; apply Category.comp_id)) }
  have hL : (s.i.val.hom ≫ d) ≫ X'.ι.app k₀ = s.square.left ≫ X'.ι.app j := by
    dsimp [X']; rw [Category.assoc, hd]; exact l.fac_left
  obtain ⟨k₁, b, c, hL'⟩ := IsCardinalPresentable.exists_eq_of_isColimit κ₂
    X'.isColimit (s.i.val.hom ≫ d) s.square.left hL
  have hb : (p.diag ⋙ Arrow.rightFunc).map b ≫ Y'.ι.app k₁ = Y'.ι.app k₀ := Y'.w b
  have hc : (p.diag ⋙ Arrow.rightFunc).map c ≫ Y'.ι.app k₁ = Y'.ι.app j := Y'.w c
  have hR : (d ≫ (p.diag.obj k₀).hom ≫ (p.diag ⋙ Arrow.rightFunc).map b) ≫ Y'.ι.app k₁ =
      (s.square.right ≫ (p.diag ⋙ Arrow.rightFunc).map c) ≫ Y'.ι.app k₁ := by
    simp only [Category.assoc, hb, hc]
    dsimp [Y']
    rw [← (p.ι.app k₀).w, ← Category.assoc, hd]
    simpa using l.fac_right
  obtain ⟨k₂, e, hR'⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ₂
    Y'.isColimit _ _ hR
  have hL'' := congrArg (fun q ↦ q ≫ (p.diag ⋙ Arrow.leftFunc).map e) hL'
  exact ⟨{
    stage := k₂
    map := c ≫ e
    lift := d ≫ (p.diag ⋙ Arrow.leftFunc).map (b ≫ e)
    fac_left := by simpa only [Functor.map_comp, Category.assoc] using hL''
    fac_right := by rw [Functor.map_comp, Functor.map_comp]; cat_disch }⟩

include h hf in
/-- Every lifting square has a diagonal at a sufficiently large stage. -/
lemma exists_liftRefinement (s : LiftingSquare I (p.diag.obj j)) :
    Nonempty (LiftRefinement p s) := by
  let _ (i : I.toSet) : IsCardinalPresentable i.val.right κ₂ := isCardinalPresentable_of_le _ h.le
  let _ : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ₂ J
  let X' : ColimitPresentation J (Arrow.leftFunc.obj X) :=
    { diag := p.diag ⋙ Arrow.leftFunc
      ι :=
        { app j := (p.ι.app j).left
          naturality _ _ f := congrArg (fun q ↦ q.left) (p.ι.naturality f) }
      isColimit := (isColimitOfPreserves Arrow.leftFunc p.isColimit).ofIsoColimit
        (Cocone.ext (Iso.refl _) (fun j => by dsimp; apply Category.comp_id)) }
  let _ : IsCardinalPresentable (Arrow.mk s.generator).right κ₂ :=
    inferInstanceAs (IsCardinalPresentable s.i.val.right κ₂)
  obtain ⟨l⟩ := (Arrow.hasLiftingProperty_iff _ _).1 (hf _ s.generator_mem)
    (s.square ≫ p.ι.app j)
  obtain ⟨k₀, _a, d, hd⟩ := IsCardinalPresentable.exists_hom_above_of_isColimit κ₂
    X'.isColimit l.l j
  have hd' : d ≫ (p.ι.app k₀).left = l.l := hd
  exact exists_liftRefinement_of_lift_above p h s l d hd'


end

section NextLift

variable [IsCardinalFiltered J κ₂] [HasCardinalFilteredColimits C κ₂]
variable [∀ i : I.toSet, IsCardinalPresentable i.val.left κ₁]
variable [∀ i : I.toSet, IsCardinalPresentable i.val.right κ₁]
variable (h : SharplyLT κ₁ κ₂) (hf : I.rlp X.hom)

include h hf in
/-- A chosen refinement of each lifting square. -/
noncomputable def refinement (s : LiftingSquare I (p.diag.obj j)) : LiftRefinement p s :=
  (exists_liftRefinement p h hf s).some

variable (hSq : ∀ j, HasCardinalLT (LiftingSquare I (p.diag.obj j)) κ₂)

include h hf hSq in
/-- A common stage dominating the refinements of all lifting squares at `j`. -/
noncomputable abbrev nextLift (j : J) : J :=
  IsCardinalFiltered.max (fun s : LiftingSquare I (p.diag.obj j) ↦ (refinement p h hf s).stage)
    (hSq j)

include h hf hSq in
/-- The refinement of `s` at the common stage `nextLift j`. -/
noncomputable def nextLiftRefinement (s : LiftingSquare I (p.diag.obj j)) :
    LiftRefinement p s := by
  let r := refinement p h hf s
  let a := IsCardinalFiltered.toMax
    (fun s : LiftingSquare I (p.diag.obj j) ↦ (refinement p h hf s).stage) (hSq j) s
  exact {
    stage := nextLift p h hf hSq j
    map := r.map ≫ a
    lift := r.lift ≫ (p.diag ⋙ Arrow.leftFunc).map a
    fac_left := by
      simpa only [← Functor.map_comp, Category.assoc] using
        congrArg (fun q ↦ q ≫ (p.diag ⋙ Arrow.leftFunc).map a) r.fac_left
    fac_right := by
      simp only [nextLift]
      change (r.lift ≫ (p.diag.map a).left) ≫ (p.diag.obj _).hom =
        s.square.right ≫ (p.diag.map (r.map ≫ a)).right
      rw [Category.assoc, (p.diag.map a).w, ← Category.assoc, r.fac_right]
      simp only [Functor.map_comp, Category.assoc]
      rfl
  }

end NextLift

section RlpPresentation

variable [IsCardinalFiltered J κ₂] [IsCardinalAccessibleCategory C κ₁]
variable [HasCardinalFilteredColimits C κ₂]
variable [∀ i : I.toSet, IsCardinalPresentable i.val.left κ₁]
variable [∀ i : I.toSet, IsCardinalPresentable i.val.right κ₁]
variable (h : SharplyLT κ₁ κ₂) (hf : I.rlp X.hom)
variable (hSq : ∀ j, HasCardinalLT (LiftingSquare I (p.diag.obj j)) κ₂)

omit [IsCardinalAccessibleCategory C κ₁] in
include h hf hSq in
/-- The bounded filtered subsets closed under `nextLift` form a `κ₂`-filtered index. -/
lemma isCardinalFiltered_rlpIndex :
    IsCardinalFiltered (Subtype (FilteredSubsetPresentation.ClosedSubset
      (κ₁ := κ₁) (κ₂ := κ₂) (nextLift p h hf hSq))) κ₂ :=
  FilteredSubsetPresentation.isCardinalFiltered_closedSubset h _

include h hf hSq in
/-- Every stage of the closed filtered presentation satisfies the original right-lifting
property. This is Simpson's Lemma 9.9.1. -/
lemma rlp_closedPresentation (A : Subtype (FilteredSubsetPresentation.ClosedSubset
    (κ₁ := κ₁) (κ₂ := κ₂) (nextLift p h hf hSq))) :
    I.rlp ((FilteredSubsetPresentation.closedPresentation p h
      (nextLift p h hf hSq)).diag.obj A).hom := by
  intro U V i hi
  let _ : IsCardinalPresentable (Arrow.mk i).left κ₁ :=
    inferInstanceAs (IsCardinalPresentable (⟨Arrow.mk i, hi⟩ : I.toSet).val.left κ₁)
  let _ : IsCardinalPresentable (Arrow.mk i).right κ₁ :=
    inferInstanceAs (IsCardinalPresentable (⟨Arrow.mk i, hi⟩ : I.toSet).val.right κ₁)
  let q := FilteredSubsetPresentation.inclusion (κ₁ := κ₁) (κ₂ := κ₂)
    (nextLift p h hf hSq) |>.obj A
  let D := q.val.subtypeVal_monotone.functor ⋙ p.diag
  change HasLiftingProperty i (FilteredSubsetPresentation.colimit p q).hom
  rw [Arrow.hasLiftingProperty_iff]
  intro sq
  let _ : IsCardinalFiltered q.val κ₁ := q.prop.1
  let _ : HasColimitsOfShape q.val C :=
    HasCardinalFilteredColimits.hasColimitsOfShape C κ₁ q.val
  have hcX := isColimitOfPreserves Arrow.leftFunc (colimit.isColimit D)
  have hcY := isColimitOfPreserves Arrow.rightFunc (colimit.isColimit D)
  have hn : ∀ j, ((Arrow.leftFunc).mapCocone (colimit.cocone D)).ι.app j ≫
      (FilteredSubsetPresentation.colimit p q).hom = (D.obj j).hom ≫
        ((Arrow.rightFunc).mapCocone (colimit.cocone D)).ι.app j := by
    intro j
    exact (colimit.ι D j).w
  obtain ⟨j, l, r, hl, hr, sqj⟩ := IsCardinalPresentable.exists_commSq_of_isColimit κ₁
    (Functor.whiskerLeft D Arrow.leftToRight) hcX hcY _ hn (CommSq.of_arrow sq)
  let s : LiftingSquare I (p.diag.obj j.val) :=
    ⟨⟨Arrow.mk i, hi⟩, Arrow.homMk l r sqj.w.symm⟩
  let d := nextLiftRefinement p h hf hSq s
  have hk : d.stage ∈ A.val := A.prop.closed j.val j.property
  have hw := colimit.w D (homOfLE (leOfHom d.map) : j ⟶ (⟨d.stage, hk⟩ : q.val))
  have hwl : (p.diag ⋙ Arrow.leftFunc).map d.map ≫ (colimit.ι D ⟨d.stage, hk⟩).left =
      (colimit.ι D j).left := congrArg (fun q ↦ q.left) hw
  have hwr : (p.diag ⋙ Arrow.rightFunc).map d.map ≫ (colimit.ι D ⟨d.stage, hk⟩).right =
      (colimit.ι D j).right := congrArg (fun q ↦ q.right) hw
  exact ⟨{
    l := d.lift ≫ (colimit.ι D ⟨d.stage, hk⟩).left
    fac_left := by
      rw [← Category.assoc, d.fac_left, Category.assoc, hwl]
      exact hl
    fac_right := by
      change (d.lift ≫ (colimit.ι D ⟨d.stage, hk⟩).left) ≫ (colimit D).hom = sq.right
      rw [Category.assoc, (colimit.ι D ⟨d.stage, hk⟩).w, ← Category.assoc]
      change (d.lift ≫ (p.diag.obj d.stage).hom) ≫ (colimit.ι D ⟨d.stage, hk⟩).right =
        sq.right
      rw [d.fac_right, Category.assoc, hwr]
      exact hr }⟩

/-- Stages of the right-lifting presentation are `κ₂`-presentable if the input stages are. -/
lemma isCardinalPresentable_rlp_closedPresentation
    [∀ j, IsCardinalPresentable (p.diag.obj j) κ₂]
    (A : Subtype (FilteredSubsetPresentation.ClosedSubset (κ₁ := κ₁) (κ₂ := κ₂)
      (nextLift p h hf hSq))) :
    IsCardinalPresentable
      ((FilteredSubsetPresentation.closedPresentation p h (nextLift p h hf hSq)).diag.obj A) κ₂ :=
  FilteredSubsetPresentation.isCardinalPresentable_closedPresentation p h _ A

end RlpPresentation

/-- The right-lifting filtered presentation, with Simpson's lifting-square smallness derived
from exponential hom bounds rather than assumed as a separate hypothesis. -/
lemma exists_rlp_closedPresentation_of_power_le {ν : Cardinal.{w}}
    [IsCardinalFiltered J κ₂] [IsCardinalAccessibleCategory C κ₁]
    [HasCardinalFilteredColimits C κ₂]
    [∀ i : I.toSet, IsCardinalPresentable i.val.left κ₁]
    [∀ i : I.toSet, IsCardinalPresentable i.val.right κ₁]
    [∀ j, IsCardinalPresentable (p.diag.obj j) κ₂]
    (h : SharplyLT κ₁ κ₂) (hf : I.rlp X.hom) (hI : I.HasCardinalLT κ₂)
    (hpow : κ₂ ^ ν ≤ κ₂)
    (hHom : ∀ (i : I.toSet) (j : J),
      HasCardinalLT (i.val.left ⟶ (p.diag.obj j).left) (κ₂ ^ ν) ∧
        HasCardinalLT (i.val.right ⟶ (p.diag.obj j).right) (κ₂ ^ ν)) :
    ∃ (J' : Type w) (_ : SmallCategory J') (_ : IsCardinalFiltered J' κ₂)
      (q : ColimitPresentation J' X), ∀ j,
        I.rlp (q.diag.obj j).hom ∧ IsCardinalPresentable (q.diag.obj j) κ₂ := by
  let hSq : ∀ j, HasCardinalLT (LiftingSquare I (p.diag.obj j)) κ₂ :=
    fun j ↦ hasCardinalLT_liftingSquare_of_power_le hI hpow (fun i ↦ hHom i j)
  let J' := Subtype (FilteredSubsetPresentation.ClosedSubset
    (κ₁ := κ₁) (κ₂ := κ₂) (nextLift p h hf hSq))
  let q : ColimitPresentation J' X :=
    FilteredSubsetPresentation.closedPresentation p h (nextLift p h hf hSq)
  have hJ' : IsCardinalFiltered J' κ₂ := isCardinalFiltered_rlpIndex p h hf hSq
  refine ⟨J', inferInstance, hJ', q, fun j ↦ ⟨?_, ?_⟩⟩
  · exact rlp_closedPresentation p h hf hSq j
  · exact isCardinalPresentable_rlp_closedPresentation p h hf hSq j

/-- Simpson's right-lifting presentation at the exponentially closed cardinal
`κ = (2 ^ lam)⁺`. The hom bounds are the conclusion of Simpson's Corollary 8.1.7. -/
lemma exists_rlp_closedPresentation_succ_two_pow {mu lam : Cardinal.{w}}
    [Fact lam.IsRegular] [Fact (Order.succ ((2 : Cardinal.{w}) ^ lam)).IsRegular]
    [IsCardinalFiltered J (Order.succ ((2 : Cardinal.{w}) ^ lam))]
    [IsCardinalAccessibleCategory C lam]
    [∀ i : I.toSet, IsCardinalPresentable i.val.left lam]
    [∀ i : I.toSet, IsCardinalPresentable i.val.right lam]
    [∀ j, IsCardinalPresentable (p.diag.obj j) (Order.succ ((2 : Cardinal.{w}) ^ lam))]
    (hmulam : mu ≤ lam) (hlam : Cardinal.aleph0 ≤ lam) (hf : I.rlp X.hom)
    (hI : I.HasCardinalLT (Order.succ ((2 : Cardinal.{w}) ^ lam)))
    (hHom : ∀ (i : I.toSet) (j : J),
      HasCardinalLT (i.val.left ⟶ (p.diag.obj j).left)
        ((Order.succ ((2 : Cardinal.{w}) ^ lam)) ^ mu) ∧
      HasCardinalLT (i.val.right ⟶ (p.diag.obj j).right)
        ((Order.succ ((2 : Cardinal.{w}) ^ lam)) ^ mu)) :
    ∃ (J' : Type w) (_ : SmallCategory J')
      (_ : IsCardinalFiltered J' (Order.succ ((2 : Cardinal.{w}) ^ lam)))
      (q : ColimitPresentation J' X), ∀ j, I.rlp (q.diag.obj j).hom ∧
        IsCardinalPresentable (q.diag.obj j) (Order.succ ((2 : Cardinal.{w}) ^ lam)) := by
  let κ := Order.succ ((2 : Cardinal.{w}) ^ lam)
  let h : SharplyLT lam κ := Cardinal.SharplyLT.succ_two_pow_of_le le_rfl hlam
  let _ : IsCardinalAccessibleCategory C κ := h.isCardinalAccessibleCategory C
  exact exists_rlp_closedPresentation_of_power_le p h hf hI
    (Cardinal.power_succ_two_pow_le hmulam hlam) hHom

end CategoryTheory.MorphismProperty
